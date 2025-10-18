#include <ti/screen.h>
#include <ti/getcsc.h>
#include <ti/real.h>
#include <stdint.h>
#include <stdbool.h>

// TI-84 Binomial CDF Computation Function
// Written by EF1500, with some chatGPT usage to help create the UI.

// ==== integer bridge: real_t -> int (round-to-nearest then clamp to int24) ====
static inline int clamp_int24_from_real(const real_t *x) {
    const real_t xr = os_RealRoundInt(x);
    return os_RealToInt24(&xr);
}

/* --- Robust input: number or simple fraction "a/b" (with whitespace allowed) --- */

static void trim_inplace(char *s) {
    // cheap ASCII trim
    char *p = s, *q = s;
    while (*p==' '||*p=='\t') ++p;
    while ((*q++ = *p++)) ;
    for (q -= 2; q>=s && (*q==' '||*q=='\t'); --q) *q = '\0';
}


// ==== PMF via log composition (name says "log" but returns PMF) ====
static inline real_t binom_pmf_log(const real_t *n, const real_t *x, const real_t *p) {
    const real_t one  = os_FloatToReal(1.0f);
    const real_t q    = os_RealSub(&one, p);
    const real_t nmx  = os_RealSub(n, x);

    const real_t nCr  = os_RealNcr(n, x);
    const real_t lnC  = os_RealLog(&nCr);
    const real_t lnp  = os_RealLog(p);
    const real_t lnq  = os_RealLog(&q);

    const real_t xlnp   = os_RealMul(x,     &lnp);
    const real_t nmxlnq = os_RealMul(&nmx,  &lnq);
    const real_t part   = os_RealAdd(&xlnp, &nmxlnq);
    const real_t sum    = os_RealAdd(&lnC,  &part);
    return os_RealExp(&sum);
}

// ==== CDF: F(k;n,p) = sum_{i=0}^k PMF(i;n,p) ====
static inline real_t binom_cdf_log(const real_t *nTo, const real_t *xSuc, const real_t *pSuc)
{
    const real_t zero = os_FloatToReal(0.0f);
    const real_t one  = os_FloatToReal(1.0f);

    // Convert loop bounds
    const int n = clamp_int24_from_real(nTo);
    const int k = clamp_int24_from_real(xSuc);

    // Domain short-circuits
    if (k < 0)                   return os_RealCopy(&zero);
    if (k >= n)                  return os_RealCopy(&one);
    if (os_RealCompare(pSuc, &zero) <= 0) return (k >= 0) ? os_RealCopy(&one) : os_RealCopy(&zero);
    if (os_RealCompare(pSuc, &one)  >= 0) return (k <  n) ? os_RealCopy(&zero) : os_RealCopy(&one);

    real_t cdf_value = os_RealCopy(&zero);

    for (int i = 0; i <= k; ++i) {
        const real_t ival = os_Int24ToReal((int24_t)i);
        const real_t pmf  = binom_pmf_log(nTo, &ival, pSuc);
        cdf_value = os_RealAdd(&cdf_value, &pmf);
    }
    return cdf_value;
}

static inline real_t binom_cdf_ratio(const real_t *nTo, const real_t *kTo, const real_t *pSuc)
{
    const real_t zero = os_FloatToReal(0.0f);
    const real_t one  = os_FloatToReal(1.0f);

    const int n = clamp_int24_from_real(nTo);
    const int k = clamp_int24_from_real(kTo);

    if (k < 0)  return os_RealCopy(&zero);
    if (k >= n) return os_RealCopy(&one);
    if (os_RealCompare(pSuc, &zero) <= 0) return os_RealCopy(&one);
    if (os_RealCompare(pSuc, &one)  >= 0) return os_RealCopy(&zero);

    const real_t q   = os_RealSub(&one, pSuc);
    const real_t rn  = os_Int24ToReal(n);
    real_t P  = os_RealPow(&q, &rn);     // P0
    real_t S  = os_RealCopy(&P);         // sum

    const real_t pq = os_RealDiv(pSuc, &q);

    for (int i = 0; i < k; ++i) {
        const real_t rni  = os_Int24ToReal(n - i);
        const real_t ip1  = os_Int24ToReal(i + 1);
        const real_t a    = os_RealDiv(&rni, &ip1);
        const real_t step = os_RealMul(&a, &pq);
        P = os_RealMul(&P, &step);       // P_{i+1}
        S = os_RealAdd(&S, &P);          // accumulate
    }
    return S;
}

// F(k; n,p) robustly: sum the SMALL tail if k is on the right side
static inline real_t binom_cdf(const real_t *nTo, const real_t *kTo, const real_t *pSuc)
{
    const real_t zero = os_FloatToReal(0.0f);
    const real_t one  = os_FloatToReal(1.0f);

    // integer bounds
    const real_t round_n = os_RealRoundInt(nTo);
    const real_t round_k = os_RealRoundInt(kTo);
    const int n = os_RealToInt24(&round_n);
    const int k = os_RealToInt24(&round_k);

    if (k < 0)  return os_RealCopy(&zero);
    if (k >= n) return os_RealCopy(&one);
    if (os_RealCompare(pSuc, &zero) <= 0) return os_RealCopy(&one);
    if (os_RealCompare(pSuc, &one)  >= 0) return os_RealCopy(&zero);

    const real_t q   = os_RealSub(&one, pSuc);
    const real_t pq  = os_RealDiv(pSuc, &q);
    const real_t rn  = os_Int24ToReal(n);

    // Decide which side to sum: compare k to mean n*p
    const real_t np  = os_RealMul(nTo, pSuc);
    const real_t meanfloor = os_RealFloor(&np);
    const int mean_floor = os_RealToInt24(&meanfloor);

    if (k <= mean_floor) {
        // LOWER tail: S = sum_{i=0}^k P_i
        real_t P = os_RealPow(&q, &rn);   // P0
        real_t S = os_RealCopy(&P);
        for (int i = 0; i < k; ++i) {
            const real_t rni  = os_Int24ToReal(n - i);
            const real_t ip1  = os_Int24ToReal(i + 1);
            const real_t a    = os_RealDiv(&rni, &ip1);
            const real_t step = os_RealMul(&a, &pq);
            P = os_RealMul(&P, &step);    // P_{i+1}
            S = os_RealAdd(&S, &P);
        }
        return S;
    } else {
        // UPPER tail: T = sum_{i=k+1}^n P_i ; return 1 - T
        real_t P = os_RealPow(&q, &rn);   // P0
        // step up to P_{k+1}
        for (int i = 0; i <= k; ++i) {
            const real_t rni  = os_Int24ToReal(n - i);
            const real_t ip1  = os_Int24ToReal(i + 1);
            const real_t a    = os_RealDiv(&rni, &ip1);
            const real_t step = os_RealMul(&a, &pq);
            P = os_RealMul(&P, &step);    // now P = P_{i+1}
        }
        real_t T = os_RealCopy(&P);       // start tail at P_{k+1}
        for (int i = k + 1; i < n; ++i) {
            const real_t rni  = os_Int24ToReal(n - i);
            const real_t ip1  = os_Int24ToReal(i + 1);
            const real_t a    = os_RealDiv(&rni, &ip1);
            const real_t step = os_RealMul(&a, &pq);
            P = os_RealMul(&P, &step);    // P_{i+1}
            T = os_RealAdd(&T, &P);
        }
        return os_RealSub(&one, &T);
    }
}

/* ---------- Numerics: stable band sum via PMF ratio ---------- */

static inline real_t binom_band_sum(const real_t *nTo, int a, int b, const real_t *pSuc)
{
    const real_t one  = os_FloatToReal(1.0f);
    const real_t zero = os_FloatToReal(0.0f);

    /* Round n to nearest integer once (TI-OS semantics) */
    const real_t n_round = os_RealRoundInt(nTo);
    int n = os_RealToInt24(&n_round);

    /* Normalize band endpoints to [0,n] and ensure a<=b */
    if (a < 0) a = 0;
    if (b > n) b = n;
    if (a > b) return os_RealCopy(&zero);

    /* p, q, n as reals */
    const real_t q  = os_RealSub(&one, pSuc);
    const real_t rn = os_Int24ToReal(n);

    /* P0 = q^n */
    real_t P = os_RealPow(&q, &rn);

    /* Common factor p/q in the ratio */
    const real_t pq = os_RealDiv(pSuc, &q);

    /* Step from P0 to P_a */
    for (int i = 0; i < a; ++i) {
        const real_t rni  = os_Int24ToReal(n - i);
        const real_t ip1  = os_Int24ToReal(i + 1);
        const real_t aterm= os_RealDiv(&rni, &ip1);     /* (n-i)/(i+1) */
        const real_t step = os_RealMul(&aterm, &pq);    /* * p/q */
        P = os_RealMul(&P, &step);                      /* P_{i+1} */
    }

    /* Accumulate S = P_a + ... + P_b */
    real_t S = os_RealCopy(&P);
    for (int k = a; k < b; ++k) {
        const real_t rni  = os_Int24ToReal(n - k);
        const real_t kp1  = os_Int24ToReal(k + 1);
        const real_t aterm= os_RealDiv(&rni, &kp1);
        const real_t step = os_RealMul(&aterm, &pq);
        P = os_RealMul(&P, &step);                      /* P_{k+1} */
        S = os_RealAdd(&S, &P);
    }
    return S;
}

/* ---------- UI helpers: prompt and validate ---------- */

/* Prompt user with TI-OS line editor and parse to real_t using OS parser. */
static real_t prompt_real(const char *prompt)
{
    char buf[40];
    buf[0] = 0;
    os_GetStringInput(prompt, buf, sizeof buf);           /* homescreen prompt */
    /* TI-ASCII → real_t (accepts [-+]?[0-9]*\.?[0-9]*([eE][-\+]?digits)?) */
    real_t x = os_StrToReal(buf, NULL);                   /* returns real_t directly */
    return x;
}

/* Prompt integer (round-to-nearest under TI-OS rules), then clamp to [lo, hi]. */
static int prompt_int_clamped(const char *prompt, int lo, int hi)
{
    real_t r = prompt_real(prompt);
    const real_t rr = os_RealRoundInt(&r);
    int v = os_RealToInt24(&rr);
    if (v < lo) v = lo;
    if (v > hi) v = hi;
    return v;
}

/* Prompt probability in (0,1). Reprompt until valid. */
static real_t prompt_prob_unit_open(const char *prompt)
{
    const real_t zero = os_FloatToReal(0.0f);
    const real_t one  = os_FloatToReal(1.0f);
    for (;;) {
        real_t p = prompt_real(prompt);
        if (os_RealCompare(&p, &zero) > 0 && os_RealCompare(&p, &one) < 0)
            return p;
        os_PutStrLine("p must be in (0,1). Try again.");
    }
}

/* ---------- Application entry ---------- */

int main(void)
{
    os_ClrHome();

    /* Inputs */
    os_PutStrLine("Binomial CDF Tool");
    os_NewLine();

    int n = prompt_int_clamped("Trials: ", 0, 1000000);
    real_t rn = os_Int24ToReal(n);

    os_NewLine();
    real_t p  = prompt_real("p (0<p<1): ");
    os_NewLine();

    /* Band [a,b] inclusive; clamp to [0,n] and swap if needed. */
    int a = prompt_int_clamped("a (lower k): ", 0, n);
    os_NewLine();
    int b = prompt_int_clamped("b (upper k): ", 0, n);
    if (a > b) { int t = a; a = b; b = t; }
    os_NewLine();

    os_NewLine();
    os_PutStrLine("Computing...");

    /* Compute band probability with stable recurrence */
    real_t band = binom_band_sum(&rn, a, b, &p);

    /* Print in scientific notation: mode=2 (Sci), digits in [-1 or 0..9]. */
    char out[32];
    os_RealToStr(out, &band, /*maxLength*/0, /*mode*/2, /*digits*/9);  /* 9 fractional digits */
    os_NewLine();
    os_PutStrLine("Result (Sci):");
    os_PutStrFull(out); os_NewLine();

    /* Also echo inputs normalized, so you know what was used. */
    char ns[20], ps[24];
    os_RealToStr(ns, &rn, 0, 1, 0);         /* Normal, 0 decimals (integer) */
    os_RealToStr(ps, &p,  0, 2, 9);         /* Sci for p if tiny */
    os_NewLine();
    os_PutStrLine("Inputs used:");
    os_PutStrFull("n="); os_PutStrFull(ns);
    os_PutStrFull("  p="); os_PutStrFull(ps);
    const real_t a_real = os_Int24ToReal(a);
    const real_t b_real = os_Int24ToReal(b);
    os_PutStrFull("  a="); { char tmp[16]; os_RealToStr(tmp, &a_real, 0, 1, 0); os_PutStrFull(tmp); }
    os_PutStrFull("  b="); { char tmp[16]; os_RealToStr(tmp, &b_real, 0, 1, 0); os_PutStrFull(tmp); }
    os_NewLine();

    os_PutStrLine("Press any key to exit.");
    while (!os_GetCSC()) { /* wait */ }
    return 0;
}
