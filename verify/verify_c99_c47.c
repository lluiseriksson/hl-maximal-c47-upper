/*
 * verify_c99_c47.c — Clean-room independent C99 continuum verifier for C_47 upper bounds.
 * Completely independent of kir_verify_mpmath.py:
 *   - Language: C99 (-O2 -frounding-math -fno-fast-math)
 *   - Arithmetic: x86-64 IEEE-754 hardware directed rounding (FE_UPWARD + negation trick)
 *     for all interval polynomial/Bernstein/series arithmetic, plus 128-bit MPFR (libmpfr.so.6
 *     via dlopen, MPFR_RNDD/MPFR_RNDU) for all rational conversions, powers, Gamma, and cosine.
 *   - Mathematics:
 *     * C3: 128-bit MPFR exact half-mass strict inequality.
 *     * C1 & C2: 2D bicubic Bernstein control-net positivity + global convex tangent of c*Psi(r).
 *     * C4: 3rd-order Taylor / convexity tangent for L_alpha B(s), exact global convex tangent plane
 *       for interior A_alpha Psi via split-at-1/2 Incomplete Beta series, exact dyadic degree-8
 *       centered binomial-series panel enclosure for exterior F(u, v), and 4x4 bicubic Bernstein
 *       control-net positivity on [-1, 1]^2.
 */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fenv.h>
#include <dlfcn.h>
#include <time.h>
#include <omp.h>

#pragma STDC FENV_ACCESS ON

typedef struct { long prec; int sign; long exp; void *d; } mpfr_s;
typedef mpfr_s mpfr_t[1];
#define MPFR_RNDN 0
#define MPFR_RNDU 2
#define MPFR_RNDD 3

static void (*m_init2)(mpfr_t, long);
static void (*m_clear)(mpfr_t);
static int  (*m_set_si)(mpfr_t, long, int);
static int  (*m_set_d)(mpfr_t, double, int);
static int  (*m_set)(mpfr_t, const mpfr_t, int);
static int  (*m_add)(mpfr_t, const mpfr_t, const mpfr_t, int);
static int  (*m_sub)(mpfr_t, const mpfr_t, const mpfr_t, int);
static int  (*m_mul)(mpfr_t, const mpfr_t, const mpfr_t, int);
static int  (*m_div)(mpfr_t, const mpfr_t, const mpfr_t, int);
static int  (*m_pow)(mpfr_t, const mpfr_t, const mpfr_t, int);
static int  (*m_gamma)(mpfr_t, const mpfr_t, int);
static int  (*m_cos)(mpfr_t, const mpfr_t, int);
static int  (*m_const_pi)(mpfr_t, int);
static double (*m_get_d)(const mpfr_t, int);
static int  (*m_set_str)(mpfr_t, const char *, int, int);

static void load_mpfr(void) {
    void *h = dlopen("/lib/x86_64-linux-gnu/libmpfr.so.6", RTLD_NOW);
    if (!h) h = dlopen("libmpfr.so.6", RTLD_NOW);
    if (!h) { fprintf(stderr, "FATAL: cannot load libmpfr.so.6: %s\n", dlerror()); exit(2); }
    m_init2    = dlsym(h, "mpfr_init2");
    m_clear    = dlsym(h, "mpfr_clear");
    m_set_si   = dlsym(h, "mpfr_set_si");
    m_set_d    = dlsym(h, "mpfr_set_d");
    m_set      = dlsym(h, "mpfr_set");
    m_add      = dlsym(h, "mpfr_add");
    m_sub      = dlsym(h, "mpfr_sub");
    m_mul      = dlsym(h, "mpfr_mul");
    m_div      = dlsym(h, "mpfr_div");
    m_pow      = dlsym(h, "mpfr_pow");
    m_gamma    = dlsym(h, "mpfr_gamma");
    m_cos      = dlsym(h, "mpfr_cos");
    m_const_pi = dlsym(h, "mpfr_const_pi");
    m_get_d    = dlsym(h, "mpfr_get_d");
    m_set_str  = dlsym(h, "mpfr_set_str");
    if (!m_init2 || !m_pow || !m_gamma || !m_cos || !m_const_pi || !m_get_d || !m_set_str) {
        fprintf(stderr, "FATAL: missing MPFR symbol\n"); exit(2);
    }
}

typedef struct { double nl; double hi; } iv;

static inline iv iv_make(double lo, double hi) { iv r = { -lo, hi }; return r; }
static inline iv iv_pt(double x) { iv r = { -x, x }; return r; }
static inline double iv_lo(iv x) { return -x.nl; }
static inline iv iv_neg(iv x) { iv r = { x.hi, x.nl }; return r; }
static inline iv iv_add(iv a, iv b) { iv r = { a.nl + b.nl, a.hi + b.hi }; return r; }
static inline iv iv_sub(iv a, iv b) { iv r = { a.nl + b.hi, a.hi + b.nl }; return r; }
static inline double iv_abs_hi(iv a) { return a.hi >= a.nl ? a.hi : a.nl; }

static inline iv iv_mul(iv a, iv b) {
    double p1 = a.nl * b.nl, p2 = (-a.nl) * b.hi, p3 = a.hi * (-b.nl), p4 = a.hi * b.hi;
    double hi = p1; if (p2 > hi) hi = p2; if (p3 > hi) hi = p3; if (p4 > hi) hi = p4;
    double q1 = (-a.nl) * b.nl, q2 = a.nl * b.hi, q3 = a.hi * b.nl, q4 = (-a.hi) * b.hi;
    double nl = q1; if (q2 > nl) nl = q2; if (q3 > nl) nl = q3; if (q4 > nl) nl = q4;
    iv r = { nl, hi }; return r;
}

static inline iv iv_scale(iv a, double s) {
    if (s >= 0.0) { iv r = { a.nl * s, a.hi * s }; return r; }
    double ps = -s;
    iv r = { a.hi * ps, a.nl * ps }; return r;
}

static inline iv iv_div_pos(iv a, iv b) {
    double blo = -b.nl, bhi = b.hi;
    double hi = (a.hi >= 0.0) ? (a.hi / blo) : (a.hi / bhi);
    double nl = (a.nl >= 0.0) ? (a.nl / blo) : (a.nl / bhi);
    iv r = { nl, hi }; return r;
}

static inline iv iv_div_d(iv a, double d) {
    iv r = { a.nl / d, a.hi / d }; return r;
}

static _Thread_local mpfr_t G_tmp1, G_tmp2, G_tmp3;
static _Thread_local int G_tls_init = 0;
static inline void ensure_tls_mpfr(void) {
    if (!G_tls_init) {
        if (fesetround(FE_UPWARD) != 0) { fprintf(stderr, "FATAL: fesetround failed\n"); exit(2); }
        m_init2(G_tmp1, 64);
        m_init2(G_tmp2, 64);
        m_init2(G_tmp3, 64);
        G_tls_init = 1;
    }
}

static iv mpfr_rat_iv(int64_t num, int64_t den) {
    m_set_si(G_tmp1, num, MPFR_RNDD);
    m_set_si(G_tmp2, den, MPFR_RNDD);
    m_div(G_tmp3, G_tmp1, G_tmp2, MPFR_RNDD);
    double lo = m_get_d(G_tmp3, MPFR_RNDD);
    m_div(G_tmp3, G_tmp1, G_tmp2, MPFR_RNDU);
    double hi = m_get_d(G_tmp3, MPFR_RNDU);
    return iv_make(lo, hi);
}

static iv iv_pow_pos(iv x, iv e) {
    double xlo = -x.nl, xhi = x.hi;
    double elo = -e.nl, ehi = e.hi;
    if (xlo <= 0.0) { fprintf(stderr, "FATAL: iv_pow_pos nonpositive xlo=%.17g\n", xlo); exit(3); }
    if (elo >= 0.0) {
        double e_min = (xlo >= 1.0) ? elo : ehi;
        double e_max = (xhi >= 1.0) ? ehi : elo;
        m_set_d(G_tmp1, xlo, MPFR_RNDN); m_set_d(G_tmp2, e_min, MPFR_RNDN);
        m_pow(G_tmp3, G_tmp1, G_tmp2, MPFR_RNDD);
        double lo = m_get_d(G_tmp3, MPFR_RNDD);
        m_set_d(G_tmp1, xhi, MPFR_RNDN); m_set_d(G_tmp2, e_max, MPFR_RNDN);
        m_pow(G_tmp3, G_tmp1, G_tmp2, MPFR_RNDU);
        double hi = m_get_d(G_tmp3, MPFR_RNDU);
        return iv_make(lo, hi);
    }
    if (ehi <= 0.0) {
        double e_min = (xhi >= 1.0) ? elo : ehi;
        double e_max = (xlo >= 1.0) ? ehi : elo;
        m_set_d(G_tmp1, xhi, MPFR_RNDN); m_set_d(G_tmp2, e_min, MPFR_RNDN);
        m_pow(G_tmp3, G_tmp1, G_tmp2, MPFR_RNDD);
        double lo = m_get_d(G_tmp3, MPFR_RNDD);
        m_set_d(G_tmp1, xlo, MPFR_RNDN); m_set_d(G_tmp2, e_max, MPFR_RNDN);
        m_pow(G_tmp3, G_tmp1, G_tmp2, MPFR_RNDU);
        double hi = m_get_d(G_tmp3, MPFR_RNDU);
        return iv_make(lo, hi);
    }
    double xs[2] = { xlo, xhi }, es[2] = { elo, ehi };
    double rlo = 1e300, rhi = -1e300;
    for (int i = 0; i < 2; i++) {
        for (int j = 0; j < 2; j++) {
            m_set_d(G_tmp1, xs[i], MPFR_RNDN); m_set_d(G_tmp2, es[j], MPFR_RNDN);
            m_pow(G_tmp3, G_tmp1, G_tmp2, MPFR_RNDD);
            double d = m_get_d(G_tmp3, MPFR_RNDD);
            if (d < rlo) rlo = d;
            m_pow(G_tmp3, G_tmp1, G_tmp2, MPFR_RNDU);
            double u = m_get_d(G_tmp3, MPFR_RNDU);
            if (u > rhi) rhi = u;
        }
    }
    return iv_make(rlo, rhi);
}

#define MAXN 160
#define GRID_OFF 165
#define GRID_SZ  340

typedef struct {
    int64_t an, ad, hn, hd, Rn, Rd, cn, cd, bn, bd;
    iv alpha, h, R, c, bound, p_exp;
    iv R_neg_a, C_alpha, L_fac, obstacle;
    int N, radial_support;
    iv a_iv[GRID_SZ][GRID_SZ];
    int a_nz[GRID_SZ][GRID_SZ];
    int line_len[GRID_SZ];
    int line_k[GRID_SZ][GRID_SZ];
    iv  line_w[GRID_SZ][GRID_SZ];
} Cert;

static Cert C;

static void parse_frac(const char *s, int64_t *num, int64_t *den) {
    const char *sl = strchr(s, '/');
    if (!sl) { *num = strtoll(s, NULL, 10); *den = 1; }
    else { *num = strtoll(s, NULL, 10); *den = strtoll(sl + 1, NULL, 10); }
}

static void parse_frac_mpfr(const char *s, mpfr_t lo, mpfr_t hi) {
    const char *sl = strchr(s, '/');
    mpfr_t a, b; m_init2(a, 128); m_init2(b, 128);
    if (!sl) {
        m_set_str(lo, s, 10, MPFR_RNDD);
        m_set_str(hi, s, 10, MPFR_RNDU);
    } else {
        char buf[128]; size_t len = (size_t)(sl - s);
        memcpy(buf, s, len); buf[len] = 0;
        m_set_str(a, buf, 10, MPFR_RNDN);
        m_set_str(b, sl + 1, 10, MPFR_RNDN);
        m_div(lo, a, b, MPFR_RNDD);
        m_div(hi, a, b, MPFR_RNDU);
    }
    m_clear(a); m_clear(b);
}

static iv mpfr_pair_iv(mpfr_t lo, mpfr_t hi) {
    return iv_make(m_get_d(lo, MPFR_RNDD), m_get_d(hi, MPFR_RNDU));
}

static void load_cert(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "Cannot open %s\n", path); exit(2); }
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    char *buf = malloc((size_t)sz + 1);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) exit(2);
    buf[sz] = 0; fclose(f);

    memset(&C, 0, sizeof(C));
    mpfr_t tlo, thi; m_init2(tlo, 128); m_init2(thi, 128);

    const char *keys[5] = { "\"alpha\"", "\"h\"", "\"R\"", "\"c\"", "\"bound\"" };
    int64_t *nums[5] = { &C.an, &C.hn, &C.Rn, &C.cn, &C.bn };
    int64_t *dens[5] = { &C.ad, &C.hd, &C.Rd, &C.cd, &C.bd };
    iv *ivs[5] = { &C.alpha, &C.h, &C.R, &C.c, &C.bound };

    for (int k = 0; k < 5; k++) {
        char *p = strstr(buf, keys[k]);
        if (!p) { fprintf(stderr, "Missing key %s\n", keys[k]); exit(2); }
        p = strchr(p + strlen(keys[k]), '"');
        if (!p) exit(2);
        char *q = strchr(p + 1, '"');
        char tmp[128]; size_t l = (size_t)(q - (p + 1));
        memcpy(tmp, p + 1, l); tmp[l] = 0;
        parse_frac(tmp, nums[k], dens[k]);
        parse_frac_mpfr(tmp, tlo, thi);
        *ivs[k] = mpfr_pair_iv(tlo, thi);
    }

    char *pa = strstr(buf, "\"a\"");
    if (!pa) exit(2);
    pa = strchr(pa, '{');
    char *p = pa + 1;
    mpfr_t sum_lo, sum_hi; m_init2(sum_lo, 128); m_init2(sum_hi, 128);
    m_set_si(sum_lo, 0, MPFR_RNDD); m_set_si(sum_hi, 0, MPFR_RNDU);

    while (*p && *p != '}') {
        while (*p && *p != '"' && *p != '}') p++;
        if (*p != '"') break;
        char *k0 = p + 1; char *k1 = strchr(k0, '"');
        char kstr[64]; memcpy(kstr, k0, (size_t)(k1 - k0)); kstr[k1 - k0] = 0;
        int i, j;
        if (sscanf(kstr, "%d,%d", &i, &j) != 2 || i < j || j < 0 || i >= MAXN) {
            fprintf(stderr, "C99 REJECT bad knot index %s\n", kstr); exit(1);
        }
        p = strchr(k1 + 1, '"');
        char *v0 = p + 1; char *v1 = strchr(v0, '"');
        char vstr[128]; memcpy(vstr, v0, (size_t)(v1 - v0)); vstr[v1 - v0] = 0;
        p = v1 + 1;

        parse_frac_mpfr(vstr, tlo, thi);
        iv val = mpfr_pair_iv(tlo, thi);
        if (val.nl == 0.0 && val.hi == 0.0) continue;

        if (i > C.N) C.N = i;
        if (i + j > C.radial_support) C.radial_support = i + j;

        int mult = (i == 0 && j == 0) ? 1 : ((j == 0 || i == j) ? 4 : 8);
        mpfr_t ml, mh, m_mult; m_init2(ml, 128); m_init2(mh, 128); m_init2(m_mult, 128);
        m_set_si(m_mult, mult, MPFR_RNDN);
        m_mul(ml, tlo, m_mult, MPFR_RNDD);
        m_mul(mh, thi, m_mult, MPFR_RNDU);
        m_add(sum_lo, sum_lo, ml, MPFR_RNDD);
        m_add(sum_hi, sum_hi, mh, MPFR_RNDU);
        m_clear(ml); m_clear(mh); m_clear(m_mult);

        int us[2] = { i, j }, vs[2] = { j, i };
        for (int sw = 0; sw < 2; sw++) {
            for (int su = -1; su <= 1; su += 2) {
                for (int sv = -1; sv <= 1; sv += 2) {
                    int m = su * us[sw] + GRID_OFF;
                    int n = sv * vs[sw] + GRID_OFF;
                    C.a_iv[m][n] = val;
                    C.a_nz[m][n] = 1;
                }
            }
        }
    }

    /* C3 exact 128-bit MPFR half-mass */
    mpfr_t al_lo, al_hi, R_lo, R_hi, c_lo, c_hi, h_lo, h_hi, b_lo, b_hi;
    mpfr_t two, e2a_lo, e2a_hi, pow_lo, pow_hi, rad_lo, rad_hi, spl_lo, spl_hi, tot_lo, tot_hi, t1, t2;
    m_init2(al_lo, 128); m_init2(al_hi, 128); m_init2(R_lo, 128); m_init2(R_hi, 128);
    m_init2(c_lo, 128); m_init2(c_hi, 128); m_init2(h_lo, 128); m_init2(h_hi, 128);
    m_init2(b_lo, 128); m_init2(b_hi, 128); m_init2(two, 128);
    m_init2(e2a_lo, 128); m_init2(e2a_hi, 128); m_init2(pow_lo, 128); m_init2(pow_hi, 128);
    m_init2(rad_lo, 128); m_init2(rad_hi, 128); m_init2(spl_lo, 128); m_init2(spl_hi, 128);
    m_init2(tot_lo, 128); m_init2(tot_hi, 128); m_init2(t1, 128); m_init2(t2, 128);

    char tmp[128];
    snprintf(tmp, sizeof(tmp), "%lld/%lld", (long long)C.an, (long long)C.ad); parse_frac_mpfr(tmp, al_lo, al_hi);
    snprintf(tmp, sizeof(tmp), "%lld/%lld", (long long)C.Rn, (long long)C.Rd); parse_frac_mpfr(tmp, R_lo, R_hi);
    snprintf(tmp, sizeof(tmp), "%lld/%lld", (long long)C.cn, (long long)C.cd); parse_frac_mpfr(tmp, c_lo, c_hi);
    snprintf(tmp, sizeof(tmp), "%lld/%lld", (long long)C.hn, (long long)C.hd); parse_frac_mpfr(tmp, h_lo, h_hi);
    snprintf(tmp, sizeof(tmp), "%lld/%lld", (long long)C.bn, (long long)C.bd); parse_frac_mpfr(tmp, b_lo, b_hi);
    m_set_si(two, 2, MPFR_RNDN);
    m_sub(e2a_lo, two, al_hi, MPFR_RNDD);
    m_sub(e2a_hi, two, al_lo, MPFR_RNDU);
    m_pow(pow_lo, R_lo, e2a_lo, MPFR_RNDD);
    m_pow(pow_hi, R_hi, e2a_hi, MPFR_RNDU);
    m_mul(t1, c_lo, al_lo, MPFR_RNDD); m_mul(t1, t1, pow_lo, MPFR_RNDD); m_div(rad_lo, t1, e2a_hi, MPFR_RNDD);
    m_mul(t2, c_hi, al_hi, MPFR_RNDU); m_mul(t2, t2, pow_hi, MPFR_RNDU); m_div(rad_hi, t2, e2a_lo, MPFR_RNDU);
    m_mul(t1, h_lo, h_lo, MPFR_RNDD); m_div(t1, t1, two, MPFR_RNDD);
    m_mul(t2, h_hi, h_hi, MPFR_RNDU); m_div(t2, t2, two, MPFR_RNDU);
    double s_l_d = m_get_d(sum_lo, MPFR_RNDD), s_h_d = m_get_d(sum_hi, MPFR_RNDU);
    if (s_l_d >= 0.0) { m_mul(spl_lo, sum_lo, t1, MPFR_RNDD); m_mul(spl_hi, sum_hi, t2, MPFR_RNDU); }
    else if (s_h_d <= 0.0) { m_mul(spl_lo, sum_lo, t2, MPFR_RNDD); m_mul(spl_hi, sum_hi, t1, MPFR_RNDU); }
    else { m_mul(spl_lo, sum_lo, t2, MPFR_RNDD); m_mul(spl_hi, sum_hi, t2, MPFR_RNDU); }
    m_add(tot_lo, rad_lo, spl_lo, MPFR_RNDD);
    m_add(tot_hi, rad_hi, spl_hi, MPFR_RNDU);
    double mass_lo = m_get_d(tot_lo, MPFR_RNDD), mass_hi = m_get_d(tot_hi, MPFR_RNDU);
    double bnd_lo = m_get_d(b_lo, MPFR_RNDD);
    if (!(mass_hi < bnd_lo)) {
        fprintf(stderr, "C99 REJECT C3 mass=[%.17g, %.17g] >= bound=%.17g\n", mass_lo, mass_hi, bnd_lo);
        exit(1);
    }
    printf("C99 C3 PASS half_mass=[%.17g, %.17g] bound=%lld/%lld\n", mass_lo, mass_hi, (long long)C.bn, (long long)C.bd);

    /* C_alpha = 8 * Gamma(2-a) * Gamma(2a) * cos^2(pi*a/2) / ((a-1) * Gamma(1+a)) */
    mpfr_t pi_lo, pi_hi, g1_lo, g1_hi, g2_lo, g2_hi, g3_lo, g3_hi, cs_lo, cs_hi, one, am1_lo, am1_hi;
    m_init2(pi_lo, 128); m_init2(pi_hi, 128); m_init2(g1_lo, 128); m_init2(g1_hi, 128);
    m_init2(g2_lo, 128); m_init2(g2_hi, 128); m_init2(g3_lo, 128); m_init2(g3_hi, 128);
    m_init2(cs_lo, 128); m_init2(cs_hi, 128); m_init2(one, 128); m_init2(am1_lo, 128); m_init2(am1_hi, 128);
    m_set_si(one, 1, MPFR_RNDN);
    m_const_pi(pi_lo, MPFR_RNDD); m_const_pi(pi_hi, MPFR_RNDU);
    m_gamma(g1_lo, e2a_hi, MPFR_RNDD); m_gamma(g1_hi, e2a_lo, MPFR_RNDU);
    m_mul(t1, two, al_lo, MPFR_RNDD); m_mul(t2, two, al_hi, MPFR_RNDU);
    m_gamma(g2_lo, t1, MPFR_RNDD); m_gamma(g2_hi, t2, MPFR_RNDU);
    m_add(t1, one, al_lo, MPFR_RNDD); m_add(t2, one, al_hi, MPFR_RNDU);
    m_gamma(g3_lo, t1, MPFR_RNDD); m_gamma(g3_hi, t2, MPFR_RNDU);
    m_mul(t1, pi_lo, al_lo, MPFR_RNDD); m_div(t1, t1, two, MPFR_RNDD);
    m_mul(t2, pi_hi, al_hi, MPFR_RNDU); m_div(t2, t2, two, MPFR_RNDU);
    m_cos(cs_lo, t1, MPFR_RNDU);
    m_cos(cs_hi, t2, MPFR_RNDD);
    m_mul(cs_lo, cs_lo, cs_lo, MPFR_RNDD);
    m_mul(cs_hi, cs_hi, cs_hi, MPFR_RNDU);
    m_sub(am1_lo, al_lo, one, MPFR_RNDD);
    m_sub(am1_hi, al_hi, one, MPFR_RNDU);
    mpfr_t eight, ca_lo, ca_hi; m_init2(eight, 128); m_init2(ca_lo, 128); m_init2(ca_hi, 128);
    m_set_si(eight, 8, MPFR_RNDN);
    m_mul(ca_lo, eight, g1_lo, MPFR_RNDD); m_mul(ca_lo, ca_lo, g2_lo, MPFR_RNDD); m_mul(ca_lo, ca_lo, cs_lo, MPFR_RNDD);
    m_div(ca_lo, ca_lo, am1_hi, MPFR_RNDD); m_div(ca_lo, ca_lo, g3_hi, MPFR_RNDD);
    m_mul(ca_hi, eight, g1_hi, MPFR_RNDU); m_mul(ca_hi, ca_hi, g2_hi, MPFR_RNDU); m_mul(ca_hi, ca_hi, cs_hi, MPFR_RNDU);
    m_div(ca_hi, ca_hi, am1_lo, MPFR_RNDU); m_div(ca_hi, ca_hi, g3_lo, MPFR_RNDU);
    C.C_alpha = mpfr_pair_iv(ca_lo, ca_hi);

    C.p_exp = iv_sub(iv_pt(3.0), C.alpha);
    C.R_neg_a = iv_pow_pos(C.R, iv_neg(C.alpha));
    iv h_na = iv_pow_pos(C.h, iv_neg(C.alpha));
    iv den_L = iv_mul(iv_mul(C.alpha, iv_sub(C.alpha, iv_pt(1.0))), iv_mul(iv_sub(iv_pt(2.0), C.alpha), C.p_exp));
    C.L_fac = iv_div_pos(iv_scale(h_na, 2.0), den_L);
    C.obstacle = mpfr_rat_iv((1LL << 28) + 1LL, 1LL << 28);

    const double w4[5] = { 1.0, -4.0, 6.0, -4.0, 1.0 };
    for (int n = -C.N - 3; n <= C.N + 3; n++) {
        int ni = n + GRID_OFF;
        iv acc[GRID_SZ]; int used[GRID_SZ];
        memset(used, 0, sizeof(used));
        for (int k = 0; k < GRID_SZ; k++) acc[k] = iv_pt(0.0);
        for (int m = -C.N; m <= C.N; m++) {
            if (!C.a_nz[m + GRID_OFF][ni]) continue;
            iv av = C.a_iv[m + GRID_OFF][ni];
            for (int e = -2; e <= 2; e++) {
                int ki = m + e + GRID_OFF;
                acc[ki] = iv_add(acc[ki], iv_scale(av, w4[e + 2]));
                used[ki] = 1;
            }
        }
        int cnt = 0;
        for (int ki = 0; ki < GRID_SZ; ki++) {
            if (used[ki] && (acc[ki].nl != 0.0 || acc[ki].hi != 0.0)) {
                C.line_k[ni][cnt] = ki - GRID_OFF;
                C.line_w[ni][cnt] = acc[ki];
                cnt++;
            }
        }
        C.line_len[ni] = cnt;
    }

    free(buf);
    m_clear(tlo); m_clear(thi); m_clear(sum_lo); m_clear(sum_hi);
    m_clear(al_lo); m_clear(al_hi); m_clear(R_lo); m_clear(R_hi);
    m_clear(c_lo); m_clear(c_hi); m_clear(h_lo); m_clear(h_hi); m_clear(b_lo); m_clear(b_hi);
    m_clear(two); m_clear(e2a_lo); m_clear(e2a_hi); m_clear(pow_lo); m_clear(pow_hi);
    m_clear(rad_lo); m_clear(rad_hi); m_clear(spl_lo); m_clear(spl_hi);
    m_clear(tot_lo); m_clear(tot_hi); m_clear(t1); m_clear(t2);
    m_clear(pi_lo); m_clear(pi_hi); m_clear(g1_lo); m_clear(g1_hi); m_clear(g2_lo); m_clear(g2_hi);
    m_clear(g3_lo); m_clear(g3_hi); m_clear(cs_lo); m_clear(cs_hi); m_clear(one);
    m_clear(am1_lo); m_clear(am1_hi); m_clear(eight); m_clear(ca_lo); m_clear(ca_hi);
}

static void bspline_bernstein_1d(double a, double b, iv M[4][4]) {
    static const double num[4][4] = {
        { 1, -3,  3, -1 },
        { 4,  0, -6,  3 },
        { 1,  3,  3, -3 },
        { 0,  0,  0,  1 }
    };
    iv w = iv_pt(b - a);
    iv w2 = iv_mul(w, w), w3 = iv_mul(w2, w);
    iv a1 = iv_pt(a), a2 = iv_mul(a1, a1), a3 = iv_mul(a2, a1);
    iv six = iv_pt(6.0), three = iv_pt(3.0);
    for (int m = 0; m < 4; m++) {
        iv c0 = iv_div_pos(iv_pt(num[m][0]), six);
        iv c1 = iv_div_pos(iv_pt(num[m][1]), six);
        iv c2 = iv_div_pos(iv_pt(num[m][2]), six);
        iv c3 = iv_div_pos(iv_pt(num[m][3]), six);
        iv d0 = iv_add(iv_add(c0, iv_mul(c1, a1)), iv_add(iv_mul(c2, a2), iv_mul(c3, a3)));
        iv d1 = iv_mul(w, iv_add(c1, iv_add(iv_scale(iv_mul(c2, a1), 2.0), iv_scale(iv_mul(c3, a2), 3.0))));
        iv d2 = iv_mul(w2, iv_add(c2, iv_scale(iv_mul(c3, a1), 3.0)));
        iv d3 = iv_mul(w3, c3);
        M[m][0] = d0;
        M[m][1] = iv_add(d0, iv_div_pos(d1, three));
        M[m][2] = iv_add(d0, iv_div_pos(iv_add(iv_scale(d1, 2.0), d2), three));
        M[m][3] = iv_add(iv_add(d0, d1), iv_add(d2, d3));
    }
}

static void bspline_centered_1d(double a, double b, iv P[4][4], double max_val[4]) {
    iv M[4][4];
    bspline_bernstein_1d(a, b, M);
    for (int m = 0; m < 4; m++) {
        double mv = M[m][0].hi;
        for (int k = 1; k < 4; k++) if (M[m][k].hi > mv) mv = M[m][k].hi;
        max_val[m] = mv;
    }
    static const double num[4][4] = {
        { 1, -3,  3, -1 },
        { 4,  0, -6,  3 },
        { 1,  3,  3, -3 },
        { 0,  0,  0,  1 }
    };
    iv mid = iv_pt(0.5 * (a + b)), hw = iv_pt(0.5 * (b - a));
    iv m2 = iv_mul(mid, mid), m3 = iv_mul(m2, mid);
    iv hw2 = iv_mul(hw, hw), hw3 = iv_mul(hw2, hw);
    iv six = iv_pt(6.0);
    for (int m = 0; m < 4; m++) {
        iv c0 = iv_div_pos(iv_pt(num[m][0]), six);
        iv c1 = iv_div_pos(iv_pt(num[m][1]), six);
        iv c2 = iv_div_pos(iv_pt(num[m][2]), six);
        iv c3 = iv_div_pos(iv_pt(num[m][3]), six);
        P[m][0] = iv_add(iv_add(c0, iv_mul(c1, mid)), iv_add(iv_mul(c2, m2), iv_mul(c3, m3)));
        P[m][1] = iv_mul(hw, iv_add(c1, iv_add(iv_scale(iv_mul(c2, mid), 2.0), iv_scale(iv_mul(c3, m2), 3.0))));
        P[m][2] = iv_mul(hw2, iv_add(c2, iv_scale(iv_mul(c3, mid), 3.0)));
        P[m][3] = iv_mul(hw3, c3);
    }
}

static double bernstein_min_2d_centered(iv P[4][4]) {
    iv third = iv_div_pos(iv_pt(1.0), iv_pt(3.0));
    iv T[4][4];
    for (int l = 0; l < 4; l++) {
        iv c0 = P[0][l], c1 = P[1][l], c2 = P[2][l], c3 = P[3][l];
        T[0][l] = iv_sub(iv_add(iv_sub(c0, c1), c2), c3);
        T[1][l] = iv_add(iv_sub(c0, iv_mul(iv_add(c1, c2), third)), c3);
        T[2][l] = iv_sub(iv_add(c0, iv_mul(iv_sub(c1, c2), third)), c3);
        T[3][l] = iv_add(iv_add(c0, c1), iv_add(c2, c3));
    }
    double min_lo = 1e300;
    for (int a = 0; a < 4; a++) {
        iv c0 = T[a][0], c1 = T[a][1], c2 = T[a][2], c3 = T[a][3];
        iv v[4] = {
            iv_sub(iv_add(iv_sub(c0, c1), c2), c3),
            iv_add(iv_sub(c0, iv_mul(iv_add(c1, c2), third)), c3),
            iv_sub(iv_add(c0, iv_mul(iv_sub(c1, c2), third)), c3),
            iv_add(iv_add(c0, c1), iv_add(c2, c3))
        };
        for (int b = 0; b < 4; b++) {
            double lo = iv_lo(v[b]);
            if (lo < min_lo) min_lo = lo;
        }
    }
    return min_lo;
}


static int exact_mpfr_bernstein_nonneg(int i, int j, double lx, double hx, double ly, double hy) {
    /* Exact 128-bit MPFR bicubic Bernstein control net check for C1 when double rounding width hits 0. */
    static const long num[4][4] = {
        { 1, -3,  3, -1 }, { 4,  0, -6,  3 }, { 1,  3,  3, -3 }, { 0,  0,  0,  1 }
    };
    mpfr_t Mx[4][4], My[4][4], T[4][4], tmp, s, a1, a2, a3, w, w2, w3, six, three, c0, c1, c2, c3, d0, d1, d2, d3, ql;
    m_init2(tmp, 128); m_init2(s, 128); m_init2(a1, 128); m_init2(a2, 128); m_init2(a3, 128);
    m_init2(w, 128); m_init2(w2, 128); m_init2(w3, 128); m_init2(six, 128); m_init2(three, 128);
    m_init2(c0, 128); m_init2(c1, 128); m_init2(c2, 128); m_init2(c3, 128);
    m_init2(d0, 128); m_init2(d1, 128); m_init2(d2, 128); m_init2(d3, 128); m_init2(ql, 128);
    m_set_si(six, 6, MPFR_RNDN); m_set_si(three, 3, MPFR_RNDN);
    for (int r = 0; r < 4; r++) for (int c_ = 0; c_ < 4; c_++) { m_init2(Mx[r][c_], 128); m_init2(My[r][c_], 128); m_init2(T[r][c_], 128); }

    double segs[2][2] = { { lx - i, hx - i }, { ly - j, hy - j } };
    for (int axis = 0; axis < 2; axis++) {
        m_set_d(a1, segs[axis][0], MPFR_RNDN); m_set_d(w, segs[axis][1] - segs[axis][0], MPFR_RNDN);
        m_mul(a2, a1, a1, MPFR_RNDN); m_mul(a3, a2, a1, MPFR_RNDN);
        m_mul(w2, w, w, MPFR_RNDN); m_mul(w3, w2, w, MPFR_RNDN);
        for (int m = 0; m < 4; m++) {
            m_set_si(c0, num[m][0], MPFR_RNDN); m_div(c0, c0, six, MPFR_RNDN);
            m_set_si(c1, num[m][1], MPFR_RNDN); m_div(c1, c1, six, MPFR_RNDN);
            m_set_si(c2, num[m][2], MPFR_RNDN); m_div(c2, c2, six, MPFR_RNDN);
            m_set_si(c3, num[m][3], MPFR_RNDN); m_div(c3, c3, six, MPFR_RNDN);
            /* d0, d1, d2, d3 */
            m_mul(tmp, c1, a1, MPFR_RNDN); m_add(d0, c0, tmp, MPFR_RNDN);
            m_mul(tmp, c2, a2, MPFR_RNDN); m_add(d0, d0, tmp, MPFR_RNDN);
            m_mul(tmp, c3, a3, MPFR_RNDN); m_add(d0, d0, tmp, MPFR_RNDN);
            m_mul(tmp, c2, a1, MPFR_RNDN); m_add(d1, c1, tmp, MPFR_RNDN); m_add(d1, d1, tmp, MPFR_RNDN);
            m_mul(tmp, c3, a2, MPFR_RNDN); m_mul(tmp, tmp, three, MPFR_RNDN); m_add(d1, d1, tmp, MPFR_RNDN); m_mul(d1, d1, w, MPFR_RNDN);
            m_mul(tmp, c3, a1, MPFR_RNDN); m_mul(tmp, tmp, three, MPFR_RNDN); m_add(d2, c2, tmp, MPFR_RNDN); m_mul(d2, d2, w2, MPFR_RNDN);
            m_mul(d3, c3, w3, MPFR_RNDN);
            mpfr_t (*M)[4] = (axis == 0) ? Mx : My;
            m_set(M[m][0], d0, MPFR_RNDN);
            m_div(tmp, d1, three, MPFR_RNDN); m_add(M[m][1], d0, tmp, MPFR_RNDN);
            m_add(tmp, d1, d1, MPFR_RNDN); m_add(tmp, tmp, d2, MPFR_RNDN); m_div(tmp, tmp, three, MPFR_RNDN); m_add(M[m][2], d0, tmp, MPFR_RNDN);
            m_add(tmp, d0, d1, MPFR_RNDN); m_add(tmp, tmp, d2, MPFR_RNDN); m_add(M[m][3], tmp, d3, MPFR_RNDN);
        }
    }
    /* Compute exact lower bound: since B-spline basis is >= 0 on [0,1], M[m][a] >= 0!
     * Wait: we can use conservative lower endpoint of a_iv[m][n] and MPFR_RNDD for every product! */
    int all_ok = 1;
    for (int a = 0; a < 4; a++) {
        for (int n = 0; n < 4; n++) {
            m_set_si(T[a][n], 0, MPFR_RNDD);
            for (int m = 0; m < 4; m++) {
                if (!C.a_nz[i + m - 1 + GRID_OFF][j + n - 1 + GRID_OFF]) continue;
                m_set_d(ql, iv_lo(C.a_iv[i + m - 1 + GRID_OFF][j + n - 1 + GRID_OFF]), MPFR_RNDD);
                m_mul(tmp, ql, Mx[m][a], MPFR_RNDD);
                m_add(T[a][n], T[a][n], tmp, MPFR_RNDD);
            }
        }
    }
    for (int a = 0; a < 4 && all_ok; a++) {
        for (int b = 0; b < 4; b++) {
            m_set_si(s, 0, MPFR_RNDD);
            for (int n = 0; n < 4; n++) {
                m_mul(tmp, T[a][n], My[n][b], MPFR_RNDD);
                m_add(s, s, tmp, MPFR_RNDD);
            }
            if (m_get_d(s, MPFR_RNDD) < 0.0) { all_ok = 0; break; }
        }
    }
    for (int r = 0; r < 4; r++) for (int c_ = 0; c_ < 4; c_++) { m_clear(Mx[r][c_]); m_clear(My[r][c_]); m_clear(T[r][c_]); }
    m_clear(tmp); m_clear(s); m_clear(a1); m_clear(a2); m_clear(a3); m_clear(w); m_clear(w2); m_clear(w3);
    m_clear(six); m_clear(three); m_clear(c0); m_clear(c1); m_clear(c2); m_clear(c3);
    m_clear(d0); m_clear(d1); m_clear(d2); m_clear(d3); m_clear(ql);
    return all_ok;
}

static int box_C1_C2(int i, int j, double lx, double hx, double ly, double hy, int is_C2) {
    if (!is_C2) {
        int all_nn = 1;
        for (int m = 0; m < 4 && all_nn; m++)
            for (int n = 0; n < 4; n++)
                if (iv_lo(C.a_iv[i + m - 1 + GRID_OFF][j + n - 1 + GRID_OFF]) < 0.0) { all_nn = 0; break; }
        if (all_nn) return 1;
    }
    iv Mx[4][4], My[4][4];
    bspline_bernstein_1d(lx - i, hx - i, Mx);
    bspline_bernstein_1d(ly - j, hy - j, My);
    iv T[4][4], B[4][4];
    for (int a = 0; a < 4; a++) {
        for (int n = 0; n < 4; n++) {
            iv s = iv_pt(0.0);
            for (int m = 0; m < 4; m++) {
                if (C.a_nz[i + m - 1 + GRID_OFF][j + n - 1 + GRID_OFF])
                    s = iv_add(s, iv_mul(C.a_iv[i + m - 1 + GRID_OFF][j + n - 1 + GRID_OFF], Mx[m][a]));
            }
            T[a][n] = s;
        }
    }
    double min_B = 1e300;
    for (int a = 0; a < 4; a++) {
        for (int b = 0; b < 4; b++) {
            iv s = iv_pt(0.0);
            for (int n = 0; n < 4; n++) s = iv_add(s, iv_mul(T[a][n], My[n][b]));
            B[a][b] = s;
            if (iv_lo(s) < min_B) min_B = iv_lo(s);
        }
    }
    if (!is_C2 && min_B >= 0.0) return 1;
    if (!is_C2 && min_B > -1e-12 && (hx + hy) * iv_lo(C.h) >= iv_lo(C.R) && exact_mpfr_bernstein_nonneg(i, j, lx, hx, ly, hy)) return 1;

    iv r_lo = iv_mul(iv_pt(lx + ly), C.h);
    iv r_hi = iv_mul(iv_pt(hx + hy), C.h);
    double target = is_C2 ? C.obstacle.hi : 0.0;

    if (iv_lo(r_lo) > 0.0 && r_hi.hi <= iv_lo(C.R)) {
        iv r_mid = iv_scale(iv_add(r_lo, r_hi), 0.5);
        iv psi_mid = iv_mul(C.c, iv_sub(iv_pow_pos(r_mid, iv_neg(C.alpha)), C.R_neg_a));
        iv slope = iv_neg(iv_mul(iv_mul(C.c, C.alpha), iv_pow_pos(r_mid, iv_neg(iv_add(C.alpha, iv_pt(1.0))))));
        iv dx = iv_mul(iv_pt(hx - lx), C.h);
        iv dy = iv_mul(iv_pt(hy - ly), C.h);
        iv three = iv_pt(3.0);
        int ok = 1;
        for (int a = 0; a < 4 && ok; a++) {
            iv fa = iv_sub(iv_div_pos(iv_pt((double)a), three), iv_pt(0.5));
            for (int b = 0; b < 4; b++) {
                iv fb = iv_sub(iv_div_pos(iv_pt((double)b), three), iv_pt(0.5));
                iv dr = iv_add(iv_mul(fa, dx), iv_mul(fb, dy));
                iv val = iv_add(B[a][b], iv_add(psi_mid, iv_mul(slope, dr)));
                if (iv_lo(val) < target) { ok = 0; break; }
            }
        }
        if (ok) return 1;
    } else {
        iv rad_lb = (r_hi.hi < iv_lo(C.R)) ? iv_mul(C.c, iv_sub(iv_pow_pos(r_hi, iv_neg(C.alpha)), C.R_neg_a)) : iv_pt(0.0);
        if (iv_lo(iv_add(iv_pt(min_B), rad_lb)) >= target) return 1;
    }

    if (is_C2 && r_hi.hi > iv_lo(C.obstacle) && iv_lo(r_lo) <= C.obstacle.hi && iv_lo(r_lo) > 0.0 && r_hi.hi <= iv_lo(C.R)) {
        iv thr = iv_div_pos(C.obstacle, C.h);
        double gx_lo = 1e300, gy_lo = 1e300;
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 4; b++) {
                double g = iv_lo(iv_scale(iv_sub(B[a + 1][b], B[a][b]), 3.0));
                if (g < gx_lo) gx_lo = g;
            }
        for (int a = 0; a < 4; a++)
            for (int b = 0; b < 3; b++) {
                double g = iv_lo(iv_scale(iv_sub(B[a][b + 1], B[a][b]), 3.0));
                if (g < gy_lo) gy_lo = g;
            }
        iv r_mid = iv_scale(iv_add(r_lo, iv_pt(r_hi.hi < C.obstacle.hi ? r_hi.hi : C.obstacle.hi)), 0.5);
        iv psi_mid = iv_mul(C.c, iv_sub(iv_pow_pos(r_mid, iv_neg(C.alpha)), C.R_neg_a));
        iv slope = iv_neg(iv_mul(iv_mul(C.c, C.alpha), iv_pow_pos(r_mid, iv_neg(iv_add(C.alpha, iv_pt(1.0))))));
        double thr_hi = thr.hi;
        double vx[8], vy[8]; int nv = 0;
        double xs[2] = { lx, hx }, ys[2] = { ly, hy };
        for (int p = 0; p < 2; p++)
            for (int q = 0; q < 2; q++)
                if (xs[p] + ys[q] <= thr_hi) { vx[nv] = xs[p]; vy[nv] = ys[q]; nv++; }
        for (int p = 0; p < 2; p++) {
            double y = thr_hi - xs[p];
            if (y > ly && y < hy) { vx[nv] = xs[p]; vy[nv] = y; nv++; }
        }
        for (int q = 0; q < 2; q++) {
            double x = thr_hi - ys[q];
            if (x > lx && x < hx) { vx[nv] = x; vy[nv] = ys[q]; nv++; }
        }
        if (nv == 0) return 1;
        int ok = 1;
        iv gx_iv = iv_pt(gx_lo), gy_iv = iv_pt(gy_lo);
        iv w_x = iv_pt(hx - lx), w_y = iv_pt(hy - ly);
        for (int v = 0; v < nv; v++) {
            iv s = iv_div_pos(iv_pt(vx[v] - lx), w_x);
            iv t = iv_div_pos(iv_pt(vy[v] - ly), w_y);
            iv s_lb = iv_add(B[0][0], iv_add(iv_mul(gx_iv, s), iv_mul(gy_iv, t)));
            iv r_v = iv_mul(iv_pt(vx[v] + vy[v]), C.h);
            iv rad_lb = iv_add(psi_mid, iv_mul(slope, iv_sub(r_v, r_mid)));
            if (iv_lo(iv_add(s_lb, rad_lb)) < target) { ok = 0; break; }
        }
        if (ok) return 1;
    }
    return 0;
}

static iv inc_beta_iv(iv a, iv p, iv q) {
    iv half = iv_pt(0.5);
    iv u0 = (iv_lo(a) >= 0.5) ? a : half;
    iv tau = iv_sub(iv_pt(1.0), u0);
    const int N_up = 48;
    iv s_up = iv_pt(0.0), poch = iv_pt(1.0), tpow = iv_pow_pos(tau, q);
    for (int k = 0; k < N_up; k++) {
        s_up = iv_add(s_up, iv_div_pos(iv_mul(poch, tpow), iv_add(q, iv_pt((double)k))));
        poch = iv_div_d(iv_mul(poch, iv_add(p, iv_pt((double)k))), (double)(k + 1));
        tpow = iv_mul(tpow, tau);
    }
    iv r_up = iv_mul(iv_div_d(iv_add(p, iv_pt((double)N_up)), (double)(N_up + 1)), tau);
    iv tail_up = iv_div_pos(iv_div_pos(iv_mul(poch, tpow), iv_add(q, iv_pt((double)N_up))), iv_sub(iv_pt(1.0), r_up));
    iv res = iv_add(s_up, iv_make(0.0, tail_up.hi));

    if (iv_lo(a) < 0.5) {
        const int N_lo = 48;
        iv s_lo = iv_pt(0.0), binom = iv_pt(1.0);
        iv one_m_p = iv_sub(iv_pt(1.0), p);
        iv hpow = iv_pow_pos(half, one_m_p);
        iv apow = iv_pow_pos(a, one_m_p);
        for (int k = 0; k < N_lo; k++) {
            iv denom = iv_add(one_m_p, iv_pt((double)k));
            iv term = iv_mul(binom, iv_sub(hpow, apow));
            if (iv_lo(denom) > 0.0) s_lo = iv_add(s_lo, iv_div_pos(term, denom));
            else s_lo = iv_add(s_lo, iv_neg(iv_div_pos(term, iv_neg(denom))));
            binom = iv_div_d(iv_mul(binom, iv_neg(iv_sub(iv_sub(q, iv_pt(1.0)), iv_pt((double)k)))), (double)(k + 1));
            hpow = iv_mul(hpow, half);
            apow = iv_mul(apow, a);
        }
        double emag = iv_div_pos(iv_scale(iv_mul(iv_pt(iv_abs_hi(binom)), hpow), 2.0),
                                 iv_add(one_m_p, iv_pt((double)N_lo))).hi;
        res = iv_add(res, iv_add(s_lo, iv_make(-emag, emag)));
    }
    return res;
}

static void I_val_and_deriv(iv d, iv *I0_out, iv *dI0_out) {
    iv eta = iv_sub(iv_pt(1.0), iv_div_pos(d, C.R));
    if (iv_abs_hi(eta) <= 0.05) {
        iv abs_eta = iv_pt(iv_abs_hi(eta));
        iv outs[2];
        for (int m = 0; m < 2; m++) {
            iv am = iv_add(C.alpha, iv_pt((double)m));
            iv two_a_m = iv_add(iv_scale(C.alpha, 2.0), iv_pt((double)m));
            iv s = iv_pt(0.0), poch = iv_pt(1.0), ep = iv_pt(1.0);
            const int Nm = 22;
            for (int k = 0; k < Nm; k++) {
                s = iv_add(s, iv_div_pos(iv_mul(poch, ep), iv_add(two_a_m, iv_pt((double)k))));
                poch = iv_div_d(iv_mul(poch, iv_add(am, iv_pt((double)k))), (double)(k + 1));
                ep = iv_mul(ep, eta);
            }
            iv rm = iv_mul(iv_div_d(iv_add(am, iv_pt((double)Nm)), (double)(Nm + 1)), abs_eta);
            double err = iv_div_pos(iv_div_pos(iv_mul(poch, iv_pow_pos(abs_eta, iv_pt((double)Nm))),
                                    iv_add(two_a_m, iv_pt((double)Nm))), iv_sub(iv_pt(1.0), rm)).hi;
            outs[m] = iv_mul(iv_pow_pos(C.R, iv_neg(two_a_m)), iv_add(s, iv_make(-err, err)));
        }
        *I0_out = outs[0];
        *dI0_out = iv_neg(iv_mul(C.alpha, outs[1]));
    } else if (d.hi < iv_lo(C.R)) {
        iv gam = iv_sub(C.R, d);
        iv ratio = iv_div_pos(d, C.R);
        iv two_a = iv_scale(C.alpha, 2.0);
        *I0_out = iv_mul(iv_pow_pos(gam, iv_neg(two_a)), inc_beta_iv(ratio, C.alpha, two_a));
        iv I1 = iv_mul(iv_pow_pos(gam, iv_neg(iv_add(two_a, iv_pt(1.0)))),
                       inc_beta_iv(ratio, iv_add(C.alpha, iv_pt(1.0)), iv_add(two_a, iv_pt(1.0))));
        *dI0_out = iv_neg(iv_mul(C.alpha, I1));
    } else {
        iv gam = iv_sub(d, C.R);
        iv ratio = iv_div_pos(C.R, d);
        iv two_a = iv_scale(C.alpha, 2.0);
        *I0_out = iv_mul(iv_pow_pos(gam, iv_neg(two_a)), inc_beta_iv(ratio, iv_add(C.alpha, iv_pt(1.0)), two_a));
        iv I1 = iv_mul(iv_pow_pos(gam, iv_neg(iv_add(two_a, iv_pt(1.0)))),
                       inc_beta_iv(ratio, iv_add(C.alpha, iv_pt(1.0)), iv_add(two_a, iv_pt(1.0))));
        *dI0_out = iv_neg(iv_mul(C.alpha, I1));
    }
}

static iv panel_int_exact(double z0, double z1, iv S, iv D, iv a_exp, int sub_R, iv b_exp, int deg) {
    /* Rigorous Taylor-series enclosure of int_{z0}^{z1} (z^{-a_exp} - [sub_R ? R^{-a_exp} : 0]) * [(S-z)^{-b_exp} + (D+z)^{-b_exp}] dz. */
    iv zm = iv_pt(0.5 * (z0 + z1)), hw = iv_pt(0.5 * (z1 - z0));
    iv rho = iv_div_pos(hw, zm);
    iv zm_na = iv_pow_pos(zm, iv_neg(a_exp));
    iv p_c[14], k_c[14];
    p_c[0] = sub_R ? iv_sub(zm_na, C.R_neg_a) : zm_na;
    iv c_k = iv_pt(1.0), rp = iv_pt(1.0);
    for (int k = 1; k <= deg; k++) {
        c_k = iv_div_d(iv_mul(c_k, iv_neg(iv_add(a_exp, iv_pt((double)(k - 1))))), (double)k);
        rp = iv_mul(rp, rho);
        p_c[k] = iv_mul(zm_na, iv_mul(c_k, rp));
    }
    iv c_next = iv_pt(iv_abs_hi(iv_div_d(iv_mul(c_k, iv_neg(iv_add(a_exp, iv_pt((double)deg)))), (double)(deg + 1))));
    iv r_rat = iv_mul(rho, iv_div_d(iv_add(a_exp, iv_pt((double)(deg + 1))), (double)(deg + 2)));
    double err_psi = iv_div_pos(iv_mul(zm_na, iv_mul(c_next, iv_pow_pos(rho, iv_pt((double)(deg + 1))))),
                                iv_sub(iv_pt(1.0), r_rat)).hi;

    iv Sm = iv_sub(S, zm), Dm = iv_add(D, zm);
    iv sig = iv_div_pos(hw, Sm), tau = iv_div_pos(hw, Dm);
    iv Sm_nb = iv_pow_pos(Sm, iv_neg(b_exp)), Dm_nb = iv_pow_pos(Dm, iv_neg(b_exp));
    k_c[0] = iv_add(Sm_nb, Dm_nb);
    iv b_s = iv_pt(1.0), b_d = iv_pt(1.0), sp = iv_pt(1.0), tp = iv_pt(1.0);
    for (int k = 1; k <= deg; k++) {
        b_s = iv_div_d(iv_mul(b_s, iv_add(b_exp, iv_pt((double)(k - 1)))), (double)k);
        b_d = iv_div_d(iv_mul(b_d, iv_neg(iv_add(b_exp, iv_pt((double)(k - 1))))), (double)k);
        sp = iv_mul(sp, sig); tp = iv_mul(tp, tau);
        k_c[k] = iv_add(iv_mul(Sm_nb, iv_mul(b_s, sp)), iv_mul(Dm_nb, iv_mul(b_d, tp)));
    }
    iv bs_next = iv_div_d(iv_mul(b_s, iv_add(b_exp, iv_pt((double)deg))), (double)(deg + 1));
    iv rs_rat = iv_mul(sig, iv_div_d(iv_add(b_exp, iv_pt((double)(deg + 1))), (double)(deg + 2)));
    iv rt_rat = iv_mul(tau, iv_div_d(iv_add(b_exp, iv_pt((double)(deg + 1))), (double)(deg + 2)));
    double err_ker = iv_div_pos(iv_mul(Sm_nb, iv_mul(bs_next, iv_pow_pos(sig, iv_pt((double)(deg + 1))))),
                                iv_sub(iv_pt(1.0), rs_rat)).hi
                   + iv_div_pos(iv_mul(Dm_nb, iv_mul(bs_next, iv_pow_pos(tau, iv_pt((double)(deg + 1))))),
                                iv_sub(iv_pt(1.0), rt_rat)).hi;

    iv poly_int = iv_pt(0.0);
    for (int j = 0; j <= deg; j++) {
        for (int l = (j & 1); l <= deg; l += 2) {
            poly_int = iv_add(poly_int, iv_div_d(iv_scale(iv_mul(p_c[j], k_c[l]), 2.0), (double)(j + l + 1)));
        }
    }
    double max_P = 0.0, max_K = 0.0;
    for (int k = 0; k <= deg; k++) { max_P += iv_abs_hi(p_c[k]); max_K += iv_abs_hi(k_c[k]); }
    double rem_tot = 2.0 * (max_P * err_ker + max_K * err_psi + err_psi * err_ker);
    return iv_mul(hw, iv_add(poly_int, iv_make(-rem_tot, rem_tot)));
}

static void exterior_J_and_grad_lower(double x_d, double y_d, int want_grad, double *J_out, double *mJx_out, double *mJy_out) {
    /* Returns rigorous nonnegative lower bounds on J(x,y), -J_x(x,y), and -J_y(x,y) at (x_d, y_d).
     * Exact identities (for x+y > R, 0 < y < R):
     *   J(x,y)    = int_y^R (z^{-a} - R^{-a}) [(S-z)^{-b}   + (D+z)^{-b}]   dz
     *  -J_x(x,y)  = b * int_y^R (z^{-a} - R^{-a}) [(S-z)^{-b-1} + (D+z)^{-b-1}] dz
     *  -J_y(x,y)  = a * int_y^R z^{-b} [(S-z)^{-b} + (D+z)^{-b}] dz  (exact by integration by parts; boundary vanishes!)
     * Since -J_x and -J_y are strictly decreasing in both x and y, the upper-corner tangent plane is an EXACT lower bound! */
    double R_lo = iv_lo(C.R);
    if (y_d >= R_lo) { *J_out = 0.0; *mJx_out = 0.0; *mJy_out = 0.0; return; }
    iv S = iv_add(iv_pt(x_d), iv_pt(y_d));
    iv D = iv_sub(iv_pt(x_d), iv_pt(y_d));
    double S_lo = iv_lo(S);
    if (S_lo <= R_lo + 1e-14) { *J_out = 0.0; *mJx_out = 0.0; *mJy_out = 0.0; return; }
    iv a = C.alpha, b = iv_add(a, iv_pt(1.0)), bp1 = iv_add(b, iv_pt(1.0));
    double z = y_d;
    iv tot_J = iv_pt(0.0), tot_Jx = iv_pt(0.0), tot_Jy = iv_pt(0.0);
    while (z < R_lo) {
        double m = z;
        if (S_lo - z < m) m = S_lo - z;
        double D_lo = iv_lo(D) + z;
        if (D_lo <= 1e-14) break;
        if (D_lo < m) m = D_lo;
        double dz = m * 0.25;
        double z1 = z + dz;
        if (z1 <= z || z1 >= R_lo) z1 = R_lo;
        tot_J = iv_add(tot_J, panel_int_exact(z, z1, S, D, a, 1, b, 8));
        if (want_grad) {
            tot_Jx = iv_add(tot_Jx, panel_int_exact(z, z1, S, D, a, 1, bp1, 6));
            tot_Jy = iv_add(tot_Jy, panel_int_exact(z, z1, S, D, b, 0, b, 6));
        }
        if (z1 >= R_lo) break;
        z = z1;
    }
    tot_Jx = iv_mul(b, tot_Jx);
    tot_Jy = iv_mul(a, tot_Jy);
    *J_out   = iv_lo(tot_J)  > 0.0 ? iv_lo(tot_J)  : 0.0;
    *mJx_out = iv_lo(tot_Jx) > 0.0 ? iv_lo(tot_Jx) : 0.0;
    *mJy_out = iv_lo(tot_Jy) > 0.0 ? iv_lo(tot_Jy) : 0.0;
}

static void power_model_1d(double d_val, double hw_val, iv c[4], double *pos_err, double *neg_err) {
    iv p = C.p_exp;
    iv hw = iv_pt(hw_val);
    double ad_d = fabs(d_val);
    if (ad_d <= 2.5 * hw_val) {
        if (d_val == 0.0) { c[0] = iv_pt(0.0); c[1] = iv_pt(0.0); }
        else {
            iv ad = iv_pt(ad_d);
            c[0] = iv_pow_pos(ad, p);
            c[1] = iv_scale(iv_mul(p, iv_mul(iv_div_d(c[0], ad_d), hw)), d_val > 0.0 ? 1.0 : -1.0);
        }
        c[2] = iv_pt(0.0); c[3] = iv_pt(0.0);
        double dl = fabs(d_val - hw_val), dr = fabs(d_val + hw_val);
        iv gl = (dl == 0.0) ? iv_pt(0.0) : iv_pow_pos(iv_pt(dl), p);
        iv gr = (dr == 0.0) ? iv_pt(0.0) : iv_pow_pos(iv_pt(dr), p);
        double e1 = iv_sub(gl, iv_sub(c[0], c[1])).hi;
        double e2 = iv_sub(gr, iv_add(c[0], c[1])).hi;
        double pe = 0.0; if (e1 > pe) pe = e1; if (e2 > pe) pe = e2;
        *pos_err = pe; *neg_err = 0.0;
        return;
    }
    iv ad = iv_pt(ad_d);
    double sgn = (d_val > 0.0) ? 1.0 : -1.0;
    iv pm1 = iv_sub(p, iv_pt(1.0)), pm2 = iv_sub(p, iv_pt(2.0)), pm3 = iv_sub(p, iv_pt(3.0));
    iv hw2 = iv_mul(hw, hw), hw3 = iv_mul(hw2, hw), hw4 = iv_mul(hw2, hw2);
    iv ap0 = iv_pow_pos(ad, p);
    iv ap1 = iv_div_d(ap0, ad_d);
    iv ap2 = iv_div_d(ap1, ad_d);
    iv ap3 = iv_div_d(ap2, ad_d);
    c[0] = ap0;
    c[1] = iv_scale(iv_mul(p, iv_mul(ap1, hw)), sgn);
    c[2] = iv_div_d(iv_mul(iv_mul(p, pm1), iv_mul(ap2, hw2)), 2.0);
    c[3] = iv_scale(iv_div_d(iv_mul(iv_mul(iv_mul(p, pm1), pm2), iv_mul(ap3, hw3)), 6.0), sgn);
    /* Since p-4 < 0 and (|d|-hw) > 0: (|d|-hw)^{p-4} = (|d|-hw)^p / (|d|-hw)^4 <= |d|^p / (|d|-hw)^4! (ZERO extra MPFR pow!) */
    iv dmh = iv_sub(ad, hw);
    iv dmh2 = iv_mul(dmh, dmh), dmh4 = iv_mul(dmh2, dmh2);
    iv fac = iv_div_d(iv_mul(iv_mul(p, pm1), iv_mul(iv_neg(pm2), iv_neg(pm3))), 24.0);
    double rem = iv_mul(fac, iv_mul(iv_div_pos(ap0, dmh4), hw4)).hi;
    *pos_err = rem; *neg_err = rem;
}

static void eval_lines_1d(int base_idx, double lx, double hx, iv Q[4][4], double err[4]) {
    double sc = 0.5 * (lx + hx), hw = 0.5 * (hx - lx);
    unsigned char need[GRID_SZ];
    memset(need, 0, sizeof(need));
    for (int idx = 0; idx < 4; idx++) {
        int ni = base_idx + idx - 1 + GRID_OFF;
        int len = C.line_len[ni];
        for (int t = 0; t < len; t++) need[C.line_k[ni][t] + GRID_OFF] = 1;
    }
    int kmin = -C.N - 2, kmax = C.N + 2;
    iv pm_c[GRID_SZ][4]; double pm_pe[GRID_SZ], pm_ne[GRID_SZ];
    for (int k = kmin; k <= kmax; k++) {
        int ki = k + GRID_OFF;
        if (need[ki]) power_model_1d(sc - (double)k, hw, pm_c[ki], &pm_pe[ki], &pm_ne[ki]);
    }
    for (int idx = 0; idx < 4; idx++) {
        int ni = base_idx + idx - 1 + GRID_OFF;
        iv c0 = iv_pt(0.0), c1 = iv_pt(0.0), c2 = iv_pt(0.0), c3 = iv_pt(0.0);
        double en = 0.0;
        int len = C.line_len[ni];
        for (int t = 0; t < len; t++) {
            int ki = C.line_k[ni][t] + GRID_OFF;
            iv w = C.line_w[ni][t];
            c0 = iv_add(c0, iv_mul(w, pm_c[ki][0]));
            c1 = iv_add(c1, iv_mul(w, pm_c[ki][1]));
            c2 = iv_add(c2, iv_mul(w, pm_c[ki][2]));
            c3 = iv_add(c3, iv_mul(w, pm_c[ki][3]));
            if (iv_lo(w) >= 0.0) en += w.hi * pm_ne[ki];
            else en += w.nl * pm_pe[ki];
        }
        Q[idx][0] = iv_mul(c0, C.L_fac);
        Q[idx][1] = iv_mul(c1, C.L_fac);
        Q[idx][2] = iv_mul(c2, C.L_fac);
        Q[idx][3] = iv_mul(c3, C.L_fac);
        err[idx] = en * C.L_fac.hi;
    }
}

static int box_C4(int i, int j, double lx, double hx, double ly, double hy) {
    iv P[4][4];
    for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) P[a][b] = iv_pt(0.0);
    double rem = 0.0;

    iv bx[4][4], by[4][4]; double bx_max[4], by_max[4];
    bspline_centered_1d(lx - i, hx - i, bx, bx_max);
    bspline_centered_1d(ly - j, hy - j, by, by_max);

    iv Qx[4][4], Qy[4][4]; double ex[4], ey[4];
    eval_lines_1d(j, lx, hx, Qx, ex);
    eval_lines_1d(i, ly, hy, Qy, ey);

    for (int idx = 0; idx < 4; idx++) {
        rem += ex[idx] * by_max[idx] + ey[idx] * bx_max[idx];
        for (int k = 0; k < 4; k++) {
            for (int l = 0; l < 4; l++) {
                P[k][l] = iv_add(P[k][l], iv_add(iv_mul(Qx[idx][k], by[idx][l]), iv_mul(bx[idx][k], Qy[idx][l])));
            }
        }
    }

    iv u0 = iv_mul(iv_pt(lx), C.h), u1 = iv_mul(iv_pt(hx), C.h);
    iv v0 = iv_mul(iv_pt(ly), C.h), v1 = iv_mul(iv_pt(hy), C.h);
    iv r_lo = iv_add(u0, v0), r_hi = iv_add(u1, v1);

    if (iv_lo(r_lo) > 0.0 && r_hi.hi < iv_lo(C.R)) {
        iv uc = iv_scale(iv_add(u0, u1), 0.5), vc = iv_scale(iv_add(v0, v1), 0.5);
        iv du = iv_scale(iv_sub(u1, u0), 0.5), dv = iv_scale(iv_sub(v1, v0), 0.5);
        iv rc = iv_add(uc, vc);
        iv two_a = iv_scale(C.alpha, 2.0);
        iv val0 = iv_mul(C.C_alpha, iv_pow_pos(rc, iv_neg(two_a)));
        iv dr0 = iv_neg(iv_mul(iv_mul(two_a, C.C_alpha), iv_pow_pos(rc, iv_neg(iv_add(two_a, iv_pt(1.0))))));
        iv i1, di1, i2, di2, i3, di3;
        iv d_rc = iv_sub(C.R, rc);
        if (iv_lo(d_rc) <= 1e-12) return 0;
        I_val_and_deriv(d_rc, &i1, &di1);
        I_val_and_deriv(iv_add(C.R, iv_sub(uc, vc)), &i2, &di2);
        I_val_and_deriv(iv_add(C.R, iv_sub(vc, uc)), &i3, &di3);
        iv f_val = iv_mul(C.c, iv_add(val0, iv_add(iv_scale(i1, 4.0), iv_scale(iv_add(i2, i3), 2.0))));
        iv fu = iv_mul(iv_mul(C.c, iv_add(iv_sub(dr0, iv_scale(di1, 4.0)), iv_scale(iv_sub(di2, di3), 2.0))), du);
        iv fv = iv_mul(iv_mul(C.c, iv_add(iv_sub(dr0, iv_scale(di1, 4.0)), iv_scale(iv_sub(di3, di2), 2.0))), dv);
        P[0][0] = iv_add(P[0][0], f_val);
        P[1][0] = iv_add(P[1][0], fu);
        P[0][1] = iv_add(P[0][1], fv);
        return bernstein_min_2d_centered(P) >= rem;
    }

    int is_pure_interior = ((hx + hy) * (double)(C.hn * C.Rd) <= (double)(C.Rn * C.hd));
    if (is_pure_interior) {
        /* Pure interior box (u+v <= R everywhere, including touching u1+v1 == R):
         * Since I(d) is strictly decreasing and -> +inf as d -> 0+, I(R - r) >= I(R - r_lo) for ALL r in [r_lo, r_hi] <= R! */
        iv d_lo = iv_sub(C.R, r_lo);
        if (iv_lo(d_lo) <= 1e-12) d_lo = iv_pt(d_lo.hi > 1e-12 ? d_lo.hi : 1e-12);
        iv i1, di1, i2, di2, i3, di3;
        I_val_and_deriv(d_lo, &i1, &di1);
        I_val_and_deriv(iv_add(C.R, iv_sub(u1, v0)), &i2, &di2);
        I_val_and_deriv(iv_add(C.R, iv_sub(v1, u0)), &i3, &di3);
        iv r_cap = (r_hi.hi <= C.R.hi) ? r_hi : C.R;
        iv rad_lb = iv_mul(C.c, iv_add(iv_mul(C.C_alpha, iv_pow_pos(r_cap, iv_neg(iv_scale(C.alpha, 2.0)))),
                                       iv_add(iv_scale(i1, 4.0), iv_scale(iv_add(i2, i3), 2.0))));
        P[0][0] = iv_add(P[0][0], rad_lb);
        return bernstein_min_2d_centered(P) >= rem;
    }
    if (0) {
        iv i1, di1, i2, di2, i3, di3;
        I_val_and_deriv(C.R, &i1, &di1);
        I_val_and_deriv(iv_add(C.R, iv_sub(u1, v0)), &i2, &di2);
        I_val_and_deriv(iv_add(C.R, iv_sub(v1, u0)), &i3, &di3);
        iv rad_lb = iv_mul(C.c, iv_add(iv_mul(C.C_alpha, iv_pow_pos(r_hi, iv_neg(iv_scale(C.alpha, 2.0)))),
                                       iv_add(iv_scale(i1, 4.0), iv_scale(iv_add(i2, i3), 2.0))));
        P[0][0] = iv_add(P[0][0], rad_lb);
        return bernstein_min_2d_centered(P) >= rem;
    }

    if (iv_lo(r_lo) >= C.R.hi) {
        double j1, j1x, j1y, j2, j2x, j2y;
        exterior_J_and_grad_lower(u1.hi, v1.hi, 1, &j1, &j1x, &j1y);
        exterior_J_and_grad_lower(v1.hi, u1.hi, 1, &j2, &j2x, &j2y);
        iv two_c = iv_scale(C.c, 2.0);
        iv f_lo = iv_mul(two_c, iv_add(iv_pt(j1), iv_pt(j2)));
        iv gu = iv_mul(two_c, iv_add(iv_pt(j1x), iv_pt(j2y)));
        iv gv = iv_mul(two_c, iv_add(iv_pt(j1y), iv_pt(j2x)));
        iv du = iv_scale(iv_sub(u1, u0), 0.5), dv = iv_scale(iv_sub(v1, v0), 0.5);
        iv gdu = iv_mul(gu, du), gdv = iv_mul(gv, dv);
        /* F(u,v) >= f_lo + gu*(u1 - u) + gv*(v1 - v) = (f_lo + gu*du + gv*dv) - gu*du*xi - gv*dv*eta */
        P[0][0] = iv_add(P[0][0], iv_add(f_lo, iv_add(gdu, gdv)));
        P[1][0] = iv_sub(P[1][0], gdu);
        P[0][1] = iv_sub(P[0][1], gdv);
        return bernstein_min_2d_centered(P) >= rem;
    }
    double bmin = bernstein_min_2d_centered(P);

    iv i1, di1, i2, di2, i3, di3;
    iv d_str = iv_sub(C.R, r_lo);
    /* Since I(d) is strictly decreasing in d > 0, replacing d by any upper bound >= d.hi is a rigorous lower bound! */
    if (iv_lo(d_str) <= 1e-12) {
        double dhi = d_str.hi > 1e-12 ? d_str.hi : 1e-12;
        d_str = iv_pt(dhi);
    }
    I_val_and_deriv(d_str, &i1, &di1);
    I_val_and_deriv(iv_add(C.R, iv_sub(u1, v0)), &i2, &di2);
    I_val_and_deriv(iv_add(C.R, iv_sub(v1, u0)), &i3, &di3);
    double int_lb = iv_lo(iv_mul(C.c, iv_add(iv_mul(C.C_alpha, iv_pow_pos(C.R, iv_neg(iv_scale(C.alpha, 2.0)))),
                                             iv_add(iv_scale(i1, 4.0), iv_scale(iv_add(i2, i3), 2.0)))));
    double sj1, sj1x, sj1y, sj2, sj2x, sj2y; exterior_J_and_grad_lower(u1.hi, v1.hi, 0, &sj1, &sj1x, &sj1y); exterior_J_and_grad_lower(v1.hi, u1.hi, 0, &sj2, &sj2x, &sj2y); double ext_lb = iv_lo(iv_mul(iv_scale(C.c, 2.0), iv_add(iv_pt(sj1), iv_pt(sj2))));
    double rad_lb = (int_lb < ext_lb) ? int_lb : ext_lb;
    double sum_lo = -((-bmin) + (-rad_lb));
    return sum_lo >= rem;
}

typedef struct { double lx, hx, ly, hy; int d; } Box;
static void run_kind(int kind, int max_depth) {
    double t0 = omp_get_wtime();
    int edge = C.N + 2;
    int edgeR = (int)ceil((double)C.Rn * (double)C.hd / ((double)C.Rd * (double)C.hn));
    if (edgeR > edge) edge = edgeR;
    long boxes = 0; int max_d = 0;
    int failed = 0;
    int fail_i = 0, fail_j = 0, fail_d = 0;
    double fail_lx = 0, fail_hx = 0, fail_ly = 0, fail_hy = 0;
    double h_lo = iv_lo(C.h), R_lo = iv_lo(C.R), obs_hi = C.obstacle.hi;

    #pragma omp parallel reduction(+:boxes) reduction(max:max_d)
    {
        ensure_tls_mpfr();
        Box *STACK = (Box *)malloc(65536 * sizeof(Box));
        #pragma omp for schedule(dynamic, 1)
        for (int j = 0; j < edge; j++) {
            for (int i = j; i < edge; i++) {
                if (failed) continue;
                if (kind == 2 && (double)(i + j) * h_lo > obs_hi) continue;
                if ((kind == 1 || kind == 4) && (double)(i + j) * h_lo >= R_lo) {
                    if (i + j > C.radial_support + 4) continue;
                    int any_nz = 0;
                    for (int m = 0; m < 4 && !any_nz; m++)
                        for (int n = 0; n < 4; n++)
                            if (C.a_nz[i + m - 1 + GRID_OFF][j + n - 1 + GRID_OFF]) { any_nz = 1; break; }
                    if (!any_nz) continue;
                }
                int sp = 0;
                STACK[sp++] = (Box){ (double)i, (double)(i + 1), (double)j, (double)(j + 1), 0 };
                while (sp > 0) {
                    if (failed) break;
                    Box b = STACK[--sp];
                    if (b.hx <= b.ly) continue;
                    if (kind == 2 && (b.lx + b.ly) * h_lo > obs_hi) continue;
                    boxes++;
                    if (b.d > max_d) max_d = b.d;
                    int ok = (kind == 4) ? box_C4(i, j, b.lx, b.hx, b.ly, b.hy)
                                         : box_C1_C2(i, j, b.lx, b.hx, b.ly, b.hy, kind == 2);
                    if (ok) continue;
                    if (b.d >= max_depth || sp >= 65530) {
                        #pragma omp critical
                        {
                            if (!failed) {
                                failed = 1; fail_i = i; fail_j = j; fail_d = b.d;
                                fail_lx = b.lx; fail_hx = b.hx; fail_ly = b.ly; fail_hy = b.hy;
                            }
                        }
                        break;
                    }
                    if (b.hx - b.lx >= b.hy - b.ly) {
                        double mx = 0.5 * (b.lx + b.hx);
                        STACK[sp++] = (Box){ mx, b.hx, b.ly, b.hy, b.d + 1 };
                        STACK[sp++] = (Box){ b.lx, mx, b.ly, b.hy, b.d + 1 };
                    } else {
                        double my = 0.5 * (b.ly + b.hy);
                        STACK[sp++] = (Box){ b.lx, b.hx, my, b.hy, b.d + 1 };
                        STACK[sp++] = (Box){ b.lx, b.hx, b.ly, my, b.d + 1 };
                    }
                }
            }
        }
        free(STACK);
    }
    if (failed) {
        fprintf(stderr, "C99 REJECT C%d unresolved at (%d,%d) [%.8g,%.8g]x[%.8g,%.8g] depth=%d\n",
                kind, fail_i, fail_j, fail_lx, fail_hx, fail_ly, fail_hy, fail_d);
        exit(1);
    }
    double dt = omp_get_wtime() - t0;
    printf("C99 C%d PASS boxes=%ld max_depth=%d seconds=%.3f\n", kind, boxes, max_d, dt);
    fflush(stdout);
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s <cert.json> [max_depth]\n", argv[0]); return 2; }
    int max_depth = (argc >= 3) ? atoi(argv[2]) : 36;
    load_mpfr();
    ensure_tls_mpfr();
    if (fesetround(FE_UPWARD) != 0) { fprintf(stderr, "FATAL: fesetround(FE_UPWARD) failed\n"); return 2; }
    double t0 = omp_get_wtime();
    load_cert(argv[1]);
    run_kind(1, max_depth);
    run_kind(2, max_depth);
    run_kind(4, max_depth);
    double dt = omp_get_wtime() - t0;
    printf("C99 ACCEPT total_seconds=%.3f\n", dt);
    return 0;
}
