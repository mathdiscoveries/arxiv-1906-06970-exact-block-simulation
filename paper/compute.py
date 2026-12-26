"""Hermetic exact rational verification of the erasure counterexample to
Conjecture 1 of arXiv:1906.06970v1, including the direct-deconvolution window,
critical erasure-threshold brackets, and Frobenius semigroup tiling."""

# Standard Library
from collections import Counter
from fractions import Fraction
from itertools import product

# First Party
from ouropen_emit import Emitter

U_ALPH = (0, 1, 2)
V_ALPH = (None, 0, 1, 2)
X_ALPH = (False, True)
Y_ALPH = (None, False, True)

W_U = {0: 1, 1: 3, 2: 4}
W_X = {False: 1, True: 3}
P_U = {u: Fraction(W_U[u], 8) for u in U_ALPH}
P_X = {x: Fraction(W_X[x], 4) for x in X_ALPH}
EPS0 = Fraction(1, 100000)
Q_ERASE = Fraction(1, 16)


def ch_u(u, v):
    if v is None:
        return EPS0
    return (1 - EPS0) if v == u else Fraction(0)


def ch_x(x, y):
    if y is None:
        return Q_ERASE
    return (1 - Q_ERASE) if y == x else Fraction(0)


def p_uv(u, v):
    return P_U[u] * ch_u(u, v)


def p_xy(x, y):
    return P_X[x] * ch_x(x, y)


def part2_pair(a, b):
    table = {
        (0, 2): (False, False),
        (1, 2): (False, True),
        (2, 1): (True, False),
    }
    return table.get((a, b), (True, True))


def part3_trip(a, b, c):
    table = {
        (0, 0, 2): (False, False, False),
        (0, 2, 0): (False, False, False),
        (0, 1, 2): (False, False, True),
        (0, 2, 1): (False, False, True),
        (1, 0, 2): (False, True, False),
        (1, 2, 0): (False, True, False),
        (2, 0, 1): (True, False, False),
        (2, 1, 0): (True, False, False),
        (1, 1, 2): (False, True, True),
        (1, 2, 1): (False, True, True),
        (2, 1, 1): (True, False, True),
        (1, 1, 1): (True, False, True),
        (0, 1, 1): (True, False, True),
        (1, 2, 2): (True, True, False),
        (0, 2, 2): (True, True, False),
        (2, 0, 0): (True, True, False),
        (0, 0, 1): (True, True, False),
        (0, 0, 0): (True, True, False),
    }
    return table.get((a, b, c), (True, True, True))


def prod_frac(vals):
    out = Fraction(1)
    for val in vals:
        out *= val
    return out


def verify_exact_block(n, part_fn):
    """Build Alice's partition map and Bob's exact deconvolution kernel at block
    length n, verify stochasticity, and verify exact induced product law."""
    q_e = (1 - EPS0)**n
    p_e = 1 - q_e
    all_none_y = (None,) * n

    u_blocks = list(product(U_ALPH, repeat=n))
    v_blocks = list(product(V_ALPH, repeat=n))
    x_blocks = list(product(X_ALPH, repeat=n))
    y_blocks = list(product(Y_ALPH, repeat=n))

    push = {xb: Fraction(0) for xb in x_blocks}
    for ub in u_blocks:
        push[part_fn(*ub)] += prod_frac(P_U[u] for u in ub)
    for xb in x_blocks:
        if push[xb] != prod_frac(P_X[x] for x in xb):
            return False, None, None, None

    k_y = {}
    min_complete_all_erase = None
    for vb in v_blocks:
        if any(v is None for v in vb):
            row = {yb: (Fraction(1) if yb == all_none_y else Fraction(0))
                   for yb in y_blocks}
        else:
            xb = part_fn(*vb)
            row = {}
            for yb in y_blocks:
                q_yx = prod_frac(ch_x(xb[i], yb[i]) for i in range(n))
                if yb == all_none_y:
                    val = (q_yx - p_e) / q_e
                    if (min_complete_all_erase is None
                            or val < min_complete_all_erase):
                        min_complete_all_erase = val
                else:
                    val = q_yx / q_e
                row[yb] = val
        if any(val < 0 for val in row.values()) or sum(row.values()) != 1:
            return False, None, None, None
        k_y[vb] = row

    induced = {(xb, yb): Fraction(0) for xb in x_blocks for yb in y_blocks}
    for ub in u_blocks:
        xb = part_fn(*ub)
        p_u_blk = prod_frac(P_U[u] for u in ub)
        supp_v = list(product(*((None, u) for u in ub)))
        for vb in supp_v:
            p_uv_blk = p_u_blk * prod_frac(
                ch_u(ub[i], vb[i]) for i in range(n))
            row = k_y[vb]
            for yb, ky_val in row.items():
                if ky_val:
                    induced[(xb, yb)] += p_uv_blk * ky_val

    exact_cells = 0
    for xb in x_blocks:
        for yb in y_blocks:
            target = prod_frac(p_xy(xb[i], yb[i]) for i in range(n))
            if induced[(xb, yb)] != target:
                return False, None, None, None
            exact_cells += 1

    return True, exact_cells, p_e, min_complete_all_erase


def main():
    e = Emitter()

    # 1. Marginal and joint PMF normalization.
    e.check('p_u_pmf', sum(P_U.values()) == 1 and all(v > 0 for v in P_U.values()))
    e.check('p_x_pmf', sum(P_X.values()) == 1 and all(v > 0 for v in P_X.values()))
    puv_sum = sum(p_uv(u, v) for u in U_ALPH for v in V_ALPH)
    pxy_sum = sum(p_xy(x, y) for x in X_ALPH for y in Y_ALPH)
    e.check('p_uv_pmf', puv_sum == 1)
    e.check('p_xy_pmf', pxy_sum == 1)

    # 2. Connected bipartite support graph => C_GK(U;V) = 0.
    pos_edges = [(u, v) for u in U_ALPH for v in V_ALPH if p_uv(u, v) > 0]
    e.check('star_connectivity',
            all(p_uv(u, None) > 0 for u in U_ALPH) and len(pos_edges) == 6)

    # 3. Scalar Markov impossibility: split-symbol erasure bound & subset sums.
    min_unerased = min(p_uv(u, u) for u in U_ALPH)
    e.check('min_unerased_exceeds_q', min_unerased == Fraction(99999, 800000)
            and min_unerased > Q_ERASE)
    subset_sums = sorted({
        sum(P_U[u] for i, u in enumerate(U_ALPH) if (mask >> i) & 1)
        for mask in range(1 << len(U_ALPH))
    })
    e.check('subset_sum_misses_quarter', P_X[False] not in subset_sums)
    e.check('subset_sum_count', len(subset_sums) == 7)
    min_subset_gap = min(abs(s - P_X[False]) for s in subset_sums)
    e.check('subset_sum_min_gap', min_subset_gap == Fraction(1, 8))

    # 4. Exact n = 2 and n = 3 block simulations (all joint cells exact).
    ok2, cells2, pe2, min_k2 = verify_exact_block(2, part2_pair)
    ok3, cells3, pe3, min_k3 = verify_exact_block(3, part3_trip)
    e.check('exact_block_n2', ok2 and cells2 == 36 and pe2 <= Q_ERASE**2)
    e.check('exact_block_n3', ok3 and cells3 == 216 and pe3 <= Q_ERASE**3)

    # 5. Residual fiber of 111 in part3_trip and atom-weight spectra.
    resid3 = sorted(
        (a, b, c) for a, b, c in product(U_ALPH, repeat=3)
        if part3_trip(a, b, c) == (True, True, True)
    )
    resid3_wt = sum(W_U[a] * W_U[b] * W_U[c] for a, b, c in resid3)
    e.check('resid3_count_and_weight', len(resid3) == 9 and resid3_wt == 216)
    e.check('resid3_explicit_set', resid3 == [
        (0, 1, 0), (1, 0, 0), (1, 0, 1),
        (1, 1, 0), (2, 0, 2), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2),
    ])

    spec2 = Counter(W_U[a] * W_U[b] for a, b in product(U_ALPH, repeat=2))
    spec3 = Counter(W_U[a] * W_U[b] * W_U[c] for a, b, c in product(U_ALPH, repeat=3))
    e.check('atom_spectra_totals',
            sum(k * v for k, v in spec2.items()) == 64
            and sum(k * v for k, v in spec3.items()) == 512)

    # 6. Direct single-block deconvolution window n = 1..6.
    budget_ok = {n: (1 - (1 - EPS0)**n) <= Q_ERASE**n for n in range(1, 7)}
    e.check('direct_window_n123_only',
            budget_ok == {1: True, 2: True, 3: True, 4: False, 5: False, 6: False})
    pe1 = 1 - (1 - EPS0)**1
    pe4 = 1 - (1 - EPS0)**4
    pe5 = 1 - (1 - EPS0)**5
    pe6 = 1 - (1 - EPS0)**6
    e.check('n4_first_direct_failure', pe4 > Q_ERASE**4)

    # 7. Exact tightest unit-fraction brackets for eps_b* = 1 - (1 - q^b)^(1/b).
    def tight_unit_bracket(b):
        m = b * (Q_ERASE.denominator**b)
        while (1 - Fraction(1, m))**b >= 1 - Q_ERASE**b:
            m -= 1
        return Fraction(1, m + 1), Fraction(1, m)

    eps2_lo, eps2_hi = tight_unit_bracket(2)
    e.check('eps2_bracket',
            (1 - eps2_lo)**2 > 1 - Q_ERASE**2
            and (1 - eps2_hi)**2 < 1 - Q_ERASE**2
            and eps2_lo == Fraction(1, 512)
            and eps2_hi == Fraction(1, 511))

    bernoulli_eps = Fraction(1, 3 * (Q_ERASE.denominator**3))
    eps3_lo, eps3_hi = tight_unit_bracket(3)
    e.check('eps3_bracket',
            (1 - bernoulli_eps)**3 > 1 - Q_ERASE**3
            and (1 - eps3_lo)**3 > 1 - Q_ERASE**3
            and (1 - eps3_hi)**3 < 1 - Q_ERASE**3
            and EPS0 < bernoulli_eps < eps3_lo < eps3_hi)

    # 8. Frobenius semigroup <2, 3> covers every n >= 2 (checked up to 100); 1 excluded.
    def frob_decomp(n):
        if n % 2 == 0:
            return (n // 2, 0)
        return ((n - 3) // 2, 1)

    e.check('frobenius_semigroup',
            all(2 * a + 3 * b == n and a >= 0 and b >= 0
                for n in range(2, 101)
                for a, b in [frob_decomp(n)]))
    e.check('frobenius_excludes_one',
            not any(2 * a + 3 * b == 1 for a in range(3) for b in range(3)))

    # Emit exact integers and rationals for manuscript binding via \val{...}.
    e.emit('puv_cells', len(U_ALPH) * len(V_ALPH),
           note='Number of cells in source joint table p_UV')
    e.emit('puv_row1_1', (p_uv(1, 1) * min_unerased.denominator).numerator,
           note='Scaled cell 800000 * p_UV(1, 1) = 299997')
    e.emit('puv_row2_2', (p_uv(2, 2) * min_unerased.denominator).numerator,
           note='Scaled cell 800000 * p_UV(2, 2) = 399996')
    wt2_01 = int(64 * P_X[False] * P_X[True])
    wt2_11 = int(64 * P_X[True]**2)
    wt3_111 = int(512 * P_X[True]**3)
    e.emit('wt2_01', wt2_01,
           note='Scaled target weight 64 * p_X(0) * p_X(1) = 12 at n = 2')
    e.emit('wt2_11', wt2_11,
           note='Scaled target weight 64 * p_X(1)^2 = 36 at n = 2')
    e.emit('wt3_111', wt3_111,
           note='Scaled target weight 512 * p_X(1)^3 = 216 at n = 3')
    part3_other_wt = sum(
        W_U[a] * W_U[b] * W_U[c]
        for a, b, c in product(U_ALPH, repeat=3)
        if part3_trip(a, b, c) != (True, True, True)
    )
    e.emit('part3_other_sum', part3_other_wt,
           note='Total scaled weight 296 of the seven non-111 fibers at n = 3')
    e.emit('pxy_cells', len(X_ALPH) * len(Y_ALPH),
           note='Number of cells in target joint table p_XY')
    e.emit('support_edges', len(pos_edges),
           note='Positive-probability edges in bipartite support of p_UV')
    e.emit('min_unerased_num', min_unerased.numerator,
           note='Numerator of min_u p_UV(u, u) = 99999/800000')
    e.emit('min_unerased_den', min_unerased.denominator,
           note='Denominator of min_u p_UV(u, u) = 99999/800000')
    e.emit('q_common_num', (Q_ERASE * min_unerased.denominator).numerator,
           note='Target erasure 1/16 scaled to denominator 800000')
    e.emit('erasure_gap_num', (min_unerased - Q_ERASE).numerator,
           note='Numerator of scalar erasure excess 49999/800000')
    e.emit('distinct_subset_sums', len(subset_sums),
           note='Number of distinct subset sums of (1/8, 3/8, 4/8)')
    e.emit('cells_n2', cells2,
           note='Total target joint cells verified exact at n = 2')
    e.emit('cells_n3', cells3,
           note='Total target joint cells verified exact at n = 3')
    e.emit('pe2_num', pe2.numerator,
           note='Numerator of source block-erasure probability p_E(2)')
    e.emit('pe2_den', pe2.denominator,
           note='Denominator of source block-erasure probability p_E(2)')
    e.emit('q2_den', (Q_ERASE**2).denominator,
           note='Denominator of target all-erased probability (1/16)^2 = 1/256')
    e.emit('pe3_num', pe3.numerator,
           note='Numerator of source block-erasure probability p_E(3)')
    e.emit('pe3_den', pe3.denominator,
           note='Denominator of source block-erasure probability p_E(3)')
    e.emit('q3_den', (Q_ERASE**3).denominator,
           note='Denominator of target all-erased probability (1/16)^3 = 1/4096')
    e.emit('q4_den', (Q_ERASE**4).denominator,
           note='Denominator of target all-erased probability (1/16)^4 = 1/65536')
    e.emit('q5_den', (Q_ERASE**5).denominator,
           note='Denominator of target all-erased probability (1/16)^5 = 1/1048576')
    e.emit('q6_den', (Q_ERASE**6).denominator,
           note='Denominator of target all-erased probability (1/16)^6 = 1/16777216')
    e.emit('min_k2_num', min_k2.numerator,
           note='Numerator of Bob minimum complete-row all-erased probability at n = 2')
    e.emit('min_k2_den', min_k2.denominator,
           note='Denominator of Bob minimum complete-row all-erased probability at n = 2')
    e.emit('min_k3_num', min_k3.numerator,
           note='Numerator of Bob minimum complete-row all-erased probability at n = 3')
    e.emit('min_k3_den', min_k3.denominator,
           note='Denominator of Bob minimum complete-row all-erased probability at n = 3')
    e.emit('bernoulli_den', bernoulli_eps.denominator,
           note='Denominator of Bernoulli sufficient threshold 1/12288 for n = 3')
    e.emit('eps3_lo_den', eps3_lo.denominator,
           note='Denominator of tight lower unit-fraction bound 1/12287 on eps_3*')
    e.emit('eps3_hi_den', eps3_hi.denominator,
           note='Denominator of tight upper unit-fraction bound 1/12286 on eps_3*')
    e.emit('eps2_hi_den', eps2_hi.denominator,
           note='Denominator of tight upper unit-fraction bound 1/511 on eps_2*')
    e.emit('n1_slack_ratio', int(Q_ERASE // pe1),
           note='Exact ratio (1/16)/p_E(1) = 6250 at n = 1')
    e.emit('n2_slack_ratio_floor', int((Q_ERASE**2) // pe2),
           note='Integer floor of target-to-source erasure ratio (1/256)/p_E(2)')
    e.emit('n3_slack_ratio_floor', int((Q_ERASE**3) // pe3),
           note='Integer floor of target-to-source erasure ratio (1/4096)/p_E(3)')
    e.emit('n4_overrun_x100_floor', int((100 * pe4) // (Q_ERASE**4)),
           note='Integer floor of 100 * p_E(4)/(1/65536) = 262 at n = 4')
    e.emit('n5_overrun_floor', int(pe5 // (Q_ERASE**5)),
           note='Integer floor of p_E(5)/(1/1048576) at n = 5')
    e.emit('n6_overrun_floor', int(pe6 // (Q_ERASE**6)),
           note='Integer floor of p_E(6)/(1/16777216) at n = 6')
    e.save()


if __name__ == '__main__':
    main()
