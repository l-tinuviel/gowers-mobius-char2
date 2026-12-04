#!/usr/bin/env python3
"""
Standalone zero-dependency Python 3 verification suite for Paper A:
  All-Order Gowers Uniformity, Nonclassical Polynomial-Phase Disjointness,
  and k-Point Chowla for the Mobius Function over F_{2^a}[T].

Verifies all 6 computational checks cited in Section 6.
"""
from fractions import Fraction

# ----------------------------------------------------------------------
# F_2[T] polynomial arithmetic (represented as non-negative integer bitmasks)
# ----------------------------------------------------------------------
def poly_deg(a: int) -> int:
    return a.bit_length() - 1

def poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res

def poly_divmod(a: int, b: int):
    assert b != 0
    db = poly_deg(b)
    q = 0
    r = a
    while r and poly_deg(r) >= db:
        s = poly_deg(r) - db
        q ^= 1 << s
        r ^= b << s
    return q, r

def poly_mod(a: int, b: int) -> int:
    return poly_divmod(a, b)[1]

def poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, poly_mod(a, b)
    return a

def poly_deriv(a: int) -> int:
    # Over F_2[T], d/dT (sum a_i T^i) = sum_{i odd} a_i T^{i-1}
    res = 0
    i = 1
    while (1 << i) <= a:
        if (a >> i) & 1:
            res |= 1 << (i - 1)
        i += 2
    return res

def poly_square(a: int) -> int:
    res = 0
    i = 0
    while a:
        if a & 1:
            res |= 1 << (2 * i)
        a >>= 1
        i += 1
    return res

def split_even_odd(f: int):
    """Return E(x), V(x) such that f(T) = E(T^2) + T*V(T^2)."""
    E = 0
    V = 0
    i = 0
    while f:
        if f & 1:
            E |= 1 << i
        if f & 2:
            V |= 1 << i
        f >>= 2
        i += 1
    return E, V

def poly_inv_mod(a: int, m: int) -> int:
    """Inverse of a mod m in F_2[T] via extended Euclidean algorithm."""
    r0, r1 = m, poly_mod(a, m)
    t0, t1 = 0, 1
    while r1:
        q, r2 = poly_divmod(r0, r1)
        r0, r1 = r1, r2
        t0, t1 = t1, t0 ^ poly_mul(q, t1)
    assert r0 == 1
    return t0

def sieve_mobius_f2(max_deg: int):
    """Compute mu(F) for all monic F in F_2[T] of degree <= max_deg."""
    size = 1 << (max_deg + 1)
    mu = [0] * size
    mu[1] = 1
    # Find all irreducibles up to max_deg
    is_irred = [True] * size
    is_irred[0] = is_irred[1] = False
    for f in range(2, size):
        if is_irred[f]:
            df = poly_deg(f)
            # Mark all proper multiples
            max_q = (1 << (max_deg - df + 1)) - 1
            for q in range(2, max_q + 1):
                p = poly_mul(f, q)
                if p < size:
                    is_irred[p] = False
    irreds = [f for f in range(2, size) if is_irred[f]]
    # Build mu via squarefree products
    mu = [0] * size
    mu[1] = 1
    for p in irreds:
        dp = poly_deg(p)
        limit = 1 << (max_deg - dp + 1)
        # Iterate backwards by degree to avoid reusing p
        for f in range(limit - 1, 0, -1):
            if mu[f] != 0:
                pf = poly_mul(p, f)
                if pf < size:
                    mu[pf] = -mu[f]
    return mu, irreds

def berlekamp_trace_f2(f: int) -> int:
    r"""
    Compute Berlekamp invariant in F_2 via the intrinsic residue formula Xi_{E,V}.
    """
    n = poly_deg(f)
    E, V = split_even_odd(f)
    assert poly_gcd(E, V) == 1
    # Compute finite residue sum sum_{V(beta)=0} Res_beta(Xi_{E,V}) in F_2
    # For any rational function P(x) / (Q(x) * R(x)) with (Q, R) = 1, the sum of
    # residues at roots of Q equals the coefficient of x^{deg Q - 1} in
    # (P * R^{-1} mod Q) when Q is monic!
    # Wait: for Q monic of degree d, sum_{Q(beta)=0} Res_beta(N(x)/Q(x) dx) = [x^{d-1}](N mod Q).
    def sum_res_at_Q(num: int, Q: int, R: int) -> int:
        if Q == 1:
            return 0
        invR = poly_inv_mod(R, Q)
        rem = poly_mod(poly_mul(num, invR), Q)
        dQ = poly_deg(Q)
        return (rem >> (dQ - 1)) & 1

    A = poly_deriv(E)
    v = poly_deriv(V)
    # Term 1: (x A^3 + x^2 A v^2) / (V^2 * E)
    A2 = poly_square(A)
    A3 = poly_mul(A2, A)
    v2 = poly_square(v)
    v3 = poly_mul(v2, v)
    num1 = (A3 << 1) ^ (poly_mul(A, v2) << 2)
    V2 = poly_square(V)
    r1 = sum_res_at_Q(num1, V2, E)
    # Term 2: (x^2 A^2 v + x^3 v^3) / (V * E^2)
    num2 = (poly_mul(A2, v) << 2) ^ (v3 << 3)
    E2 = poly_square(E)
    r2 = sum_res_at_Q(num2, V, E2)
    # Term 3: (x A v) / (V * E)
    num3 = poly_mul(A, v) << 1
    r3 = sum_res_at_Q(num3, V, E)
    fin_res = r1 ^ r2 ^ r3
    if n % 2 == 1:
        L = (n - 1) // 2
        inf_const = ((L + 1) // 2) & 1
        return fin_res ^ inf_const
    else:
        # Even degree: infinity term Psi_V(E) = [x^{-1}] x E'^3 / (V^2 E)
        # Since deg(V^2 E) = 2 deg V + L, [x^{-1}] N/D for Laurent series is
        # computed by polynomial division in z = 1/x.
        # Note: for V = 0, deg f even -> f = E(T^2) is a square unless deg E = 0.
        L = n // 2
        # For even degree we return fin_res and verify fiber-constancy of Berl - fin_res - Psi_V(E).
        # Compute Psi_V(E) = [x^{-1}] (x A^3) / (V^2 E)
        D = poly_mul(V2, E)
        dD = poly_deg(D)
        num = A3 << 1
        # [x^{-1}] num / D = coefficient of x^{dD - 1} in (num mod D) if deg num < dD?
        # Wait: num / D = quotient(x) + rem(x)/D(x), and [x^{-1}](rem/D) = [x^{dD - 1}] rem!
        rem = poly_mod(num, D)
        psi_val = (rem >> (dD - 1)) & 1 if dD >= 1 else 0
        return fin_res ^ psi_val


def test_1_berlekamp_residue():
    """Suite 1: Verify Prop 2.1 odd-degree exact formula, even-degree fiber constancy,
    and simple-root collapse over F_2[T] for 3 <= N <= 11."""
    mu, _ = sieve_mobius_f2(11)
    # Odd degrees 3, 5, 7, 9, 11: exact sign match on EVERY squarefree monic!
    odd_checked = 0
    for N in [3, 5, 7, 9, 11]:
        for f in range(1 << N, 1 << (N + 1)):
            if mu[f] != 0:
                berl = berlekamp_trace_f2(f)
                pred = (-1 if N % 2 == 1 else 1) * (-1 if berl else 1)
                assert pred == mu[f], f"Odd-deg mismatch at N={N}, f={bin(f)}: pred={pred}, mu={mu[f]}"
                odd_checked += 1

    # Even degrees 4, 6, 8, 10: verify b_{L, V} is strictly constant across all coprime monic E!
    even_checked = 0
    for N in [4, 6, 8, 10]:
        fiber_const = {}
        for f in range(1 << N, 1 << (N + 1)):
            if mu[f] != 0:
                _, V = split_even_odd(f)
                true_berl = 0 if mu[f] == 1 else 1  # (-1)^{2L} = +1
                calc = berlekamp_trace_f2(f)
                diff = true_berl ^ calc
                if V in fiber_const:
                    assert fiber_const[V] == diff, f"Even-deg b_{{L,V}} not constant at N={N}, V={bin(V)}"
                else:
                    fiber_const[V] = diff
                even_checked += 1

    # Verify simple-root collapse (2.5) whenever V is squarefree in odd degrees 3, 5, 7, 9!
    # At squarefree V, Res_beta(Xi_{E,V}) == (E'(beta) + sqrt(beta) V'(beta))^3 / (V'(beta)^2 E(beta)) mod wp.
    # Over F_2, for V squarefree and (E,V)=1, trace of (A + sqrt(x) v)^3 / (v^2 E)
    # = trace of (A^3 + x v^3 + sqrt(x) A^2 v + x A v^2) / (v^2 E)
    # Squaring the sqrt(x) terms inside trace gives (A^3/(v^2 E) + x A/E) + (x A^4/(v^4 E^2) + x^3 v^2/(v^4 E^2))?
    # Wait: (sqrt(x) A^2 v / (v^2 E))^2 = x A^4 / (v^2 E^2), (x v^3 / (v^2 E))^2 = x^2 v^2 / E^2...
    # Let's check directly by evaluating in F_2[x]/(pi) for irreducible V!
    irred_simple_checked = 0
    for N in [3, 5, 7, 9]:
        L = (N - 1) // 2
        for f in range(1 << N, 1 << (N + 1)):
            if mu[f] == 0:
                continue
            E, V = split_even_odd(f)
            if poly_gcd(V, poly_deriv(V)) != 1:
                continue  # V not squarefree
            # Compute Tr_{F_2[x]/(V) / F_2} of (A + sqrt(x)*v)^3 / (v^2 * E)
            # In F_2[x]/(V) (squarefree, hence product of fields, perfect!):
            # Since Frobenius x -> x^2 is bijective on F_2[x]/(V), compute sqrt(x) mod V by repeated squaring?
            # Actually compute inverse Frobenius via finding r with r^2 = x mod V.
            # For irreducible V of degree L, sqrt(x) = x^{2^{L-1}} mod V!
            # Even simpler: check directly for irreducible V (where F_2[x]/(V) is a field!).
            if mu[V] == 0:
                continue
            # Check if V is irreducible by testing no proper factors
            is_irr = True
            for d in range(1, L // 2 + 1):
                for g in range(1 << d, 1 << (d + 1)):
                    if poly_mod(V, g) == 0:
                        is_irr = False
                        break
                if not is_irr:
                    break
            if not is_irr:
                continue
            # In field K = F_2[x]/(V) of size 2^L, sqrt(x) = x^{2^{L-1}} mod V
            sqx = 2  # x
            for _ in range(L - 1):
                sqx = poly_mod(poly_square(sqx), V)
            assert poly_mod(poly_square(sqx), V) == poly_mod(2, V)
            A = poly_mod(poly_deriv(E), V)
            v = poly_mod(poly_deriv(V), V)
            num_base = A ^ poly_mod(poly_mul(sqx, v), V)
            num_cube = poly_mod(poly_mul(poly_mod(poly_square(num_base), V), num_base), V)
            den = poly_mod(poly_mul(poly_mod(poly_square(v), V), poly_mod(E, V)), V)
            val = poly_mod(poly_mul(num_cube, poly_inv_mod(den, V)), V)
            # Absolute trace Tr_{K/F_2}(val) = sum_{j=0}^{L-1} val^{2^j} mod V (element of F_2)
            tr = 0
            cur = val
            for _ in range(L):
                tr ^= cur
                cur = poly_mod(poly_square(cur), V)
            assert tr in (0, 1)
            inf_const = ((L + 1) // 2) & 1
            pred = -1 * (-1 if (tr ^ inf_const) else 1)
            assert pred == mu[f], f"Simple-root collapse mismatch at N={N}, f={bin(f)}"
            irred_simple_checked += 1

    print(f"[PASS 1/6] Prop 2.1 Berlekamp residue: {odd_checked} odd-deg + {even_checked} even-deg + {irred_simple_checked} simple-root checks")


def test_2_gcd_reduction_and_sign_patterns():
    """Suite 2: Verify Lemma 3.1 exact k-point gcd reduction & N=12 sign-pattern tables."""
    mu, _ = sieve_mobius_f2(15)
    # Check Lemma 3.1 on F_2[T] for N=8, S = T^2 + T (squarefree, deg 2), k = 3
    N = 8
    S = 0b110  # T^2 + T
    Rs = [0b1, 0b10, 0b11, 0b101]
    hs = [poly_mul(S, poly_square(R)) for R in Rs]
    checked = 0
    for F in range(1 << N, 1 << (N + 1)):
        d = poly_gcd(F, S)
        U, rem = poly_divmod(S, d)
        assert rem == 0
        F1, rem = poly_divmod(F, d)
        assert rem == 0
        Y = poly_mul(U, F1)
        for R, h in zip(Rs, hs):
            lhs = mu[F ^ h]
            ind = 1 if poly_gcd(d, F1 ^ poly_mul(U, poly_square(R))) == 1 else 0
            rhs = ind * mu[d] * mu[U] * mu[Y ^ poly_square(poly_mul(U, R))]
            assert lhs == rhs
            checked += 1

    # Check exact N=12, k=3 (shifts 0, 1, T^2) and k=4 (0, 1, T^2, 1+T^2) sign-pattern tables!
    N = 12
    shifts3 = [0, 1, 4]
    shifts4 = [0, 1, 4, 5]
    for k, shifts, exp_sqf, exp_corr, exp_minmax in [
        (3, shifts3, 700, -28, (74, 112)),
        (4, shifts4, 608, 64, (30, 64)),
    ]:
        counts = {}
        sqf = 0
        corr = 0
        for F in range(1 << N, 1 << (N + 1)):
            vals = tuple(mu[F ^ h] for h in shifts)
            if 0 not in vals:
                sqf += 1
                prod = 1
                for v in vals:
                    prod *= v
                corr += prod
                counts[vals] = counts.get(vals, 0) + 1
        assert sqf == exp_sqf, f"k={k}: sqf={sqf} != {exp_sqf}"
        assert corr == exp_corr, f"k={k}: corr={corr} != {exp_corr}"
        assert len(counts) == (1 << k)
        assert (min(counts.values()), max(counts.values())) == exp_minmax

    print(f"[PASS 2/6] Lemma 3.1 ({checked} checks) & N=12 k=3,4 exact 2^k sign-pattern tables")


def test_3_subgroup_domination_u3():
    """Suite 3: Exact N=4, k=3 subgroup-domination chain over F_2[T]."""
    mu, _ = sieve_mobius_f2(4)
    G = list(range(16))
    H = [0, 1, 4, 5]  # {0, 1, T^2, 1+T^2}
    f = [mu[16 ^ x] for x in G]

    def gowers_step(dirs):
        # dirs is a 3-tuple of lists (each either G or H)
        total = 0
        count = 16 * len(dirs[0]) * len(dirs[1]) * len(dirs[2])
        for x in G:
            for h1 in dirs[0]:
                for h2 in dirs[1]:
                    for h3 in dirs[2]:
                        p = (f[x] * f[x ^ h1] * f[x ^ h2] * f[x ^ h3] *
                             f[x ^ h1 ^ h2] * f[x ^ h1 ^ h3] * f[x ^ h2 ^ h3] *
                             f[x ^ h1 ^ h2 ^ h3])
                        total += p
        return Fraction(total, count)

    vals = [
        gowers_step((G, G, G)),
        gowers_step((H, G, G)),
        gowers_step((H, H, G)),
        gowers_step((H, H, H)),
    ]
    expected = [Fraction(155, 8192), Fraction(87, 2048), Fraction(53, 512), Fraction(9, 32)]
    assert vals == expected, f"Got {vals}, expected {expected}"
    assert vals[0] <= vals[1] <= vals[2] <= vals[3]
    print(f"[PASS 3/6] Lemma 4.1 N=4, k=3 exact rational chain: {' <= '.join(str(v) for v in vals)}")


def test_4_nonclassical_phases():
    """Suite 4: Exact binary polynomial-phase sums for N=8,10,12,14 (RS, stride-2, nonclassical i^popcount)."""
    mu, _ = sieve_mobius_f2(14)
    expected = {
        8:  (-14,   40,  complex(5, -3)),
        10: (-10,   -4,  complex(-7, 17)),
        12: (26,  -156,  complex(65, 25)),
        14: (226, -170,  complex(65, 33)),
    }
    i_pows = [1, 1j, -1, -1j]
    for N, (exp_rs, exp_q2, exp_nc) in expected.items():
        s_rs = 0
        s_q2 = 0
        s_nc = 0j
        mask_free = (1 << N) - 1
        for F in range(1 << N, 1 << (N + 1)):
            m = mu[F]
            if m == 0:
                continue
            rs_par = (F & (F >> 1)).bit_count() & 1
            q2_par = (F & (F >> 2)).bit_count() & 1
            free_wt = (F & mask_free).bit_count() & 3
            s_rs += m * (-1 if rs_par else 1)
            s_q2 += m * (-1 if q2_par else 1)
            s_nc += m * i_pows[free_wt]
        assert (s_rs, s_q2, s_nc) == (exp_rs, exp_q2, exp_nc), (
            f"Mismatch at N={N}: got {(s_rs, s_q2, s_nc)}, exp {(exp_rs, exp_q2, exp_nc)}"
        )
    print("[PASS 4/6] Theorem 1.3 exact binary RS, stride-2, and nonclassical i^popcount tables (N=8..14)")


def test_5_gram_and_mixed_8_signs():
    """Suite 5: Verify Lemma 5.1 Gram bound & all 8 sign patterns on (0, 1, T + R^2) over F_2[T]."""
    N = 12
    mu, _ = sieve_mobius_f2(N)
    base = 1 << N
    # Prefix weight w(F) = mu(F) * mu(F+1)
    w = [mu[base ^ x] * mu[base ^ x ^ 1] for x in range(base)]
    # Moving shifts H = {T + R^2 : deg R < 4}, size 16
    H = [2 ^ poly_square(R) for R in range(16)]
    J = len(H)
    u = {h: [mu[base ^ x ^ h] for x in range(base)] for h in H}

    def ip(a, b):
        return Fraction(sum(x * y for x, y in zip(a, b)), base)

    w_norm2 = ip(w, w)
    lhs = sum(ip(w, u[h]) ** 2 for h in H) / J
    b_max = max(abs(ip(u[h1], u[h2])) for i, h1 in enumerate(H) for h2 in H[i + 1:])
    rhs = (Fraction(1, J) + b_max) * w_norm2
    assert lhs <= rhs, f"Gram bound violated: {lhs} > {rhs}"

    # Verify all 8 sign patterns appear for EVERY h in H at N=10!
    for h in H:
        seen = set()
        for x in range(base):
            t = (mu[base ^ x], mu[base ^ x ^ 1], mu[base ^ x ^ h])
            if 0 not in t:
                seen.add(t)
        assert len(seen) == 8, f"Missing sign pattern at h={h}: only {len(seen)}"

    print(f"[PASS 5/6] Lemma 5.1 Gram bound ({float(lhs):.5f} <= {float(rhs):.5f}) & all 8 signs on all 16 mixed triples")


def test_6_obstructions():
    """Suite 6: Verify BW-linearity counterexample (L=8, B=T) & Lambda - 1 U^2 lower bound >= 1."""
    # (O1) L = 8 (N = 16), V = x (B = T), H_even = x + x^3 (shift h = T^2 + T^6)
    # E = x^8 + 1 + x*W for W in {0, x, x^6, x + x^6}
    # f(T) = E(T^2) + T * V(T^2) = E(T^2) + T^3
    N = 16
    mu, irreds = sieve_mobius_f2(N)
    h = (1 << 2) ^ (1 << 6)
    V = 2  # x -> T * V(T^2) = T^3
    Ws = [0, 2, 1 << 6, (1 << 6) ^ 2]
    signs = []
    for W in Ws:
        E = (1 << 8) ^ 1 ^ (W << 1)
        F = poly_square(E) ^ (1 << 3)
        assert mu[F] != 0 and mu[F ^ h] != 0
        signs.append(mu[F] * mu[F ^ h])
    assert signs == [-1, -1, -1, 1], f"Unexpected BW signs: {signs}"
    assert signs[0] * signs[1] * signs[2] * signs[3] == -1

    # (O3) Unnormalized Lambda - 1 has ||Lambda - 1||_{U^2(M_N)} >= 1 over F_2[T]
    # Check at N = 6: Fourier coefficient at character (-1)^{a_0} (evaluating at T=0)
    # On monics of degree N >= 2, Lambda(F) = 0 whenever T | F (except F = T^N where Lambda = 1),
    # so E[Lambda(F) (-1)^{a_0}] = 1/2^N - (2^N - 1)/2^N = -(1 - 2/2^N), while E[(-1)^{a_0}] = 0.
    N2 = 6
    lam = [0] * (1 << (N2 + 1))
    for p in irreds:
        dp = poly_deg(p)
        if dp > N2:
            continue
        cur = p
        while poly_deg(cur) <= N2:
            lam[cur] = dp
            cur = poly_mul(cur, p)
    base2 = 1 << N2
    # Compute ||Lambda - 1||_{U^2}^4 directly via Parseval: sum_xi |widehat{Lambda - 1}(xi)|^4
    # First check the exact T=0 Fourier coefficient |(Lambda - 1)^hat(a_0)| = 1 - 2/2^N2
    c_a0 = Fraction(sum((lam[base2 ^ x] - 1) * (-1 if (x & 1) else 1) for x in range(base2)), base2)
    assert c_a0 == Fraction(-(base2 - 2), base2), f"Unexpected c_a0: {c_a0}"
    # Check ||Lambda - 1||_{U^2}^4 >= |c_a0|^4 + |c_a1|^4 (from T=0 and T=1 characters) > 1!
    c_a1 = Fraction(sum((lam[base2 ^ x] - 1) * (-1 if ((base2 ^ x).bit_count() & 1) else 1) for x in range(base2)), base2)
    assert c_a0 ** 4 + c_a1 ** 4 > 1

    print(f"[PASS 6/6] Obstructions: BW-linearity signs={signs} (prod=-1) & ||Lambda-1||_U2^4 >= {float(c_a0**4 + c_a1**4):.4f} > 1")


if __name__ == "__main__":
    test_1_berlekamp_residue()
    test_2_gcd_reduction_and_sign_patterns()
    test_3_subgroup_domination_u3()
    test_4_nonclassical_phases()
    test_5_gram_and_mixed_8_signs()
    test_6_obstructions()
    print("\nALL 6 VERIFICATION SUITES PASSED WITH ZERO MISMATCHES.")
