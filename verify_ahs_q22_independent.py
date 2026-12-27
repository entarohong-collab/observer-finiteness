#!/usr/bin/env python3
"""
Standalone Python standard-library exact rational verification script for:
  "Deciding Whether a Lattice-Convex Set Has Finitely Many Observers"
  (Averkov, Hojny, and Schymura, Mathematical Programming 197, Question 22)

Dependencies: Python 3 standard library (fractions, itertools, math).
Implements:
  1. Exact integer unimodular completion U in GL_d(Z) with U w = e_1.
  2. Exact rational two-phase simplex (Bland's rule over fractions.Fraction).
  3. Exact finite-time decision procedure for:
       forall k in Z_{>= 0},  p0 + k * v in Obs(X)
     in arbitrary dimension d >= 1.
  4. Example suite across dimensions d = 3, 4, 5, 6 (11 test cases).
"""
import itertools
import math
from fractions import Fraction


def gcd_list(vals):
    g = 0
    for x in vals:
        g = math.gcd(g, abs(int(x)))
    return g


def unimodular_matrix_for_primitive(w):
    """Return U in GL_d(Z) such that U @ w = e_1 = (1, 0, ..., 0)."""
    d = len(w)
    v = [int(x) for x in w]
    if gcd_list(v) != 1:
        raise ValueError(f"Vector {w} is not primitive")
    U = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    for i in range(1, d):
        while v[i] != 0:
            if abs(v[0]) < abs(v[i]):
                v[0], v[i] = v[i], v[0]
                U[0], U[i] = U[i], U[0]
            if v[i] == 0:
                break
            q = v[0] // v[i]
            v[0] -= q * v[i]
            for j in range(d):
                U[0][j] -= q * U[i][j]
    if v[0] < 0:
        v[0] = -v[0]
        for j in range(d):
            U[0][j] = -U[0][j]
    if v != [1] + [0] * (d - 1):
        raise ArithmeticError("unimodular reduction failed")
    return U


def mat_vec(U, x):
    return tuple(sum(U[i][j] * x[j] for j in range(len(x))) for i in range(len(U)))


def rref_equations(A_eq, b_eq):
    """Exact Gauss-Jordan row reduction over Q. Returns (A_red, b_red) or None if inconsistent."""
    m = len(b_eq)
    n = len(A_eq[0])
    M = [[Fraction(x) for x in row] + [Fraction(b_eq[i])] for i, row in enumerate(A_eq)]
    r_idx = 0
    for col in range(n):
        piv = None
        for r in range(r_idx, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[r_idx], M[piv] = M[piv], M[r_idx]
        pv = M[r_idx][col]
        M[r_idx] = [val / pv for val in M[r_idx]]
        for r in range(m):
            if r != r_idx and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[r_idx][c] for c in range(n + 1)]
        r_idx += 1
    for r in range(r_idx, m):
        if M[r][n] != 0:
            return None
    A_red = [[M[r][c] for c in range(n)] for r in range(r_idx)]
    b_red = [M[r][n] for r in range(r_idx)]
    return A_red, b_red


def simplex_phase_ii(T, basis, c_obj):
    """
    Exact rational simplex (Bland's anti-cycling rule) on tableau T of shape m x (n + 1)
    where columns in basis form the identity matrix and RHS >= 0.
    Minimizes c_obj^T x. Returns optimal value (Fraction).
    """
    m = len(T)
    n = len(T[0]) - 1
    while True:
        # Compute reduced costs: rc_j = c_j - sum_i c_{basis[i]} * T[i][j]
        entering = None
        for j in range(n):
            rc = c_obj[j] - sum(c_obj[basis[i]] * T[i][j] for i in range(m))
            if rc < 0:
                entering = j
                break
        if entering is None:
            return sum(c_obj[basis[i]] * T[i][n] for i in range(m))
        # Bland's ratio test
        leaving = None
        best_ratio = None
        for i in range(m):
            if T[i][entering] > 0:
                ratio = T[i][n] / T[i][entering]
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leaving]):
                    best_ratio = ratio
                    leaving = i
        if leaving is None:
            raise ArithmeticError("unbounded LP")
        # Pivot on (leaving, entering)
        pv = T[leaving][entering]
        T[leaving] = [val / pv for val in T[leaving]]
        for i in range(m):
            if i != leaving and T[i][entering] != 0:
                f = T[i][entering]
                T[i] = [T[i][j] - f * T[leaving][j] for j in range(n + 1)]
        basis[leaving] = entering


def exact_lp_min_max(A_eq, b_eq, c_obj):
    """
    Exact two-phase rational simplex over fractions.Fraction:
    min and max of c_obj^T w subject to A_eq w = b_eq, w >= 0.
    Returns (min_val, max_val) as Fractions, or None if infeasible.
    """
    red = rref_equations(A_eq, b_eq)
    if red is None:
        return None
    A_red, b_red = red
    m = len(b_red)
    n = len(c_obj)
    if m == 0:
        if any(c_obj):
            raise ArithmeticError("unbounded objective for a rank-zero system")
        return (Fraction(0), Fraction(0))

    # Flip rows with b_red[i] < 0 so RHS >= 0 for Phase I
    A1 = []
    b1 = []
    for i in range(m):
        if b_red[i] < 0:
            A1.append([-x for x in A_red[i]])
            b1.append(-b_red[i])
        else:
            A1.append(list(A_red[i]))
            b1.append(b_red[i])

    # Phase I: add m artificial variables (columns n .. n + m - 1)
    T = []
    for i in range(m):
        row = A1[i] + [Fraction(1 if i == j else 0) for j in range(m)] + [b1[i]]
        T.append(row)
    basis = [n + i for i in range(m)]
    c_phase1 = [Fraction(0)] * n + [Fraction(1)] * m
    p1_opt = simplex_phase_ii(T, basis, c_phase1)
    if p1_opt > 0:
        return None

    # Drive any degenerate artificial variables out of basis
    for i in range(m):
        if basis[i] >= n:
            piv_col = None
            for j in range(n):
                if T[i][j] != 0:
                    piv_col = j
                    break
            if piv_col is None:
                raise ArithmeticError("redundant row after row reduction")
            pv = T[i][piv_col]
            T[i] = [val / pv for val in T[i]]
            for r in range(m):
                if r != i and T[r][piv_col] != 0:
                    f = T[r][piv_col]
                    T[r] = [T[r][c] - f * T[i][c] for c in range(n + m + 1)]
            basis[i] = piv_col

    # Strip artificial columns to get clean Phase II tableau
    T2_min = [row[:n] + [row[n + m]] for row in T]
    b_min = list(basis)
    c_frac = [Fraction(x) for x in c_obj]
    v_min = simplex_phase_ii(T2_min, b_min, c_frac)

    T2_max = [list(row) for row in T2_min]
    b_max = list(b_min)
    v_max = -simplex_phase_ii(T2_max, b_max, [-x for x in c_frac])
    return v_min, v_max


def check_ray_in_obs_exact(X, p0, v):
    """
    Exact finite-time decision procedure for:
      forall k in Z_{>= 0},  p0 + k * v in Obs(X).
    Uses pure standard-library exact rational arithmetic.
    """
    d = len(p0)
    X, p0, v = [tuple(x) for x in X], tuple(p0), tuple(v)
    if d == 0 or any(len(x) != d for x in X + [v]):
        raise ValueError("all points and the direction must have the same positive dimension")
    if not all(type(c) is int for x in X + [p0, v] for c in x):
        raise TypeError("integer coordinates required")
    M = gcd_list(v)
    if M == 0:
        raise ValueError("the ray direction must be nonzero")
    w = tuple(c // M for c in v)
    U = unimodular_matrix_for_primitive(w)

    X_t = [mat_vec(U, x) for x in X]
    p0_t = mat_vec(U, p0)
    X_t_set = set(X_t)
    c_bar = p0_t[1:]
    a0 = p0_t[0]

    # Check p0 + k*v not in X for all k >= 0
    for x in X_t:
        if x[1:] == c_bar and x[0] >= a0 and (x[0] - a0) % M == 0:
            k_hit = (x[0] - a0) // M
            return False, f"ray hits X at k={k_hit}"

    proj_pts = [x[1:] for x in X_t] + [c_bar]
    mins = [min(p[j] for p in proj_pts) for j in range(d - 1)]
    maxs = [max(p[j] for p in proj_pts) for j in range(d - 1)]

    n = len(X_t)
    A_base = [[1] * (n + 1)]
    for j in range(d - 1):
        A_base.append([c_bar[j]] + [X_t[i][j + 1] for i in range(n)])
    c_lam = [1] + [0] * n
    c_x1 = [0] + [X_t[i][0] for i in range(n)]

    zbars_checked = 0
    for zbar in itertools.product(*[range(mins[j], maxs[j] + 1) for j in range(d - 1)]):
        b_eq = [1] + list(zbar)
        lam_mm = exact_lp_min_max(A_base, b_eq, c_lam)
        if lam_mm is None:
            continue
        zbars_checked += 1
        lmin, lmax = lam_mm
        if lmax > lmin:
            return False, f"growing fiber over zbar={zbar}: lmin={lmin}, lmax={lmax}"
        lam0 = lmin
        L_val, U_val = exact_lp_min_max(A_base, b_eq, c_x1)
        if lam0 == 0:
            for x1 in range(math.ceil(L_val), math.floor(U_val) + 1):
                if (x1,) + zbar not in X_t_set:
                    return False, f"fixed fiber over zbar={zbar} hits forbidden {(x1,) + zbar}"
        else:
            if zbar == c_bar:
                if (lam0, L_val, U_val) != (1, 0, 0):
                    raise ArithmeticError("inconsistent apex fiber")
                continue
            step = lam0 * M
            q = step.denominator
            for k in range(q):
                lo = lam0 * (a0 + k * M) + L_val
                hi = lam0 * (a0 + k * M) + U_val
                if math.ceil(lo) <= math.floor(hi):
                    return False, f"moving fiber over zbar={zbar} (lam0={lam0}) hits at k={k}"
    return True, f"Ray test passed on all {zbars_checked} exact rational fibers (all k >= 0)"


def cases():
    tests = []

    X_D3 = [(0, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1)]
    tests.append(("d=3 Delta_3 stride-2 (1+2k,-2,2)", X_D3, (1, -2, 2), (2, 0, 0), True))
    tests.append(("d=3 Delta_3 stride-1 (k,-2,2)", X_D3, (0, -2, 2), (1, 0, 0), False))

    X_C3 = list(itertools.product(range(2), repeat=3))
    tests.append(("d=3 Cube3 (2+k,0,0)", X_C3, (2, 0, 0), (1, 0, 0), False))

    X_2D4 = [p for p in itertools.product(range(3), repeat=4) if sum(p) <= 2]
    tests.append(("d=4 Width-2 2*Delta_4 (k,1,1,1)", X_2D4, (0, 1, 1, 1), (1, 0, 0, 0), True))

    X_C4 = list(itertools.product(range(2), repeat=4))
    tests.append(("d=4 Cube4 (2+k,0,0,0)", X_C4, (2, 0, 0, 0), (1, 0, 0, 0), False))

    S5 = [(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (2, 3, 4, 5)]
    tests.append(("d=4 Empty 4-simplex S5", S5, (1, 0, 1, 0), (1, -1, 0, 0), True))

    X_KW5 = [(0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (1, 0, 1, 1, 0), (0, 1, 1, 0, 1)]
    tests.append(("d=5 Kaibel-Weltge 5-simplex", X_KW5, (1, 1, 0, 0, 0), (0, 0, 0, 0, 1), True))

    X_5D_2D2 = [
        (0, 0, 0, 2, 0), (0, 0, 0, 1, 0), (0, 1, 0, 1, 0), (0, 0, 1, 1, 0),
        (0, 0, 0, 0, 2), (0, 0, 0, 0, 1), (1, 0, 0, 0, 1), (0, 0, 1, 0, 1), (0, 0, 0, 1, 1),
    ]
    tests.append(("d=5 Coupled 2*Delta_2 (1,1,k,0,0)", X_5D_2D2, (1, 1, 0, 0, 0), (0, 0, 1, 0, 0), True))
    tests.append(("d=5 Coupled 2*Delta_2 bad (2,2,k,0,0)", X_5D_2D2, (2, 2, 0, 0, 0), (0, 0, 1, 0, 0), False))

    X_6D_3T = [
        (0, 0, 0, 2, 0, 0), (0, 0, 0, 1, 0, 0), (0, 0, 1, 1, 0, 0),
        (0, 0, 0, 0, 2, 0), (0, 0, 0, 0, 1, 0), (1, 0, 0, 0, 1, 0),
        (0, 0, 0, 0, 0, 2), (0, 0, 0, 0, 0, 1), (0, 1, 0, 0, 0, 1),
        (0, 0, 0, 1, 1, 0), (0, 0, 0, 1, 0, 1), (0, 0, 0, 0, 1, 1),
    ]
    tests.append(("d=6 3-Triangle stride-1 (2,4,3+k)", X_6D_3T, (2, 4, 3, 0, 0, 0), (0, 0, 1, 0, 0, 0), False))
    tests.append(("d=6 3-Triangle stride-2 (2,4,3+2k)", X_6D_3T, (2, 4, 3, 0, 0, 0), (0, 0, 2, 0, 0, 0), True))

    return tests


def main():
    print("Exact rational ray tests for Question 22\n")
    tests = cases()
    for name, X, p0, v, expected in tests:
        ok, msg = check_ray_in_obs_exact(X, p0, v)
        print(f"  [{name:38s}] {str(ok):5s} | {msg}")
        if ok is not expected:
            raise AssertionError(f"Mismatch on {name}: got {ok}, expected {expected}")

    print(f"\nAll {len(tests)} exact rational tests passed.")


if __name__ == "__main__":
    main()
