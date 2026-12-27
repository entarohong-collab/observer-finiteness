"""Independent finite controls for the rational examples in the paper.

Full-dimensional integer hulls here are intersected with their lattice boxes
using all supporting hyperplanes through d affinely independent input points.
No simplex code, floating-point LP, or Lean decision function is used for
these hull calculations. Samples of a positive ray are only finite controls.
"""
import json
import math
from itertools import combinations, product
from verify_ahs_q22_independent import cases, check_ray_in_obs_exact

def require(ok, reason):
    if not ok:
        raise AssertionError(reason)

def det(rows):
    """Fraction-free elimination, including exact-division checks."""
    a = [list(row) for row in rows]
    n = len(a)
    sign = scale = 1
    for k in range(n - 1):
        r = next((i for i in range(k, n) if a[i][k]), None)
        if r is None:
            return 0
        if r != k:
            a[k], a[r] = a[r], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                v = pivot * a[i][j] - a[i][k] * a[k][j]
                if v % scale:
                    raise ArithmeticError("nonintegral Bareiss quotient")
                a[i][j] = v // scale
        scale = pivot
    return sign * a[-1][-1]

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def hull(points):
    """Lattice points in a full-dimensional convex hull of input points."""
    X = sorted(set(points))
    d = len(X[0])
    facets = set()
    for B in combinations(X, d):
        m = [tuple(a-b for a, b in zip(v, B[0])) for v in B[1:]]
        normal = tuple((-1)**j * det([r[:j]+r[j+1:] for r in m]) for j in range(d))
        g = math.gcd(*normal)
        if not g:
            continue
        normal = tuple(t//g for t in normal)
        c = dot(normal, B[0])
        values = [dot(normal, v) - c for v in X]
        low, high = min(values), max(values)
        if low == high:
            raise ValueError("input has lower affine dimension")
        if low == 0:
            normal, c = tuple(-t for t in normal), -c
        elif high:
            continue
        facets.add((normal, c))
    require(len(facets) >= d + 1, "insufficient supporting planes")
    require(all(dot(a, x) <= c for a, c in facets for x in X), "wrong orientation")
    box = [range(min(coords), max(coords)+1) for coords in zip(*X)]
    return {x for x in product(*box) if all(dot(a, x) <= c for a, c in facets)}

def direct_tests():
    base, report = set(), []
    for name, X, p, v, expected in cases():
        key = frozenset(X)
        if key not in base:
            require(hull(X) == key, ("input is not lattice-convex", name))
            base.add(key)
        checks, fail = [], None
        for k in range(3 if expected else 12):
            y = tuple(t + k*u for t, u in zip(p, v))
            extra = sorted(hull(X+[y]) - key - {y})
            checks.append(k)
            if y in key or extra:
                fail = {"k":k,"apex":y,"in_X":y in key,"additional_point":extra[0] if extra else None}
                break
        require((fail is None) == expected, (name, fail))
        report.append(dict(case=name,indices=checks,first_failure=fail))
    require(len(base)==8 and len(report)==11, "input collection changed")
    return report

def boundary():
    checks = [
        ([], (0,), (-2,), True),
        ([(0,)], (1,), (1,), False),
        ([(0,)], (1,), (-1,), False),
        ([(0,0)], (0,1), (-2,0), True),
        ([(0,0)], (1,2), (1,0), False),
        ([(0,0),(1,0)], (0,1), (1,0), True),
        ([(0,0),(1,0)], (0,2), (1,0), False),
        ([(0,0,0,0)], (0,0,0,1), (1,-2,0,0), True),
    ]
    for X,p,v,e in checks:
        require(check_ray_in_obs_exact(X,p,v)[0] == e, (X,p,v))
    rejected = [([], (1,), (0,)), ([(1,1)], (1,), (2,)), ([], (1.5,), (1,)), ([], (), ())]
    for X,p,v in rejected:
        try:
            check_ray_in_obs_exact(X,p,v)
        except (ValueError, TypeError):
            continue
        raise AssertionError("malformed input accepted")
    return dict(valid=len(checks),invalid=len(rejected))

if __name__ == "__main__":
    print(json.dumps(dict(controls=boundary(),examples=direct_tests()),indent=2))
