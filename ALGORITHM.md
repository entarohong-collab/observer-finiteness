# Why the executable search terminates

Let X be a finite set of lattice points. A point p outside X is an observer precisely when adjoining it preserves lattice convexity. The specification uses the real convex hull. All computations on the search path use integers and finite collections.

## 1. Checking inequalities on all lattice points

The real variables in each system are eliminated by Fourier–Motzkin elimination. To remove one variable, keep constraints with coefficient zero and combine each lower bound with each upper bound by positive scaling. A combined constraint is strict if either input is strict. The interval argument in `sat_cut` covers coincident closed endpoints, open endpoints and missing bounds. After eliminating every real variable, a strict integral inequality A > 0 becomes A − 1 ≥ 0. This exact procedure is used for convex combinations, cones, and the grid test below.

For integral affine forms with coefficient matrix A and constants b, read signed binary digits z in {−1, 0, 1} in all coordinates at once. The carry vector c starts at b. Its update is

    c' = floor((c + Az) / 2).

For any integer continuation x the sign bits of c′ + Ax at zero threshold equal those of c + A(z + 2x). Each carry coordinate stays within the absolute value of its initial constant plus the sum of the absolute row coefficients. Reachability therefore stabilizes in a finite box. Each reached state comes from some digit word, and every integer vector admits such a word by repeated division towards zero. Evaluating the Boolean formula at zero continuation in all reached states is equivalent to checking it on every lattice point. This is proved by `Digits.stable`, `Digits.test_iff`, `eliminate_iff` and `judge_iff`.

## 2. The finite output

Compute the actual observers in the box [−n,n]^d. Test whether the input and the cones of these observers cover the lattice. The cone of q has apex q and generators q − x for x in X. An observer absent from the list lies outside the union, by `obs_outside_cones`. Coverage proves the equality of the output set with all observers. Conversely, if the observer set is finite, the geometric coverage theorem gives a finite covering family of observers. A sufficiently large box contains that family.

## 3. An executable test for the whole ray

For any lattice point z, consider all representations

    z = a p + Σ w_x x + t v,       a ≥ 0, w_x ≥ 0, a + Σ w_x = 1.

Here t is an unrestricted **real** variable. For a positive integer D, test whether every representation satisfies D a integral. Failure is equivalent to the existence of integral z and j with j < D a < j + 1. The previous decision procedure applies to this mixed system.

A positive certificate needs this grid condition and a second test at indices 0 through D − 1. At each index r, replace the apex by p + r v, set the displacement direction to zero, and use denominator 1. Thus every lattice representation in that convex hull uses apex weight 0 or 1. The condition also excludes an apex in X by the half-weight representation.

Write k = r + D q. For any lattice point represented in the hull at k, subtract the integral vector (D a) q v. This gives a lattice point represented at r with exactly the same apex weight. The second test forces that weight to be 0 or 1. Lattice convexity of X then proves observer membership for the entire ray.

Conversely, for a valid ray the geometric normalization and fixed-slope theorem force a unique rational apex weight on each of finitely many projected lattice fibers. The product of their denominators gives a valid D. The endpoint test follows from uniqueness, including when the lattice point already belongs to X. This argument is `ray_grid`, `ray_clean` and `ticket_exact`. No supporting matrix or common denominator is an extra input.

At stage k the procedure tests whether the point at index k fails to be an observer or a certificate with D = k succeeds. Neither test need succeed at a particular k. In particular, zero is never a valid denominator. An invalid ray eventually fails at some k. A valid ray eventually supplies a denominator. These exhaustive alternatives prove that this executable search terminates, without selecting geometric data by a noncomputable operation.

## 4. Uniform decision and example

At box radius n the main algorithm first tries coverage and otherwise tests all pairs (p,v) in the box with v nonzero. Every radius takes finite time. If there are infinitely many observers, Theorem 1.1 guarantees an arithmetic ray whose two vectors lie in some such box. Together with the finite case this proves termination. Lean's `Nat.find` performs search over decidable tests. The existence proofs supplying termination are erased during execution.

For the set of nonnegative integer four-vectors of coordinate sum at most two, every nonzero integral direction has a coordinate of absolute value at least one. The origin and twice the corresponding basis vector differ by at least two in projection, in the appropriate order. The first coordinate direction attains width two. The line of observers (k, 1, 1, 1) for all integers k proves infinitude. The conclusion about the algorithm on this example is a theorem, with no requirement to enumerate its search space.

The computation implements the stated decision problems using exact elimination, signed digits and a denominator search. It does not rely on running a separate rational LP or integer programming library.
