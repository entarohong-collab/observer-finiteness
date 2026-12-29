module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Statement surface: finitely many observers is decidable (AHS Question 22)

This file contains only definitions and statements; every advertised theorem is
closed by `sorry`. The proofs are in `PaperStatements.lean` (the Solution), and
`lake comparator` checks that each Solution declaration has exactly the type
stated here and that every definition below is reproduced verbatim.

**Setting.** A finite set `X ⊆ ℤ^d` is *lattice-convex* if
`conv(X) ∩ ℤ^d = X`, where `conv` is the real convex hull. A lattice point
`y ∉ X` is an *observer* of `X` if `X ∪ {y}` is again lattice-convex.
Averkov, Hojny and Schymura (Math. Program. 197 (2023), Question 22) asked
whether finiteness of the observer set is decidable.

**The statements, in `namespace PaperCheck`.**

* `PaperCheck.observers X` is the observer set, written with Mathlib's
  `convexHull ℝ`; `PaperCheck.LC X` is lattice convexity in the same language.
  `PaperCheck.lc_iff` identifies `LC` with the finite-weight formulation
  `AHSQ22.IsLatticeConvex` used by the algorithm.
* `paper11` (Theorem 1.1): the observer set is infinite iff it contains a
  two-sided arithmetic line `p + ℤ v` (`v ≠ 0`), iff it contains a one-sided
  arithmetic ray `p + ℕ v`. No dimension or full-dimensionality hypothesis.
* `paper12` (Theorem 1.2): for a lattice-convex `X` and `v ≠ 0`, the Boolean
  `rayDecision` returns `true` exactly when every point `p + k v`, `k : ℕ`,
  is an observer.
* `paper13` (Theorem 1.3): for a lattice-convex `X`, the total function `run`
  returns `some (inl O)` with `O` exactly the observer set when that set is
  finite, and `some (inr (p, v))` with an infinite observer ray otherwise.
* `question22`: the Boolean wrapper `answer` is `none` exactly on inputs that
  are not lattice-convex, `some true` exactly on lattice-convex inputs with
  finitely many observers, and `some false` exactly on lattice-convex inputs
  with infinitely many observers.
* `paper51` (Proposition 5.1): the 15-point set `2Δ₄ ⊆ ℤ⁴` is lattice-convex,
  has lattice width 2, and every point `(k,1,1,1)`, `k ∈ ℤ`, is an observer.

**The algorithm.** `run`, `rayDecision` and everything they call are ordinary
computable Lean definitions (no `noncomputable`, no `partial`, no
`implemented_by`); they are copied here verbatim because the statements are
about these exact programs. The searches use `Nat.find`, whose termination
proofs are the three theorems `Digits.stable`, `rayStops` and `stage_stops`;
`convexCheck_iff` justifies the proof argument passed from `run` to `solve`.
These four theorems are also compared by Comparator. All integer arithmetic is
exact; real-valued feasibility is decided by Fourier–Motzkin elimination
(`eliminate`) followed by an exact integer-point test (`Digits.test`).

**What is not stated.** No running-time bound is claimed, and computability is
expressed by these explicit definitions rather than by Mathlib's `Computable`
predicate.
-/

namespace AHSQ22

open scoped BigOperators

/-- Integer lattice points in `ℤ^d`, as functions `Fin d → ℤ`. -/
abbrev IntPt (d : ℕ) := Fin d → ℤ

/-- Real points in `ℝ^d`, as functions `Fin d → ℝ`. -/
abbrev RealPt (d : ℕ) := Fin d → ℝ

/-- The coordinatewise embedding `ℤ^d → ℝ^d`. -/
def coePt {d : ℕ} (x : IntPt d) : RealPt d := fun i => (x i : ℝ)

/-- The lattice point `p0 + k • v` of the arithmetic line through `p0` with direction `v`. -/
def linePt {d : ℕ} (p0 v : IntPt d) (k : ℤ) : IntPt d := fun i => p0 i + k * v i

/-- `z` is a convex combination of the finitely many points of `S ⊆ ℝ^d`:
there are nonnegative weights on `S` summing to `1` whose weighted sum is `z`. -/
def InConvHull {d : ℕ} (S : Finset (RealPt d)) (z : RealPt d) : Prop :=
  ∃ w : RealPt d → ℝ,
    (∀ x ∈ S, 0 ≤ w x) ∧
    (∑ x ∈ S, w x = 1) ∧
    (∀ i : Fin d, ∑ x ∈ S, w x * x i = z i)

/-- A finite set `X ⊆ ℤ^d` is lattice-convex if every lattice point of its real
convex hull already lies in `X`, i.e. `conv(X) ∩ ℤ^d = X`. -/
def IsLatticeConvex {d : ℕ} (X : Finset (IntPt d)) : Prop :=
  ∀ z : IntPt d, InConvHull (X.image coePt) (coePt z) → z ∈ X

end AHSQ22

namespace AHSQ22

open scoped BigOperators

/-- Boolean membership test for `2Δ₄ = {x ∈ ℤ⁴ : x ≥ 0, x₀ + x₁ + x₂ + x₃ ≤ 2}`. -/
def isTwoDelta4 (x : IntPt 4) : Bool :=
  (0 ≤ x 0) && (0 ≤ x 1) && (0 ≤ x 2) && (0 ≤ x 3) && (x 0 + x 1 + x 2 + x 3 ≤ 2)

/-- The box `{0,1,2}⁴`, which contains `2Δ₄`. -/
def twoDelta4Box : Finset (IntPt 4) :=
  (Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2).image
    (fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2])

/-- The 15-point set `2Δ₄ ⊆ ℤ⁴` of Proposition 5.1. -/
def twoDelta4 : Finset (IntPt 4) :=
  twoDelta4Box.filter (fun x => isTwoDelta4 x)

end AHSQ22

namespace AHSQ22.Effective

namespace Digits

variable {ι α : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The digit vectors `{-1,0,1}^α`. -/
def digits (α : Type) [Fintype α] [DecidableEq α] : Finset (α → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-1) 1

/-- One halving step on the right-hand side `b` of the integer system `A x + b ≥ 0`
after the substitution `x = z + 2 x'` with digit vector `z` (integer floor division). -/
def step (A : ι → α → ℤ) (b : ι → ℤ) (z : α → ℤ) : ι → ℤ :=
  fun i => (b i + ∑ j, A i j * z j) / 2

/-- The sign pattern of `A x + b` at the integer point `x`: row `i` is marked when
`0 ≤ b i + ∑ j, A i j * x j`. -/
def marks (A : ι → α → ℤ) (b : ι → ℤ) (x : α → ℤ) : ι → Bool :=
  fun i => decide (0 ≤ b i + ∑ j, A i j * x j)

variable (A : ι → α → ℤ)

/-- Add to `S` every right-hand side reachable from it by one halving step. -/
def grow (S : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  S ∪ S.biUnion fun c => (digits α).image (step A c)

/-- The right-hand sides reachable from `b` in at most `n` halving steps. -/
def layers (b : ι → ℤ) : ℕ → Finset (ι → ℤ)
  | 0 => {b}
  | n + 1 => grow A (layers b n)

/-- The layers stabilise: the reachable right-hand sides form a finite set. -/
theorem stable (b : ι → ℤ) : ∃ n, layers A b (n+1) = layers A b n := by
  sorry

/-- The finite closure of `b` under halving steps (the first stable layer). -/
def closure (b : ι → ℤ) := layers A b (Nat.find (stable A b))

/-- Exact test whether a Boolean condition `f` holds for the sign pattern of
`A x + b` at every integer point `x`, by checking it at `x = 0` for every
right-hand side in the finite closure of `b`. -/
def test (b : ι → ℤ) (f : (ι → Bool) → Bool) : Bool :=
  decide (∀ c ∈ closure A b, f (marks A c 0) = true)

end Digits

end AHSQ22.Effective

namespace AHSQ22.Effective

open Finset

/-- An integer affine form `x ↦ c + ∑ j, a j * x j`, stored as `(a, c)`. -/
abbrev Form (α : Type) := (α → ℤ) × ℤ

/-- A linear constraint in integer variables `α` and real variables `β`:
`(strict, a, form)` stands for `∑ a j * w j + form(y) ≥ 0`, strict when `strict`. -/
abbrev Row (α β : Type) := Bool × (β → ℤ) × Form α

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

/-- The Fourier–Motzkin combination of a lower row `l` and an upper row `u`
that eliminates the real variable `i`. -/
def mix (i : β) (l u : Row α β) : Row α β :=
  let a := l.2.1 i
  let b := -u.2.1 i
  (l.1 || u.1, fun j => a * u.2.1 j + b * l.2.1 j,
    fun j => a * u.2.2.1 j + b * l.2.2.1 j, a * u.2.2.2 + b * l.2.2.2)

/-- Rows with a positive coefficient on the real variable `i`. -/
def lower (S : Finset (Row α β)) (i : β) := S.filter (fun r => 0 < r.2.1 i)

/-- Rows with a negative coefficient on the real variable `i`. -/
def upper (S : Finset (Row α β)) (i : β) := S.filter (fun r => r.2.1 i < 0)

/-- One Fourier–Motzkin elimination step for the real variable `i`. -/
def cut (S : Finset (Row α β)) (i : β) : Finset (Row α β) :=
  S.filter (fun r => r.2.1 i = 0) ∪
    (lower S i).biUnion (fun l => (upper S i).image (mix i l))

/-- Eliminate the listed real variables one after another. -/
def proj (S : Finset (Row α β)) : List β → Finset (Row α β)
  | [] => S
  | i :: is => proj (cut S i) is

/-- Turn a row with no real variables into an integer form; a strict row
`form > 0` becomes `form - 1 ≥ 0`. -/
def finish (r : Row α β) : Form α :=
  (r.2.2.1, r.2.2.2 - if r.1 then 1 else 0)

/-- A fixed enumeration of a finite encodable type (sorted by its encoding). -/
def order (γ : Type) [Fintype γ] [Encodable γ] : List γ := by
  letI : LinearOrder γ := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (univ : Finset γ).sort (· ≤ ·)

variable [Encodable β]

/-- Fourier–Motzkin elimination of all real variables: integer forms whose
simultaneous nonnegativity at `y` is equivalent to real feasibility of `S` at `y`. -/
def eliminate (S : Finset (Row α β)) : Finset (Form α) :=
  (proj S (order β)).image finish

end AHSQ22.Effective

namespace AHSQ22.Effective

open Finset

variable {α ι β : Type} [Fintype α] [Fintype ι] [DecidableEq α]

/-- All integer forms occurring in the family `S`. -/
def support (S : ι → Finset (Form α)) : Finset (Form α) := univ.biUnion S

/-- From the signs `b` of all forms, read off whether every form of `S i` is nonnegative. -/
def read (S : ι → Finset (Form α)) (b : ↥(support S) → Bool) (i : ι) : Bool :=
  decide (∀ r ∈ S i, (if h : r ∈ support S then b ⟨r,h⟩ else false) = true)

/-- Exact test that the Boolean combination `f` of the systems `S i` holds at
every integer point `y`. -/
def judge (S : ι → Finset (Form α)) (f : (ι → Bool) → Bool) : Bool :=
  Digits.test (ι:=↥(support S)) (fun r => r.1.1) (fun r => r.1.2) (fun b => f (read S b))

variable [Fintype β] [DecidableEq β] [Encodable β]

/-- Exact test that the mixed system `S` has no solution at any integer point. -/
def empty (S : Finset (Row α β)) : Bool :=
  judge (fun _ : Unit => eliminate S) (fun b => !b ())

end AHSQ22.Effective

namespace AHSQ22.Effective

open Finset

variable {α β : Type} [Fintype α] [Fintype β]

/-- The `i`-th unit vector. -/
def coord [DecidableEq α] (i : α) : α → ℤ := fun j => if i = j then 1 else 0

/-- The equation `∑ a j * w j + ∑ b j * y j + c = 0`, as two non-strict rows. -/
def eqn (a : β → ℤ) (b : α → ℤ) (c : ℤ) : Finset (Row α β) :=
  {(false, a, b, c), (false, -a, -b, -c)}

variable [DecidableEq α] [DecidableEq β]

/-- The constraint `w j ≥ 0` on the real variable `j`. -/
def positive (α : Type) (j : β) : Finset (Row α β) := {(false,coord j,0,0)}

/-- Integer forms that are all nonnegative at `y` exactly when `y = x`. -/
def point (x : α → ℤ) : Finset (Form α) :=
  eliminate (univ.biUnion fun i => eqn (0 : Empty → ℤ) (coord i) (-x i))

variable {d : ℕ}

/-- A single common affine system for convex hulls and observer cones:
nonnegative real weights `w` on the generators `G` with `y = p + ∑ w x • G x`
in integer variables `y`, and `∑ w x = 1` when `unitMass`. -/
def combo {γ : Type} [Fintype γ] [DecidableEq γ]
    (G : γ → IntPt d) (p : IntPt d) (unitMass : Bool) : Finset (Row (Fin d) γ) :=
  (univ.biUnion (positive (Fin d))) ∪
  (univ.biUnion fun i => eqn (fun x => -G x i) (coord i) (-p i)) ∪
  (if unitMass then eqn 1 0 (-1) else ∅)

end AHSQ22.Effective

namespace AHSQ22.Effective

open Finset

variable {d : ℕ}

/-- Integer forms describing the integer points of the cone `q + cone(q - X)`. -/
def cone (X : Finset (IntPt d)) (q : IntPt d) :=
  eliminate (combo (fun x : ↥X => q - x.val) q false)

/-- Integer forms describing the integer points of the real convex hull of `X`. -/
def hull (X : Finset (IntPt d)) :=
  eliminate (combo (fun x : ↥X => x.val) 0 true)

/-- Exact Boolean test of lattice convexity: every integer point of `conv(X)`
is one of the points of `X`. -/
def convexCheck (X : Finset (IntPt d)) : Bool :=
  judge (fun i : Option ↥X => i.elim (hull X) (fun x => point x.val))
    (fun b => !b none || decide (∃ x : ↥X, b (some x) = true))

/-- `convexCheck` decides lattice convexity. -/
theorem convexCheck_iff (X : Finset (IntPt d)) :
    convexCheck X = true ↔ IsLatticeConvex X := by
  sorry

/-- Exact Boolean test that `p` is an observer of `X`. -/
def obsCheck (X : Finset (IntPt d)) (p : IntPt d) : Bool :=
  decide (p ∉ X) && convexCheck (insert p X)

/-- Exact test that every integer point lies in `X` or in one of the cones
`q + cone(q - X)`, `q ∈ O` (the finite covering certificate). -/
def covers (X O : Finset (IntPt d)) : Bool :=
  judge (Sum.elim (fun x : ↥X => point x.val) (fun q : ↥O => cone X q.val))
    (fun b => decide (∃ i, b i = true))

end AHSQ22.Effective

namespace AHSQ22.Effective

open Finset

variable {d : ℕ}

/-- Real variables of the grid system: displacement, apex weight and weights on `X`. -/
abbrev Vars (X : Finset (IntPt d)) := Option (Option ↥X)

/-- Integer variables of the grid system: one extra coordinate and `d` coordinates. -/
abbrev Ix (d : ℕ) := Option (Fin d)

/-- A violation of the grid has an extra integer coordinate j, with
j < D a < j+1. Real variables are the displacement, apex weight, and X weights. -/
def violations (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) :
    Finset (Row (Ix d) (Vars X)) :=
  (univ.biUnion fun j : Option ↥X => positive (Ix d) (some j)) ∪
  eqn (fun i => i.elim 0 (fun _ => 1)) 0 (-1) ∪
  (univ.biUnion fun i => eqn (fun b => b.elim (v i)
    (fun j => j.elim (p i) (fun x => x.val i))) (-coord (some i)) 0) ∪
  {(true, fun b => b.elim 0 (fun j => j.elim D (fun _ => 0)), -coord none, 0)} ∪
  {(true, fun b => b.elim 0 (fun j => j.elim (-(D:ℤ)) (fun _ => 0)), coord none, 1)}

/-- Exact test that the grid system for denominator `D` has no violation. -/
def gridCheck (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) : Bool :=
  empty (violations X p v D)

end AHSQ22.Effective

namespace AHSQ22.Effective

open Finset

variable {d : ℕ} {X : Finset (IntPt d)} {p v z : IntPt d}

/-- A positive denominator `D` certifying the whole ray `p + ℕ v`: the grid test
for `D` and the grid tests at the first `D` points of the ray all pass. -/
def ticket (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) : Bool :=
  decide (0 < D) && gridCheck X p v D &&
    decide (∀ k ∈ range D, gridCheck X (linePt p v k) 0 1 = true)

/-- Test whether k gives a counterexample or certifies a valid denominator. Both tests can fail at k. -/
def rayStop (X : Finset (IntPt d)) (p v : IntPt d) (k : ℕ) : Bool :=
  !obsCheck X (linePt p v k) || ticket X p v k

/-- For lattice-convex `X` and `v ≠ 0`, the ray search stops. -/
theorem rayStops (hX : IsLatticeConvex X) (p : IntPt d) (hv : v ≠ 0) :
    ∃ k, rayStop X p v k = true := by
  sorry

/-- The ray decision of Theorem 1.2: search the first stopping index `k` and
return whether it is a valid denominator. -/
def rayDecision (X : Finset (IntPt d)) (hX : IsLatticeConvex X)
    (p v : IntPt d) (hv : v ≠ 0) : Bool :=
  ticket X p v (Nat.find (rayStops hX p hv))

end AHSQ22.Effective

namespace AHSQ22.Effective

open Finset

variable {d : ℕ}

/-- An answer: either a finite set of points or a ray given by a base point and a direction. -/
abbrev Answer (d : ℕ) := Finset (IntPt d) ⊕ (IntPt d × IntPt d)

/-- The box `[-n, n]^d ∩ ℤ^d`. -/
def box (d n : ℕ) : Finset (IntPt d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n:ℤ)) (n:ℤ)

/-- The observers of `X` in the box `[-n, n]^d`. -/
def inside (X : Finset (IntPt d)) (n : ℕ) : Finset (IntPt d) :=
  (box d n).filter (fun p => obsCheck X p = true)

/-- All pairs of points of the box `[-n, n]^d`, in a fixed order. -/
def pairs (d n : ℕ) : List (IntPt d × IntPt d) :=
  (order ↥(box d n ×ˢ box d n)).map Subtype.val

/-- `r = (p, v)` is accepted when `v ≠ 0` and the ray decision accepts `p + ℕ v`. -/
def goodDir (X : Finset (IntPt d)) (hX : IsLatticeConvex X) (r : IntPt d × IntPt d) : Bool :=
  if hv : r.2 ≠ 0 then rayDecision X hX r.1 r.2 hv else false

/-- Stage `n` of the dovetailed search: a covering certificate by the observers in
`[-n, n]^d`, or else an accepted ray with base point and direction in `[-n, n]^d`. -/
def stage (X : Finset (IntPt d)) (hX : IsLatticeConvex X) (n : ℕ) : Option (Answer d) :=
  if covers X (inside X n) then some (.inl (inside X n))
  else ((pairs d n).find? (goodDir X hX)).map Sum.inr

/-- For lattice-convex `X`, some stage of the search answers. -/
theorem stage_stops (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    ∃ n, (stage X hX n).isSome = true := by
  sorry

/-- Total witness-producing algorithm. The proofs used by Nat.find and
Option.get are erased. The search predicates are executable Booleans. -/
def solve (X : Finset (IntPt d)) (hX : IsLatticeConvex X) : Answer d :=
  (stage X hX (Nat.find (stage_stops X hX))).get (Nat.find_spec (stage_stops X hX))

/-- No promise or proof argument at the public input boundary: `none` when `X` is
not lattice-convex, otherwise the answer of `solve`. -/
def run (X : Finset (IntPt d)) : Option (Answer d) :=
  if h : convexCheck X = true then some (solve X ((convexCheck_iff X).mp h)) else none

end AHSQ22.Effective

namespace AHSQ22.Effective

open Finset

variable {d : ℕ}

/-- The integer dot product. -/
def dotI (u x : IntPt d) : ℤ := ∑ i, u i * x i

/-- `X` has lattice width exactly `w`: every nonzero integer direction `u` has
`max_X ⟨u,·⟩ - min_X ⟨u,·⟩ ≥ w`, and some nonzero `u` attains `≤ w`.
(Linear extrema over `conv(X)` occur on `X`.) -/
def HasLatticeWidth (X : Finset (IntPt d)) (w : ℤ) : Prop :=
  (∀ u : IntPt d, u ≠ 0 → ∃ x ∈ X, ∃ y ∈ X, w ≤ dotI u x - dotI u y) ∧
    ∃ u : IntPt d, u ≠ 0 ∧ ∀ x ∈ X, ∀ y ∈ X, dotI u x - dotI u y ≤ w

end AHSQ22.Effective

namespace PaperCheck

open AHSQ22 AHSQ22.Effective

open scoped BigOperators

variable {d : ℕ}

/-- The coordinatewise embedding `ℤ^d → ℝ^d`. -/
def embed (x : Fin d → ℤ) : Fin d → ℝ := fun i => (x i : ℝ)

/-- Lattice convexity in Mathlib's language: the lattice points whose image lies in
the real convex hull `convexHull ℝ` of `X` are exactly the points of `X`. -/
def LC (X : Finset (Fin d → ℤ)) : Prop :=
  {z | embed z ∈ convexHull ℝ (embed '' (↑X : Set (Fin d → ℤ)))} = ↑X

/-- The observer set: lattice points `y ∉ X` such that `X ∪ {y}` is lattice-convex. -/
def observers (X : Finset (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {y | y ∉ X ∧ LC (insert y X)}

/-- `LC` agrees with the finite-weight definition `AHSQ22.IsLatticeConvex`. -/
theorem lc_iff (X : Finset (Fin d → ℤ)) : LC X ↔ IsLatticeConvex X := by
  sorry

/-- Theorem 1.1. Lines use all integer indices and rays use natural indices. -/
theorem paper11 (X : Finset (Fin d → ℤ)) :
    ((observers X).Infinite ↔
      ∃ p v : Fin d → ℤ, v ≠ 0 ∧ ∀ k : ℤ, (fun i => p i + k * v i) ∈ observers X) ∧
    ((observers X).Infinite ↔
      ∃ p v : Fin d → ℤ, v ≠ 0 ∧ ∀ k : ℕ, (fun i => p i + (k : ℤ) * v i) ∈ observers X) := by
  sorry

/-- Theorem 1.2. This is the actual Boolean returned for a proposed ray. -/
theorem paper12 (X : Finset (Fin d → ℤ)) (h : LC X) (p v : Fin d → ℤ) (hv : v ≠ 0) :
    rayDecision X ((lc_iff X).mp h) p v hv = true ↔
      ∀ k : ℕ, (fun i => p i + (k : ℤ) * v i) ∈ observers X := by
  sorry

/-- Theorem 1.3. The exact set and the full infinite ray are output witnesses. -/
theorem paper13 (X : Finset (Fin d → ℤ)) (h : LC X) :
    ((observers X).Finite ↔ ∃ O, run X = some (.inl O) ∧ observers X = ↑O) ∧
    ((observers X).Infinite ↔ ∃ p v, run X = some (.inr (p,v)) ∧
      p ∉ X ∧ v ≠ 0 ∧ ∀ k : ℕ, (fun i => p i + (k : ℤ) * v i) ∈ observers X) := by
  sorry

/-- The Boolean answer with no proof argument supplied by a caller. -/
def answer (X : Finset (Fin d → ℤ)) : Option Bool := (run X).map Sum.isLeft

/-- Question 22 (decision wrapper): `answer` separates invalid inputs, lattice-convex
inputs with finitely many observers, and those with infinitely many. -/
theorem question22 (X : Finset (Fin d → ℤ)) :
    (answer X = none ↔ ¬LC X) ∧
    (answer X = some true ↔ LC X ∧ (observers X).Finite) ∧
    (answer X = some false ↔ LC X ∧ (observers X).Infinite) := by
  sorry

/-- Proposition 5.1: the 15-point set `2Δ₄` is lattice-convex, has lattice width 2,
and has the infinite observer line `(k, 1, 1, 1)`, `k ∈ ℤ`. -/
theorem paper51 :
    (∀ x : Fin 4 → ℤ, x ∈ twoDelta4 ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ x 0 + x 1 + x 2 + x 3 ≤ 2) ∧
    twoDelta4.card = 15 ∧ LC twoDelta4 ∧ HasLatticeWidth twoDelta4 2 ∧
    (∀ k : ℤ, ![k, 1, 1, 1] ∈ observers twoDelta4) ∧ (observers twoDelta4).Infinite := by
  sorry

end PaperCheck
