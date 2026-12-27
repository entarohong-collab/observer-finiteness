module

public import AHS_Q22_Main

@[expose] public section


/-!
# Shared definitions for the full formalization of Theorem 1.1 (i) ⇒ (ii)

`Omega Y` is the set of observers of `Y ⊆ ℤ^(r+m)` lying in `ℤ^r × {0}`, written in the
first `r` coordinates.  `HMin Y` is the minimality property (1) of the paper, restricted to
the integral hyperplanes `{ȳ : ℓ·ȳ = c}` that the proof actually uses.
-/

namespace AHSQ22

open scoped BigOperators

/-- Observers of `Y` in `ℤ^r × {0}`, as points of `ℤ^r`. -/
def Omega {r m : ℕ} (Y : Finset (IntPt (r + m))) : Set (IntPt r) :=
  { yb | IsObserver Y (joinI yb 0) }

/-- Minimality: every integral hyperplane of `ℝ^r` contains only finitely many points of `Omega Y`. -/
def HMin {r m : ℕ} (Y : Finset (IntPt (r + m))) : Prop :=
  ∀ ℓ : IntPt r, ℓ ≠ 0 → ∀ c : ℤ, { yb | yb ∈ Omega Y ∧ dotI ℓ yb = c }.Finite

end AHSQ22
