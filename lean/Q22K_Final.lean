module

public import Q22F_Final
public import Q22K_Flat

@[expose] public section


/-!
# Theorem 1.1, (i) ⇒ (ii), with no hypotheses

Khinchin's flatness theorem (`khinchin_flatness`, module `Q22K_Flat`) discharges the single
hypothesis of `arith_line_of_flatness` (module `Q22F_Final`): every finite `X ⊆ ℤ^d` with
infinitely many observers has an arithmetic line of observers.
-/

namespace AHSQ22

theorem arith_line_of_infinite_obs {d : ℕ} (X : Finset (IntPt d))
    (hinf : (ObsSet X).Infinite) : HasArithLine (ObsSet X) :=
  arith_line_of_flatness khinchin_flatness X hinf

end AHSQ22
