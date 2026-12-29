module

public import AHS_Q22_Complete
meta import AHS_Q22_Complete

@[expose] public section


/-!
Small executions of the verified definitions. These are tests only.
The final theorem and its proofs do not depend on this file.
-/
namespace AHSQ22.Examples
open Effective

def pt (z : ℤ) : IntPt 1 := fun _ => z

def finiteOK : Bool :=
  match run ({pt 0} : Finset (IntPt 1)) with
  | some (.inl O) => decide (O = {pt (-1), pt 1})
  | _ => false

def infiniteOK : Bool :=
  match run (∅ : Finset (IntPt 1)) with
  | some (.inr (p,v)) => decide (v ≠ 0) && obsCheck ∅ p
  | _ => false

def invalidOK : Bool :=
  (run ({pt 0,pt 2} : Finset (IntPt 1))).isNone

def rayNo : Bool :=
  let X := ({pt 0} : Finset (IntPt 1))
  if hx : convexCheck X = true then
    !rayDecision X ((convexCheck_iff X).mp hx) (pt 1) (pt 1)
      (by intro h; have := congrFun h 0; simp [pt] at this)
  else false

def rayYes : Bool :=
  let X := (∅ : Finset (IntPt 1))
  if hx : convexCheck X = true then
    rayDecision X ((convexCheck_iff X).mp hx) (pt 0) (pt 2)
      (by intro h; have := congrFun h 0; simp [pt] at this)
  else false

#eval [finiteOK, infiniteOK, invalidOK, rayNo, rayYes]
end AHSQ22.Examples
