module

public import PaperStatements

@[expose] public section


/-!
# The published observer question in ordinary set notation
The dimension is fixed before the finite input is given. The domain
includes full-dimensional inputs without requiring a proof of their rank.
-/
namespace PublishedScope

variable {d : ℕ}

def latticePoints (A : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {z | (fun i => (z i : ℝ)) ∈
    convexHull ℝ ((fun x : Fin d → ℤ => fun i => (x i : ℝ)) '' A)}

def obs (A : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {z | z ∉ A ∧ latticePoints (A ∪ {z}) = A ∪ {z}}

theorem same_set (X : Finset (Fin d → ℤ)) :
    obs (↑X : Set (Fin d → ℤ)) = PaperCheck.observers X := by
  classical
  ext z
  change (z ∉ (↑X : Set (Fin d → ℤ)) ∧
    latticePoints (↑X ∪ {z}) = ↑X ∪ {z}) ↔
      z ∉ X ∧ latticePoints (↑(insert z X) : Set (Fin d → ℤ)) = ↑(insert z X)
  rw [Finset.coe_insert, Set.union_comm, Set.singleton_union]
  rfl

/-- A fixed-dimensional decision procedure. The invalid-input branch cannot
occur on an input meeting the published lattice-convexity condition. -/
theorem question22 (d : ℕ) (_hd : 4 ≤ d) (X : Finset (Fin d → ℤ))
    (hx : latticePoints (↑X : Set (Fin d → ℤ)) = ↑X) :
    PaperCheck.answer X ≠ none ∧
    (PaperCheck.answer X = some true ↔ (obs (↑X : Set (Fin d → ℤ))).Finite) ∧
    (PaperCheck.answer X = some false ↔ (obs (↑X : Set (Fin d → ℤ))).Infinite) := by
  have h : PaperCheck.LC X := hx
  obtain ⟨h0, ht, hf⟩ := PaperCheck.question22 X
  rw [same_set X]
  exact ⟨fun hn => (h0.mp hn) h, ht.trans (and_iff_right h), hf.trans (and_iff_right h)⟩

#print axioms PublishedScope.same_set
#print axioms PublishedScope.question22
#print PublishedScope.question22

end PublishedScope
