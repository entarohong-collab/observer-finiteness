module

public import AHS_Q22_Complete

@[expose] public section


/-!
# Check the statements of the paper against Mathlib's real convex hull

This client does not change the original proof modules. It expresses the
observer set directly in terms of the ordinary integer lattice and convexHull.
All calls below use the same finite input and preserve the returned witnesses.
-/
namespace PaperCheck

open AHSQ22 AHSQ22.Effective
open scoped BigOperators
variable {d : ℕ}

def embed (x : Fin d → ℤ) : Fin d → ℝ := fun i => (x i : ℝ)

def LC (X : Finset (Fin d → ℤ)) : Prop :=
  {z | embed z ∈ convexHull ℝ (embed '' (↑X : Set (Fin d → ℤ)))} = ↑X

def observers (X : Finset (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {y | y ∉ X ∧ LC (insert y X)}

theorem lc_iff (X : Finset (Fin d → ℤ)) : LC X ↔ IsLatticeConvex X := by
  classical
  have h (z : Fin d → ℤ) :
      InConvHull (X.image coePt) (coePt z) ↔
        embed z ∈ convexHull ℝ (embed '' (↑X : Set (Fin d → ℤ))) := by
    rw [inConvHull_iff_mem_convexHull, Finset.coe_image]
    rfl
  constructor
  · intro he z hz
    change {x | embed x ∈ convexHull ℝ (embed '' (↑X : Set (Fin d → ℤ)))} = ↑X at he
    change z ∈ (↑X : Set (Fin d → ℤ))
    rw [← he]
    exact (h z).mp hz
  · intro hx
    apply Set.ext
    intro z
    change (embed z ∈ convexHull ℝ (embed '' (↑X : Set (Fin d → ℤ)))) ↔ z ∈ X
    exact ⟨fun hz => hx z ((h z).mpr hz),
      fun hz => subset_convexHull ℝ _ (Set.mem_image_of_mem embed hz)⟩

theorem observers_eq (X : Finset (Fin d → ℤ)) : observers X = ObsSet X := by
  ext y
  change y ∉ X ∧ LC (insert y X) ↔ y ∉ X ∧ IsLatticeConvex (insert y X)
  rw [lc_iff]

/-- Theorem 1.1. Lines use all integer indices and rays use natural indices. -/
theorem paper11 (X : Finset (Fin d → ℤ)) :
    ((observers X).Infinite ↔
      ∃ p v : Fin d → ℤ, v ≠ 0 ∧ ∀ k : ℤ, (fun i => p i + k * v i) ∈ observers X) ∧
    ((observers X).Infinite ↔
      ∃ p v : Fin d → ℤ, v ≠ 0 ∧ ∀ k : ℕ, (fun i => p i + (k : ℤ) * v i) ∈ observers X) := by
  rw [observers_eq]
  exact ahs_q22_theorem_1_1 X

/-- Theorem 1.2. This is the actual Boolean returned for a proposed ray. -/
theorem paper12 (X : Finset (Fin d → ℤ)) (h : LC X) (p v : Fin d → ℤ) (hv : v ≠ 0) :
    rayDecision X ((lc_iff X).mp h) p v hv = true ↔
      ∀ k : ℕ, (fun i => p i + (k : ℤ) * v i) ∈ observers X := by
  rw [observers_eq]
  exact rayDecision_iff _ hv

/-- Theorem 1.3. The exact set and the full infinite ray are output witnesses. -/
theorem paper13 (X : Finset (Fin d → ℤ)) (h : LC X) :
    ((observers X).Finite ↔ ∃ O, run X = some (.inl O) ∧ observers X = ↑O) ∧
    ((observers X).Infinite ↔ ∃ p v, run X = some (.inr (p,v)) ∧
      p ∉ X ∧ v ≠ 0 ∧ ∀ k : ℕ, (fun i => p i + (k : ℤ) * v i) ∈ observers X) := by
  rw [observers_eq]
  obtain ⟨hf,hi⟩ := ahs_q22_all_dims X ((lc_iff X).mp h)
  refine ⟨hf, ?_, ?_⟩
  · intro H
    obtain ⟨p,v,r,hv,hr⟩ := hi.mp H
    have hp : p ∉ X := by
      have he : linePt p v ((0 : ℕ) : ℤ) = p := by
        funext i
        simp [linePt]
      have hh := (hr 0).1
      rw [he] at hh
      exact hh
    exact ⟨p,v,r,hp,hv,hr⟩
  · rintro ⟨p,v,r,_,hv,hr⟩
    exact hi.mpr ⟨p,v,r,hv,hr⟩

/-- The Boolean answer with no proof argument supplied by a caller. -/
def answer (X : Finset (Fin d → ℤ)) : Option Bool := (run X).map Sum.isLeft

theorem question22 (X : Finset (Fin d → ℤ)) :
    (answer X = none ↔ ¬LC X) ∧
    (answer X = some true ↔ LC X ∧ (observers X).Finite) ∧
    (answer X = some false ↔ LC X ∧ (observers X).Infinite) := by
  by_cases h : LC X
  · obtain ⟨hf,hi⟩ := paper13 X h
    rcases (observers X).finite_or_infinite with fin | inf
    · obtain ⟨O,e,_⟩ := hf.mp fin
      simp [answer,e,h,fin]
    · obtain ⟨p,v,e,_⟩ := hi.mp inf
      simp [answer,e,h,inf]
  · have e := (run_spec X).1.mpr (fun hc => h ((lc_iff X).mpr hc))
    simp [answer,e,h]

/- Proposition 5.1 names a particular line. The following proof specializes
the argument of AHSQ22.twoDelta4_arith_line to its actual witnesses. -/
set_option maxHeartbeats 1800000 in
theorem specified_line (k : ℤ) : ![k, 1, 1, 1] ∈ observers twoDelta4 := by
  rw [observers_eq]
  have he : (![k,1,1,1] : Fin 4 → ℤ) = linePt ![0,1,1,1] ![1,0,0,0] k := by
    funext i
    fin_cases i <;> simp [linePt]
  rw [he]
  change IsObserver twoDelta4 (linePt ![0,1,1,1] ![1,0,0,0] k)
  let yk : IntPt 4 := linePt ![0, 1, 1, 1] ![1, 0, 0, 0] k
  have hyk_not : yk ∉ twoDelta4 := by
    intro hmem
    have h := (mem_twoDelta4_iff yk).mp hmem
    have h1 : yk 1 = 1 := by simp [yk, linePt]
    have h2 : yk 2 = 1 := by simp [yk, linePt]
    have h3 : yk 3 = 1 := by simp [yk, linePt]
    omega
  refine ⟨hyk_not, fun z hz => ?_⟩
  rcases (inConvHull_insert_iff twoDelta4 yk hyk_not (coePt z)).mp hz with
    ⟨w0, wt, hw0, hwt, hsum, hcoord⟩
  by_cases hw0_zero : w0 = 0
  · -- w0 = 0 => z in conv(twoDelta4) cap Z^4 = twoDelta4
    have hz_in : InConvHull (twoDelta4.image coePt) (coePt z) := by
      classical
      let W : RealPt 4 → ℝ := fun p =>
        if h : ∃ x ∈ twoDelta4, coePt x = p then wt (Classical.choose h) else 0
      have hW : ∀ x ∈ twoDelta4, W (coePt x) = wt x := by
        intro x hx
        have hex : ∃ a ∈ twoDelta4, coePt a = coePt x := ⟨x, hx, rfl⟩
        have hch : Classical.choose hex = x := coePt_injective (Classical.choose_spec hex).2
        simp [W, hex, hch]
      refine ⟨W, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        rw [hW x hx]; exact hwt x hx
      · rw [Finset.sum_image (fun a _ b _ h => coePt_injective h),
            Finset.sum_congr rfl (fun x hx => hW x hx)]
        linarith
      · intro i
        rw [Finset.sum_image (fun a _ b _ h => coePt_injective h)]
        have hc : ∑ x ∈ twoDelta4, W (coePt x) * coePt x i = ∑ x ∈ twoDelta4, wt x * (x i : ℝ) := by
          apply Finset.sum_congr rfl; intro x hx; rw [hW x hx]; rfl
        rw [hc]
        have hi := hcoord i
        rw [hw0_zero, zero_mul, zero_add] at hi
        exact hi
    exact Finset.mem_insert_of_mem (twoDelta4_latticeConvex z hz_in)
  · -- w0 > 0 => z_1, z_2, z_3 >= w0 > 0 => integers z_1, z_2, z_3 >= 1 => z_1+z_2+z_3 >= 3 => w0 = 1 => z = yk.
    have hw0_pos : 0 < w0 := lt_of_le_of_ne hw0 (Ne.symm hw0_zero)
    have hz_ge1 : ∀ i : Fin 4, i ≠ 0 → (1 : ℤ) ≤ z i := by
      intro i hi0
      have hyki : (yk i : ℝ) = 1 := by
        fin_cases i
        · exact absurd rfl hi0
        · simp [yk, linePt]
        · simp [yk, linePt]
        · simp [yk, linePt]
      have hsum_nn : 0 ≤ ∑ x ∈ twoDelta4, wt x * (x i : ℝ) := by
        apply Finset.sum_nonneg; intro x hx
        rcases (mem_twoDelta4_iff x).mp hx with ⟨h0, h1, h2, h3, _⟩
        have hxi : (0 : ℝ) ≤ (x i : ℝ) := by
          fin_cases i
          · exact_mod_cast h0
          · exact_mod_cast h1
          · exact_mod_cast h2
          · exact_mod_cast h3
        exact mul_nonneg (hwt x hx) hxi
      have hzi_pos : (0 : ℝ) < (z i : ℝ) := by
        have hi := hcoord i; dsimp only [coePt] at hi; rw [hyki, mul_one] at hi; linarith
      have hzi_int : (0 : ℤ) < z i := by exact_mod_cast hzi_pos
      omega
    have hz123_ge3 : (3 : ℝ) ≤ (z 1 : ℝ) + (z 2 : ℝ) + (z 3 : ℝ) := by
      have h1 : (1 : ℤ) ≤ z 1 := hz_ge1 1 (by decide)
      have h2 : (1 : ℤ) ≤ z 2 := hz_ge1 2 (by decide)
      have h3 : (1 : ℤ) ≤ z 3 := hz_ge1 3 (by decide)
      exact_mod_cast (by omega : (3 : ℤ) ≤ z 1 + z 2 + z 3)
    have hz123_le : (z 1 : ℝ) + (z 2 : ℝ) + (z 3 : ℝ) ≤ 3 * w0 + 2 * (1 - w0) := by
      have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
      dsimp only [coePt] at h1 h2 h3
      have hy1 : (yk 1 : ℝ) = 1 := by simp [yk, linePt]
      have hy2 : (yk 2 : ℝ) = 1 := by simp [yk, linePt]
      have hy3 : (yk 3 : ℝ) = 1 := by simp [yk, linePt]
      rw [hy1, mul_one] at h1; rw [hy2, mul_one] at h2; rw [hy3, mul_one] at h3
      have hsum_le2 : ∑ x ∈ twoDelta4, wt x * ((x 1 : ℝ) + (x 2 : ℝ) + (x 3 : ℝ)) ≤
          2 * (∑ x ∈ twoDelta4, wt x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro x hx
        have hx4 := (mem_twoDelta4_iff x).mp hx
        have hle : (x 1 : ℝ) + (x 2 : ℝ) + (x 3 : ℝ) ≤ 2 := by
          exact_mod_cast (by omega : x 1 + x 2 + x 3 ≤ 2)
        have hnn := hwt x hx
        nlinarith
      have hcomb : ∑ x ∈ twoDelta4, wt x * (x 1 : ℝ) + ∑ x ∈ twoDelta4, wt x * (x 2 : ℝ) +
          ∑ x ∈ twoDelta4, wt x * (x 3 : ℝ) =
          ∑ x ∈ twoDelta4, wt x * ((x 1 : ℝ) + (x 2 : ℝ) + (x 3 : ℝ)) := by
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      linarith
    have hw0_1 : w0 = 1 := by
      have hwt_sum_nn : 0 ≤ ∑ x ∈ twoDelta4, wt x := Finset.sum_nonneg (fun x hx => hwt x hx)
      linarith
    have hwt_zero : ∀ x ∈ twoDelta4, wt x = 0 := by
      have hsum0 : ∑ x ∈ twoDelta4, wt x = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x hx => hwt x hx)).mp hsum0
    have hz_eq : z = yk := by
      funext i
      have hi := hcoord i; dsimp only [coePt] at hi
      have h0 : ∑ x ∈ twoDelta4, wt x * (x i : ℝ) = 0 :=
        Finset.sum_eq_zero (fun x hx => by rw [hwt_zero x hx, zero_mul])
      rw [hw0_1, one_mul, h0, add_zero] at hi
      exact_mod_cast hi.symm
    rw [hz_eq]
    exact Finset.mem_insert_self _ _

theorem paper51 :
    (∀ x : Fin 4 → ℤ, x ∈ twoDelta4 ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ x 0 + x 1 + x 2 + x 3 ≤ 2) ∧
    twoDelta4.card = 15 ∧ LC twoDelta4 ∧ HasLatticeWidth twoDelta4 2 ∧
    (∀ k : ℤ, ![k, 1, 1, 1] ∈ observers twoDelta4) ∧ (observers twoDelta4).Infinite := by
  obtain ⟨hc,hl,hw,_,hi,_⟩ := example_4d
  exact ⟨mem_twoDelta4_iff,hc,(lc_iff _).mpr hl,hw,specified_line,
    by rw [observers_eq]; exact hi⟩

end PaperCheck

#print axioms PaperCheck.lc_iff
#print axioms PaperCheck.observers_eq
#print axioms PaperCheck.paper11
#print axioms PaperCheck.paper12
#print axioms PaperCheck.paper13
#print axioms PaperCheck.answer
#print axioms PaperCheck.question22
#print axioms PaperCheck.specified_line
#print axioms PaperCheck.paper51
