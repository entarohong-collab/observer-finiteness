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


-- Source file AHS_Q22_Defs.lean

namespace AHSQ22

open scoped BigOperators

/-- Integer lattice points in Z^d. -/
abbrev IntPt (d : ℕ) := Fin d → ℤ

/-- Real points in R^d. -/
abbrev RealPt (d : ℕ) := Fin d → ℝ

/-- Rational points in Q^d. -/
abbrev RatPt (d : ℕ) := Fin d → ℚ

/-- Canonical embedding Z^d -> R^d. -/
def coePt {d : ℕ} (x : IntPt d) : RealPt d := fun i => (x i : ℝ)

/-- Canonical embedding Q^d -> R^d. -/
def coeRatPt {d : ℕ} (x : RatPt d) : RealPt d := fun i => (x i : ℝ)

/-- Dot product in R^d. -/
def dotR {d : ℕ} (u v : RealPt d) : ℝ := ∑ i : Fin d, u i * v i

/-- Dot product of an integer vector and a real vector. -/
def dotIR {d : ℕ} (u : IntPt d) (v : RealPt d) : ℝ := ∑ i : Fin d, (u i : ℝ) * v i

/-- Dot product in Z^d. -/
def dotI {d : ℕ} (u v : IntPt d) : ℤ := ∑ i : Fin d, u i * v i

/-- Dot product in Q^d. -/
def dotQ {d : ℕ} (u v : RatPt d) : ℚ := ∑ i : Fin d, u i * v i

/-- Pointwise addition on Z^d. -/
def addI {d : ℕ} (x y : IntPt d) : IntPt d := fun i => x i + y i

/-- Pointwise scalar multiplication on Z^d. -/
def smulI {d : ℕ} (k : ℤ) (v : IntPt d) : IntPt d := fun i => k * v i

/-- Pointwise linear combination p0 + k * v in Z^d. -/
def linePt {d : ℕ} (p0 v : IntPt d) (k : ℤ) : IntPt d := fun i => p0 i + k * v i

lemma coePt_injective {d : ℕ} : Function.Injective (@coePt d) := by
  intro x y h
  funext i
  have hi : (x i : ℝ) = (y i : ℝ) := congrFun h i
  exact_mod_cast hi

lemma dotIR_coePt {d : ℕ} (u x : IntPt d) : dotIR u (coePt x) = (dotI u x : ℝ) := by
  unfold dotIR dotI coePt
  push_cast
  rfl

/-- Membership in the convex hull of a finite set S subset R^d. -/
def InConvHull {d : ℕ} (S : Finset (RealPt d)) (z : RealPt d) : Prop :=
  ∃ w : RealPt d → ℝ,
    (∀ x ∈ S, 0 ≤ w x) ∧
    (∑ x ∈ S, w x = 1) ∧
    (∀ i : Fin d, ∑ x ∈ S, w x * x i = z i)

/-- A finite set X subset Z^d is lattice-convex if conv(X) cap Z^d = X. -/
def IsLatticeConvex {d : ℕ} (X : Finset (IntPt d)) : Prop :=
  ∀ z : IntPt d, InConvHull (X.image coePt) (coePt z) → z ∈ X

/-- A point y in Z^d \ X observes X if conv(X union {y}) cap Z^d = X union {y}. -/
def IsObserver {d : ℕ} (X : Finset (IntPt d)) (y : IntPt d) : Prop :=
  y ∉ X ∧ ∀ z : IntPt d, InConvHull ((insert y X).image coePt) (coePt z) → z ∈ insert y X

/-- The set Obs(X) of all observers of X. -/
def ObsSet {d : ℕ} (X : Finset (IntPt d)) : Set (IntPt d) :=
  { y | IsObserver X y }

/-- S contains a bi-infinite arithmetic line p0 + Z * v with v != 0. -/
def HasArithLine {d : ℕ} (S : Set (IntPt d)) : Prop :=
  ∃ p0 v : IntPt d, v ≠ 0 ∧ ∀ k : ℤ, linePt p0 v k ∈ S

/-- S contains an arithmetic ray p0 + Z_{>= 0} * v with v != 0. -/
def HasArithRay {d : ℕ} (S : Set (IntPt d)) : Prop :=
  ∃ p0 v : IntPt d, v ≠ 0 ∧ ∀ k : ℕ, linePt p0 v (k : ℤ) ∈ S

theorem hasArithLine_imp_hasArithRay {d : ℕ} {S : Set (IntPt d)}
    (h : HasArithLine S) : HasArithRay S := by
  rcases h with ⟨p0, v, hv, hline⟩
  exact ⟨p0, v, hv, fun k => hline (k : ℤ)⟩

theorem hasArithRay_imp_infinite {d : ℕ} {S : Set (IntPt d)}
    (h : HasArithRay S) : S.Infinite := by
  rcases h with ⟨p0, v, hv, hray⟩
  have hcoord : ∃ i : Fin d, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    funext i
    exact hall i
  rcases hcoord with ⟨i0, hi0⟩
  have hinj : Function.Injective (fun k : ℕ => linePt p0 v (k : ℤ)) := by
    intro k1 k2 heq
    have h1 : p0 i0 + (k1 : ℤ) * v i0 = p0 i0 + (k2 : ℤ) * v i0 := congrFun heq i0
    have h2 : ((k1 : ℤ) - (k2 : ℤ)) * v i0 = 0 := by linarith
    have h3 : (k1 : ℤ) - (k2 : ℤ) = 0 := (mul_eq_zero.mp h2).resolve_right hi0
    omega
  exact Set.infinite_of_injective_forall_mem hinj hray

/-- Explicit characterization of conv(X union {y}) using weights (w0, w_x). -/
theorem inConvHull_insert_iff {d : ℕ} (X : Finset (IntPt d)) (y : IntPt d) (hy : y ∉ X)
    (z : RealPt d) :
    InConvHull ((insert y X).image coePt) z ↔
      ∃ (w0 : ℝ) (w : IntPt d → ℝ),
        0 ≤ w0 ∧
        (∀ x ∈ X, 0 ≤ w x) ∧
        w0 + ∑ x ∈ X, w x = 1 ∧
        (∀ i : Fin d, w0 * (y i : ℝ) + ∑ x ∈ X, w x * (x i : ℝ) = z i) := by
  have hy_img : coePt y ∉ X.image coePt := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxy⟩
    exact hy (coePt_injective hxy ▸ hx)
  rw [Finset.image_insert]
  constructor
  · rintro ⟨W, hW_nonneg, hW_sum, hW_coord⟩
    refine ⟨W (coePt y), fun x => W (coePt x), ?_, ?_, ?_, ?_⟩
    · exact hW_nonneg _ (Finset.mem_insert_self _ _)
    · intro x hx
      exact hW_nonneg _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem coePt hx))
    · rw [Finset.sum_insert hy_img] at hW_sum
      rw [Finset.sum_image (fun a _ b _ h => coePt_injective h)] at hW_sum
      exact hW_sum
    · intro i
      have hi := hW_coord i
      rw [Finset.sum_insert hy_img] at hi
      rw [Finset.sum_image (fun a _ b _ h => coePt_injective h)] at hi
      exact hi
  · rintro ⟨w0, w, hw0, hw, hsum, hcoord⟩
    classical
    let W : RealPt d → ℝ := fun p =>
      if p = coePt y then w0
      else if h : ∃ x ∈ X, coePt x = p then w (Classical.choose h) else 0
    have hWy : W (coePt y) = w0 := by simp [W]
    have hWx : ∀ x ∈ X, W (coePt x) = w x := by
      intro x hx
      have hne : coePt x ≠ coePt y := fun h => hy (coePt_injective h ▸ hx)
      have hex : ∃ a ∈ X, coePt a = coePt x := ⟨x, hx, rfl⟩
      have hchoose : Classical.choose hex = x := coePt_injective (Classical.choose_spec hex).2
      simp [W, hne, hex, hchoose]
    refine ⟨W, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpX
      · rw [hWy]; exact hw0
      · rcases Finset.mem_image.mp hpX with ⟨x, hx, rfl⟩
        rw [hWx x hx]; exact hw x hx
    · rw [Finset.sum_insert hy_img, hWy,
          Finset.sum_image (fun a _ b _ h => coePt_injective h)]
      rw [Finset.sum_congr rfl (fun x hx => hWx x hx)]
      exact hsum
    · intro i
      rw [Finset.sum_insert hy_img, hWy,
          Finset.sum_image (fun a _ b _ h => coePt_injective h)]
      have hcongr : ∑ x ∈ X, W (coePt x) * coePt x i = ∑ x ∈ X, w x * (x i : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hWx x hx]; rfl
      rw [hcongr]
      exact hcoord i

/-- Unimodular affine transformation on Z^d: x |-> U * x + b with U in GL_d(Z). -/
structure UnimodularAffine (d : ℕ) where
  mat : Matrix (Fin d) (Fin d) ℤ
  inv : Matrix (Fin d) (Fin d) ℤ
  shift : IntPt d
  mul_inv : mat * inv = 1
  inv_mul : inv * mat = 1

namespace UnimodularAffine

def applyI {d : ℕ} (T : UnimodularAffine d) (x : IntPt d) : IntPt d :=
  fun i => (∑ j : Fin d, T.mat i j * x j) + T.shift i

def symmI {d : ℕ} (T : UnimodularAffine d) (y : IntPt d) : IntPt d :=
  fun i => ∑ j : Fin d, T.inv i j * (y j - T.shift j)

def applyR {d : ℕ} (T : UnimodularAffine d) (x : RealPt d) : RealPt d :=
  fun i => (∑ j : Fin d, (T.mat i j : ℝ) * x j) + (T.shift i : ℝ)

lemma symmI_applyI {d : ℕ} (T : UnimodularAffine d) (x : IntPt d) :
    T.symmI (T.applyI x) = x := by
  funext i
  unfold symmI applyI
  simp only [add_sub_cancel_right]
  calc
    ∑ j : Fin d, T.inv i j * ∑ k : Fin d, T.mat j k * x k
      = ∑ j : Fin d, ∑ k : Fin d, (T.inv i j * T.mat j k) * x k := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; ring
    _ = ∑ k : Fin d, (∑ j : Fin d, T.inv i j * T.mat j k) * x k := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_mul]
    _ = ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℤ) i k * x k := by
          apply Finset.sum_congr rfl; intro k _
          have h := congrFun (congrFun T.inv_mul i) k
          simp only [Matrix.mul_apply] at h
          rw [h]
    _ = x i := by simp [Matrix.one_apply]

lemma applyI_symmI {d : ℕ} (T : UnimodularAffine d) (y : IntPt d) :
    T.applyI (T.symmI y) = y := by
  funext i
  unfold applyI symmI
  have hsum : ∑ j : Fin d, T.mat i j * ∑ k : Fin d, T.inv j k * (y k - T.shift k)
      = y i - T.shift i := by
    calc
      ∑ j : Fin d, T.mat i j * ∑ k : Fin d, T.inv j k * (y k - T.shift k)
        = ∑ j : Fin d, ∑ k : Fin d, (T.mat i j * T.inv j k) * (y k - T.shift k) := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ k : Fin d, (∑ j : Fin d, T.mat i j * T.inv j k) * (y k - T.shift k) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_mul]
      _ = ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℤ) i k * (y k - T.shift k) := by
            apply Finset.sum_congr rfl; intro k _
            have h := congrFun (congrFun T.mul_inv i) k
            simp only [Matrix.mul_apply] at h
            rw [h]
      _ = y i - T.shift i := by simp [Matrix.one_apply]
  linarith

lemma applyI_injective {d : ℕ} (T : UnimodularAffine d) : Function.Injective T.applyI :=
  Function.LeftInverse.injective T.symmI_applyI

lemma applyR_coePt {d : ℕ} (T : UnimodularAffine d) (x : IntPt d) :
    T.applyR (coePt x) = coePt (T.applyI x) := by
  funext i
  unfold applyR applyI coePt
  push_cast
  rfl

/-- Inverse unimodular affine transformation. -/
def inverse {d : ℕ} (T : UnimodularAffine d) : UnimodularAffine d where
  mat := T.inv
  inv := T.mat
  shift := fun i => -(∑ j : Fin d, T.inv i j * T.shift j)
  mul_inv := T.inv_mul
  inv_mul := T.mul_inv

lemma inverse_applyI {d : ℕ} (T : UnimodularAffine d) (y : IntPt d) :
    T.inverse.applyI y = T.symmI y := by
  funext i
  unfold inverse applyI symmI
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

lemma inConvHull_map_applyR {d : ℕ} (T : UnimodularAffine d) (S : Finset (IntPt d))
    (z : IntPt d) (h : InConvHull (S.image coePt) (coePt z)) :
    InConvHull ((S.image T.applyI).image coePt) (coePt (T.applyI z)) := by
  classical
  rcases h with ⟨w, hw_nonneg, hw_sum, hw_coord⟩
  let W : RealPt d → ℝ := fun p =>
    if h : ∃ x ∈ S, coePt (T.applyI x) = p then w (coePt (Classical.choose h)) else 0
  have hW_val : ∀ x ∈ S, W (coePt (T.applyI x)) = w (coePt x) := by
    intro x hx
    have hex : ∃ a ∈ S, coePt (T.applyI a) = coePt (T.applyI x) := ⟨x, hx, rfl⟩
    have hch : Classical.choose hex = x :=
      T.applyI_injective (coePt_injective (Classical.choose_spec hex).2)
    simp [W, hex, hch]
  have himg_eq : (S.image T.applyI).image coePt = S.image (fun x => coePt (T.applyI x)) := by
    ext p; simp
  have hinj_c : Function.Injective (fun x : IntPt d => coePt (T.applyI x)) :=
    coePt_injective.comp T.applyI_injective
  refine ⟨W, ?_, ?_, ?_⟩
  · intro p hp
    rw [himg_eq] at hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    rw [hW_val x hx]
    exact hw_nonneg _ (Finset.mem_image_of_mem coePt hx)
  · rw [himg_eq, Finset.sum_image (fun a _ b _ h => hinj_c h)]
    rw [Finset.sum_congr rfl (fun x hx => hW_val x hx)]
    rw [← Finset.sum_image (fun a _ b _ h => coePt_injective h)]
    exact hw_sum
  · intro i
    rw [himg_eq, Finset.sum_image (fun a _ b _ h => hinj_c h)]
    have hsum_eq : ∑ x ∈ S, W (coePt (T.applyI x)) * (coePt (T.applyI x)) i =
        ∑ x ∈ S, w (coePt x) * ((∑ j : Fin d, (T.mat i j : ℝ) * (x j : ℝ)) + (T.shift i : ℝ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hW_val x hx, ← T.applyR_coePt x]
      rfl
    rw [hsum_eq]
    have h1 : ∑ x ∈ S, w (coePt x) * ((∑ j : Fin d, (T.mat i j : ℝ) * (x j : ℝ)) + (T.shift i : ℝ))
        = (∑ j : Fin d, (T.mat i j : ℝ) * ∑ x ∈ S, w (coePt x) * (x j : ℝ)) +
          (∑ x ∈ S, w (coePt x)) * (T.shift i : ℝ) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      calc
        ∑ x ∈ S, w (coePt x) * ∑ j : Fin d, (T.mat i j : ℝ) * (x j : ℝ)
          = ∑ x ∈ S, ∑ j : Fin d, (T.mat i j : ℝ) * (w (coePt x) * (x j : ℝ)) := by
              apply Finset.sum_congr rfl; intro x _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ j : Fin d, ∑ x ∈ S, (T.mat i j : ℝ) * (w (coePt x) * (x j : ℝ)) := Finset.sum_comm
        _ = ∑ j : Fin d, (T.mat i j : ℝ) * ∑ x ∈ S, w (coePt x) * (x j : ℝ) := by
              apply Finset.sum_congr rfl; intro j _
              rw [← Finset.mul_sum]
    rw [h1]
    have hw_sum' : ∑ x ∈ S, w (coePt x) = 1 := by
      rw [← Finset.sum_image (fun a _ b _ h => coePt_injective h)]; exact hw_sum
    have hw_coord' : ∀ j : Fin d, ∑ x ∈ S, w (coePt x) * (x j : ℝ) = (z j : ℝ) := by
      intro j
      have hj := hw_coord j
      rw [Finset.sum_image (fun a _ b _ h => coePt_injective h)] at hj
      exact hj
    rw [hw_sum', one_mul]
    simp only [hw_coord']
    rw [← T.applyR_coePt z]
    rfl

theorem isObserver_iff_map {d : ℕ} (T : UnimodularAffine d) (X : Finset (IntPt d))
    (y : IntPt d) :
    IsObserver X y ↔ IsObserver (X.image T.applyI) (T.applyI y) := by
  classical
  constructor
  · rintro ⟨hy, hobs⟩
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hxy⟩
      exact hy (T.applyI_injective hxy ▸ hx)
    · intro z hz
      have hpre := T.inverse.inConvHull_map_applyR (insert (T.applyI y) (X.image T.applyI)) z hz
      have hset : (insert (T.applyI y) (X.image T.applyI)).image T.inverse.applyI = insert y X := by
        ext a
        simp only [Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨b, rfl | ⟨x, hx, rfl⟩, rfl⟩
          · left; rw [T.inverse_applyI, T.symmI_applyI]
          · right; rw [T.inverse_applyI, T.symmI_applyI]; exact hx
        · rintro (ha_eq | ha)
          · subst ha_eq
            exact ⟨T.applyI a, Or.inl rfl, by rw [T.inverse_applyI, T.symmI_applyI]⟩
          · exact ⟨T.applyI a, Or.inr ⟨a, ha, rfl⟩, by rw [T.inverse_applyI, T.symmI_applyI]⟩
      rw [hset] at hpre
      have hmem := hobs (T.inverse.applyI z) hpre
      have hz_eq : T.applyI (T.inverse.applyI z) = z := by
        rw [T.inverse_applyI, T.applyI_symmI]
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · rw [← hz_eq, h1]; exact Finset.mem_insert_self _ _
      · rw [← hz_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem T.applyI h2)
  · rintro ⟨hy, hobs⟩
    refine ⟨?_, ?_⟩
    · intro hmem
      exact hy (Finset.mem_image_of_mem T.applyI hmem)
    · intro z hz
      have hmap := T.inConvHull_map_applyR (insert y X) z hz
      have hset : (insert y X).image T.applyI = insert (T.applyI y) (X.image T.applyI) := by
        rw [Finset.image_insert]
      rw [hset] at hmap
      have hmem := hobs (T.applyI z) hmap
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (T.applyI_injective h1))
      · rcases Finset.mem_image.mp h2 with ⟨x, hx, hxz⟩
        exact Finset.mem_insert_of_mem (T.applyI_injective hxz ▸ hx)

lemma applyI_linePt {d : ℕ} (T : UnimodularAffine d) (p0 v : IntPt d) (k : ℤ) :
    T.applyI (linePt p0 v k) = linePt (T.applyI p0) (fun i => ∑ j : Fin d, T.mat i j * v j) k := by
  funext i
  unfold applyI linePt
  simp only [mul_add, Finset.sum_add_distrib]
  have hmul : ∑ j : Fin d, T.mat i j * (k * v j) = k * ∑ j : Fin d, T.mat i j * v j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hmul]
  ring

theorem hasArithLine_iff_map {d : ℕ} (T : UnimodularAffine d) (X : Finset (IntPt d)) :
    HasArithLine (ObsSet X) ↔ HasArithLine (ObsSet (X.image T.applyI)) := by
  constructor
  · rintro ⟨p0, v, hv, hline⟩
    let v' : IntPt d := fun i => ∑ j : Fin d, T.mat i j * v j
    have hv' : v' ≠ 0 := by
      intro hzero
      apply hv
      have h1 := congrArg (fun u => T.symmI (fun i => u i + T.shift i)) hzero
      -- directly use T.inv * T.mat = 1
      funext i
      have hi : ∑ j : Fin d, T.inv i j * v' j = 0 := by
        simp [hzero]
      have hcalc : ∑ j : Fin d, T.inv i j * v' j = v i := by
        calc
          ∑ j : Fin d, T.inv i j * ∑ k : Fin d, T.mat j k * v k
            = ∑ j : Fin d, ∑ k : Fin d, (T.inv i j * T.mat j k) * v k := by
                apply Finset.sum_congr rfl; intro j _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro k _; ring
          _ = ∑ k : Fin d, (∑ j : Fin d, T.inv i j * T.mat j k) * v k := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _
                rw [Finset.sum_mul]
          _ = ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℤ) i k * v k := by
                apply Finset.sum_congr rfl; intro k _
                have h := congrFun (congrFun T.inv_mul i) k
                simp only [Matrix.mul_apply] at h; rw [h]
          _ = v i := by simp [Matrix.one_apply]
      rw [hcalc] at hi
      exact hi
    refine ⟨T.applyI p0, v', hv', fun k => ?_⟩
    rw [← T.applyI_linePt p0 v k]
    exact (T.isObserver_iff_map X _).mp (hline k)
  · rintro ⟨p0, v, hv, hline⟩
    let v' : IntPt d := fun i => ∑ j : Fin d, T.inv i j * v j
    have hv' : v' ≠ 0 := by
      intro hzero
      apply hv
      funext i
      have hi : ∑ j : Fin d, T.mat i j * v' j = 0 := by simp [hzero]
      have hcalc : ∑ j : Fin d, T.mat i j * v' j = v i := by
        calc
          ∑ j : Fin d, T.mat i j * ∑ k : Fin d, T.inv j k * v k
            = ∑ j : Fin d, ∑ k : Fin d, (T.mat i j * T.inv j k) * v k := by
                apply Finset.sum_congr rfl; intro j _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro k _; ring
          _ = ∑ k : Fin d, (∑ j : Fin d, T.mat i j * T.inv j k) * v k := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _
                rw [Finset.sum_mul]
          _ = ∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℤ) i k * v k := by
                apply Finset.sum_congr rfl; intro k _
                have h := congrFun (congrFun T.mul_inv i) k
                simp only [Matrix.mul_apply] at h; rw [h]
          _ = v i := by simp [Matrix.one_apply]
      rw [hcalc] at hi
      exact hi
    refine ⟨T.inverse.applyI p0, v', hv', fun k => ?_⟩
    have hpt : T.applyI (linePt (T.inverse.applyI p0) v' k) = linePt p0 v k := by
      rw [T.applyI_linePt]
      funext i
      unfold linePt
      have h1 : T.applyI (T.inverse.applyI p0) i = p0 i := by
        rw [T.inverse_applyI, T.applyI_symmI]
      have h2 : ∑ j : Fin d, T.mat i j * v' j = v i := by
        calc
          ∑ j : Fin d, T.mat i j * ∑ l : Fin d, T.inv j l * v l
            = ∑ j : Fin d, ∑ l : Fin d, (T.mat i j * T.inv j l) * v l := by
                apply Finset.sum_congr rfl; intro j _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro l _; ring
          _ = ∑ l : Fin d, (∑ j : Fin d, T.mat i j * T.inv j l) * v l := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro l _
                rw [Finset.sum_mul]
          _ = ∑ l : Fin d, (1 : Matrix (Fin d) (Fin d) ℤ) i l * v l := by
                apply Finset.sum_congr rfl; intro l _
                have h := congrFun (congrFun T.mul_inv i) l
                simp only [Matrix.mul_apply] at h; rw [h]
          _ = v i := by simp [Matrix.one_apply]
      dsimp only
      rw [h1, h2]
    exact (T.isObserver_iff_map X _).mpr (hpt ▸ hline k)

end UnimodularAffine

end AHSQ22

-- Source file AHS_Q22_Core.lean

namespace AHSQ22

open scoped BigOperators

/-! ### 1. Multi-Point Flatness Lemma (All Dimensions r >= 1) -/

/-- Open-ball interior membership in the convex hull of a finite set S subset R^r. -/
def InOpenConv {r : ℕ} (S : Finset (RealPt r)) (z : RealPt r) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ y : RealPt r, (∀ i : Fin r, |y i - z i| < ε) → InConvHull S y

/-- Lattice width of conv(S) in integer direction u. -/
def polyWidth {r : ℕ} (S : Finset (RealPt r)) (hS : S.Nonempty) (u : IntPt r) : ℝ :=
  S.sup' hS (dotIR u) - S.inf' hS (dotIR u)

/-- Khinchin's Flatness Property in dimension r with constant F >= 0:
    every nonempty finite vertex set S subset R^r whose convex hull has no interior
    integer point admits a nonzero integer direction u with width <= F. -/
def KhinchinFlatness (r : ℕ) (F : ℝ) : Prop :=
  0 ≤ F ∧ ∀ (S : Finset (RealPt r)) (hS : S.Nonempty),
    (∀ z : IntPt r, ¬ InOpenConv S (coePt z)) →
    ∃ u : IntPt r, u ≠ 0 ∧ polyWidth S hS u ≤ F

lemma inConvHull_of_inOpenConv {r : ℕ} {S : Finset (RealPt r)} {z : RealPt r}
    (h : InOpenConv S z) : InConvHull S z := by
  rcases h with ⟨ε, hε, hball⟩
  exact hball z (fun i => by simp [hε])

lemma dotIR_inConvHull_bounds {r : ℕ} {S : Finset (RealPt r)} (hS : S.Nonempty)
    {z : RealPt r} (hz : InConvHull S z) (u : IntPt r) :
    S.inf' hS (dotIR u) ≤ dotIR u z ∧ dotIR u z ≤ S.sup' hS (dotIR u) := by
  rcases hz with ⟨w, hw0, hw1, hwc⟩
  have hdot : dotIR u z = ∑ x ∈ S, w x * dotIR u x := by
    unfold dotIR
    calc
      ∑ i : Fin r, (u i : ℝ) * z i
        = ∑ i : Fin r, (u i : ℝ) * ∑ x ∈ S, w x * x i := by
            apply Finset.sum_congr rfl; intro i _; rw [hwc i]
      _ = ∑ i : Fin r, ∑ x ∈ S, w x * ((u i : ℝ) * x i) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      _ = ∑ x ∈ S, ∑ i : Fin r, w x * ((u i : ℝ) * x i) := Finset.sum_comm
      _ = ∑ x ∈ S, w x * ∑ i : Fin r, (u i : ℝ) * x i := by
            apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
  rw [hdot]
  constructor
  · calc
      S.inf' hS (dotIR u) = (∑ x ∈ S, w x) * S.inf' hS (dotIR u) := by rw [hw1, one_mul]
      _ = ∑ x ∈ S, w x * S.inf' hS (dotIR u) := Finset.sum_mul S w _
      _ ≤ ∑ x ∈ S, w x * dotIR u x := by
            apply Finset.sum_le_sum; intro x hx
            exact mul_le_mul_of_nonneg_left (Finset.inf'_le (dotIR u) hx) (hw0 x hx)
  · calc
      ∑ x ∈ S, w x * dotIR u x
        ≤ ∑ x ∈ S, w x * S.sup' hS (dotIR u) := by
            apply Finset.sum_le_sum; intro x hx
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' (dotIR u) hx) (hw0 x hx)
      _ = (∑ x ∈ S, w x) * S.sup' hS (dotIR u) := (Finset.sum_mul S w _).symm
      _ = S.sup' hS (dotIR u) := by rw [hw1, one_mul]

lemma coord_strict_of_inOpenConv {r : ℕ} {S : Finset (RealPt r)} (hS : S.Nonempty)
    {z : RealPt r} (hz : InOpenConv S z) (i0 : Fin r) :
    S.inf' hS (fun x => x i0) < z i0 ∧ z i0 < S.sup' hS (fun x => x i0) := by
  rcases hz with ⟨ε, hε, hball⟩
  let u0 : IntPt r := fun i => if i = i0 then 1 else 0
  have hu0 : ∀ x : RealPt r, dotIR u0 x = x i0 := by
    intro x; unfold dotIR u0; simp
  have h1 : InConvHull S (fun i => if i = i0 then z i - ε / 2 else z i) := by
    apply hball; intro i; split_ifs <;> simp [abs_of_pos, hε]
  have h2 : InConvHull S (fun i => if i = i0 then z i + ε / 2 else z i) := by
    apply hball; intro i; split_ifs <;> simp [abs_of_pos, hε]
  have hb1 := (dotIR_inConvHull_bounds hS h1 u0).1
  have hb2 := (dotIR_inConvHull_bounds hS h2 u0).2
  have hinf : S.inf' hS (dotIR u0) = S.inf' hS (fun x => x i0) :=
    Finset.inf'_congr hS rfl (fun x _ => hu0 x)
  have hsup : S.sup' hS (dotIR u0) = S.sup' hS (fun x => x i0) :=
    Finset.sup'_congr hS rfl (fun x _ => hu0 x)
  rw [hinf, hu0] at hb1; simp only [ite_true] at hb1
  rw [hsup, hu0] at hb2; simp only [ite_true] at hb2
  constructor <;> linarith

lemma inConvHull_convex_comb3 {r : ℕ} {S : Finset (RealPt r)}
    {a b x : RealPt r} (ha : a ∈ S) (hb : b ∈ S) (hx : InConvHull S x)
    {t1 t2 t3 : ℝ} (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3) (ht : t1 + t2 + t3 = 1) :
    InConvHull S (fun i => t1 * a i + t2 * b i + t3 * x i) := by
  classical
  rcases hx with ⟨w, hw0, hw1, hwc⟩
  let W : RealPt r → ℝ := fun p =>
    (if p = a then t1 else 0) + (if p = b then t2 else 0) + t3 * w p
  refine ⟨W, ?_, ?_, ?_⟩
  · intro p hp
    have h1 : 0 ≤ (if p = a then t1 else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if p = b then t2 else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ t3 * w p := mul_nonneg ht3 (hw0 p hp)
    linarith
  · simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, mul_one,
      Finset.sum_ite_eq', ha, hb, ite_true]
    exact ht
  · intro i
    have hsum : ∑ p ∈ S, W p * p i =
        (∑ p ∈ S, (if p = a then t1 else 0) * p i) +
        (∑ p ∈ S, (if p = b then t2 else 0) * p i) +
        t3 * (∑ p ∈ S, w p * p i) := by
      simp only [W, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro p _; ring
    rw [hsum, hwc i]
    have ha_sum : ∑ p ∈ S, (if p = a then t1 else 0) * p i = t1 * a i := by
      have : ∀ p ∈ S, (if p = a then t1 else 0) * p i = if p = a then t1 * p i else 0 := by
        intro p _; split_ifs <;> ring
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [ha]
    have hb_sum : ∑ p ∈ S, (if p = b then t2 else 0) * p i = t2 * b i := by
      have : ∀ p ∈ S, (if p = b then t2 else 0) * p i = if p = b then t2 * p i else 0 := by
        intro p _; split_ifs <;> ring
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [hb]
    rw [ha_sum, hb_sum]

/-- Theorem 1 (Multi-Point Flatness Lemma):
    If conv(S) in R^r (r >= 1) contains at most N interior lattice points,
    then its lattice width is at most (N + 1) * F. -/
theorem multi_point_flatness {r : ℕ} (hr : 0 < r) {F : ℝ}
    (hF : KhinchinFlatness r F) {N : ℕ}
    (S : Finset (RealPt r)) (hS : S.Nonempty)
    (E : Finset (IntPt r)) (hE_card : E.card ≤ N)
    (hE_cover : ∀ z : IntPt r, InOpenConv S (coePt z) → z ∈ E) :
    ∃ u : IntPt r, u ≠ 0 ∧ polyWidth S hS u ≤ ((N : ℝ) + 1) * F := by
  classical
  -- If conv(S) has empty interior, it is already lattice-free.
  by_cases hInt : ∃ z0 : RealPt r, InOpenConv S z0
  · rcases hInt with ⟨z0, hz0⟩
    let i0 : Fin r := ⟨0, hr⟩
    have hstrict := coord_strict_of_inOpenConv hS hz0 i0
    let α : ℝ := S.inf' hS (fun x => x i0)
    let β : ℝ := S.sup' hS (fun x => x i0)
    have hαβ : α < β := lt_trans hstrict.1 hstrict.2
    rcases Finset.exists_mem_eq_inf' hS (fun x => x i0) with ⟨a, haS, ha_eq⟩
    rcases Finset.exists_mem_eq_sup' hS (fun x => x i0) with ⟨b, hbS, hb_eq⟩
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let f_m : Fin (N + 1) → RealPt r → RealPt r := fun m x i =>
      (((N - m.val : ℕ) : ℝ) / ((N : ℝ) + 1)) * a i +
      ((m.val : ℝ) / ((N : ℝ) + 1)) * b i +
      (1 / ((N : ℝ) + 1)) * x i
    let Sm : Fin (N + 1) → Finset (RealPt r) := fun m => S.image (f_m m)
    have hSm_ne : ∀ m, (Sm m).Nonempty := fun m => hS.image (f_m m)
    -- Every interior point of conv(Sm m) lies in InOpenConv S and in the m-th open slice.
    have hSm_sub : ∀ m (y : RealPt r), InOpenConv (Sm m) y →
        InOpenConv S y ∧
        α + ((m.val : ℝ) / ((N : ℝ) + 1)) * (β - α) < y i0 ∧
        y i0 < α + (((m.val : ℝ) + 1) / ((N : ℝ) + 1)) * (β - α) := by
      intro m y hy
      have htsum : (((N - m.val : ℕ) : ℝ) / ((N : ℝ) + 1)) +
          ((m.val : ℝ) / ((N : ℝ) + 1)) + (1 / ((N : ℝ) + 1)) = 1 := by
        have hmle : m.val ≤ N := Nat.lt_succ_iff.mp m.isLt
        have hcast : ((N - m.val : ℕ) : ℝ) = (N : ℝ) - (m.val : ℝ) := Nat.cast_sub hmle
        rw [hcast]
        field_simp [ne_of_gt hN1_pos]
        ring
      have hconv_lift : ∀ z : RealPt r, InConvHull (Sm m) z → InConvHull S z := by
        intro z hz
        rcases hz with ⟨w, hw0, hw1, hwc⟩
        -- Pull back weights to S: z = t1 * a + t2 * b + t3 * x_avg
        let W : RealPt r → ℝ := fun p => ∑ q ∈ Sm m, if f_m m p = q then w q else 0
        -- Injectivity makes this pullback unambiguous.
        have hfm_inj : Function.Injective (f_m m) := by
          intro x1 x2 hfx
          funext i
          have hi := congrFun hfx i
          simp only [f_m] at hi
          have hmul : (1 / ((N : ℝ) + 1)) * x1 i = (1 / ((N : ℝ) + 1)) * x2 i := by linarith
          exact mul_left_cancel₀ (one_div_ne_zero (ne_of_gt hN1_pos)) hmul
        have hsum_img : ∑ p ∈ S, w (f_m m p) = 1 := by
          rw [← Finset.sum_image (fun x _ y _ h => hfm_inj h)]; exact hw1
        have hx_in : InConvHull S (fun i => ∑ p ∈ S, w (f_m m p) * p i) := by
          refine ⟨fun p => w (f_m m p), ?_, hsum_img, fun _ => rfl⟩
          intro p hp; exact hw0 _ (Finset.mem_image_of_mem (f_m m) hp)
        have hz_eq : z = fun i =>
            (((N - m.val : ℕ) : ℝ) / ((N : ℝ) + 1)) * a i +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * b i +
            (1 / ((N : ℝ) + 1)) * (∑ p ∈ S, w (f_m m p) * p i) := by
          funext i
          have hi := (hwc i).symm
          rw [Finset.sum_image (fun x _ y _ h => hfm_inj h)] at hi
          rw [hi]
          simp only [f_m, mul_add, Finset.sum_add_distrib]
          have s1 : ∑ p ∈ S, w (f_m m p) * ((((N - m.val : ℕ) : ℝ) / ((N : ℝ) + 1)) * a i) =
              (((N - m.val : ℕ) : ℝ) / ((N : ℝ) + 1)) * a i := by
            rw [← Finset.sum_mul, hsum_img, one_mul]
          have s2 : ∑ p ∈ S, w (f_m m p) * (((m.val : ℝ) / ((N : ℝ) + 1)) * b i) =
              ((m.val : ℝ) / ((N : ℝ) + 1)) * b i := by
            rw [← Finset.sum_mul, hsum_img, one_mul]
          have s3 : ∑ p ∈ S, w (f_m m p) * ((1 / ((N : ℝ) + 1)) * p i) =
              (1 / ((N : ℝ) + 1)) * ∑ p ∈ S, w (f_m m p) * p i := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
          rw [s1, s2, s3]
        rw [hz_eq]
        exact inConvHull_convex_comb3 haS hbS hx_in (by positivity) (by positivity) (by positivity) htsum
      have hyS : InOpenConv S y := by
        rcases hy with ⟨ε, hε, hball⟩
        exact ⟨ε, hε, fun z hz => hconv_lift z (hball z hz)⟩
      have hslice := coord_strict_of_inOpenConv (hSm_ne m) hy i0
      have hinf_m : α + ((m.val : ℝ) / ((N : ℝ) + 1)) * (β - α) ≤ (Sm m).inf' (hSm_ne m) (fun x => x i0) := by
        rw [Finset.le_inf'_iff]
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hxS, rfl⟩
        have hxα : α ≤ x i0 := Finset.inf'_le (fun p => p i0) hxS
        have hmle : m.val ≤ N := Nat.lt_succ_iff.mp m.isLt
        have hcast : ((N - m.val : ℕ) : ℝ) = (N : ℝ) - (m.val : ℝ) := Nat.cast_sub hmle
        simp only [f_m, ← ha_eq, ← hb_eq, hcast]
        have hle : (((N : ℝ) - (m.val : ℝ)) / ((N : ℝ) + 1)) * α +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * β + (1 / ((N : ℝ) + 1)) * α ≤
            (((N : ℝ) - (m.val : ℝ)) / ((N : ℝ) + 1)) * α +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * β + (1 / ((N : ℝ) + 1)) * x i0 := by
          gcongr
        have hid : α + ((m.val : ℝ) / ((N : ℝ) + 1)) * (β - α) =
            (((N : ℝ) - (m.val : ℝ)) / ((N : ℝ) + 1)) * α +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * β + (1 / ((N : ℝ) + 1)) * α := by
          field_simp [ne_of_gt hN1_pos]; ring
        linarith
      have hsup_m : (Sm m).sup' (hSm_ne m) (fun x => x i0) ≤ α + (((m.val : ℝ) + 1) / ((N : ℝ) + 1)) * (β - α) := by
        rw [Finset.sup'_le_iff]
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hxS, rfl⟩
        have hxβ : x i0 ≤ β := Finset.le_sup' (fun p => p i0) hxS
        have hmle : m.val ≤ N := Nat.lt_succ_iff.mp m.isLt
        have hcast : ((N - m.val : ℕ) : ℝ) = (N : ℝ) - (m.val : ℝ) := Nat.cast_sub hmle
        simp only [f_m, ← ha_eq, ← hb_eq, hcast]
        have hle : (((N : ℝ) - (m.val : ℝ)) / ((N : ℝ) + 1)) * α +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * β + (1 / ((N : ℝ) + 1)) * x i0 ≤
            (((N : ℝ) - (m.val : ℝ)) / ((N : ℝ) + 1)) * α +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * β + (1 / ((N : ℝ) + 1)) * β := by
          gcongr
        have hid : (((N : ℝ) - (m.val : ℝ)) / ((N : ℝ) + 1)) * α +
            ((m.val : ℝ) / ((N : ℝ) + 1)) * β + (1 / ((N : ℝ) + 1)) * β =
            α + (((m.val : ℝ) + 1) / ((N : ℝ) + 1)) * (β - α) := by
          field_simp [ne_of_gt hN1_pos]; ring
        linarith
      exact ⟨hyS, lt_of_le_of_lt hinf_m hslice.1, lt_of_lt_of_le hslice.2 hsup_m⟩
    -- By pigeonhole, some Sm m has no interior integer point.
    have hex_empty : ∃ m : Fin (N + 1), ∀ z : IntPt r, ¬ InOpenConv (Sm m) (coePt z) := by
      by_contra hnone
      push Not at hnone
      choose g hg using hnone
      have hgE : ∀ m : Fin (N + 1), g m ∈ E := fun m => hE_cover (g m) (hSm_sub m _ (hg m)).1
      have hg_inj : Function.Injective g := by
        intro m1 m2 hgeq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have h1 := (hSm_sub m1 _ (hg m1)).2.2
          have h2 := (hSm_sub m2 _ (hg m2)).2.1
          rw [hgeq] at h1
          have hm12 : ((m1.val : ℝ) + 1) ≤ (m2.val : ℝ) := by exact_mod_cast hlt
          have hdiv : ((m1.val : ℝ) + 1) / ((N : ℝ) + 1) ≤ (m2.val : ℝ) / ((N : ℝ) + 1) := by
            gcongr
          have hmul : (((m1.val : ℝ) + 1) / ((N : ℝ) + 1)) * (β - α) ≤
              ((m2.val : ℝ) / ((N : ℝ) + 1)) * (β - α) :=
            mul_le_mul_of_nonneg_right hdiv (le_of_lt (sub_pos.mpr hαβ))
          linarith
        · have h1 := (hSm_sub m2 _ (hg m2)).2.2
          have h2 := (hSm_sub m1 _ (hg m1)).2.1
          rw [hgeq] at h2
          have hm21 : ((m2.val : ℝ) + 1) ≤ (m1.val : ℝ) := by exact_mod_cast hgt
          have hdiv : ((m2.val : ℝ) + 1) / ((N : ℝ) + 1) ≤ (m1.val : ℝ) / ((N : ℝ) + 1) := by
            gcongr
          have hmul : (((m2.val : ℝ) + 1) / ((N : ℝ) + 1)) * (β - α) ≤
              ((m1.val : ℝ) / ((N : ℝ) + 1)) * (β - α) :=
            mul_le_mul_of_nonneg_right hdiv (le_of_lt (sub_pos.mpr hαβ))
          linarith
      have hcard : N + 1 ≤ E.card := by
        calc
          N + 1 = (Finset.univ : Finset (Fin (N + 1))).card := by simp
          _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
          _ ≤ E.card := Finset.card_le_card (fun x hx => by
                rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact hgE m)
      omega
    rcases hex_empty with ⟨m0, hm0⟩
    rcases hF.2 (Sm m0) (hSm_ne m0) hm0 with ⟨u, hu0, huw⟩
    refine ⟨u, hu0, ?_⟩
    -- polyWidth (Sm m0) u = (1 / (N + 1)) * polyWidth S u
    have hdot_fm : ∀ x : RealPt r, dotIR u (f_m m0 x) =
        (((N - m0.val : ℕ) : ℝ) / ((N : ℝ) + 1)) * dotIR u a +
        ((m0.val : ℝ) / ((N : ℝ) + 1)) * dotIR u b +
        (1 / ((N : ℝ) + 1)) * dotIR u x := by
      intro x
      unfold dotIR f_m
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    let c0 : ℝ := (((N - m0.val : ℕ) : ℝ) / ((N : ℝ) + 1)) * dotIR u a +
        ((m0.val : ℝ) / ((N : ℝ) + 1)) * dotIR u b
    have hsup_eq : (Sm m0).sup' (hSm_ne m0) (dotIR u) = c0 + (1 / ((N : ℝ) + 1)) * S.sup' hS (dotIR u) := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hxS, rfl⟩
        rw [hdot_fm x]
        have hx := Finset.le_sup' (dotIR u) hxS
        dsimp only [c0]; gcongr
      · rcases Finset.exists_mem_eq_sup' hS (dotIR u) with ⟨x, hxS, hxeq⟩
        rw [hxeq]
        have hmem : f_m m0 x ∈ Sm m0 := Finset.mem_image_of_mem _ hxS
        have hle := Finset.le_sup' (dotIR u) hmem
        rw [hdot_fm x] at hle
        exact hle
    have hinf_eq : (Sm m0).inf' (hSm_ne m0) (dotIR u) = c0 + (1 / ((N : ℝ) + 1)) * S.inf' hS (dotIR u) := by
      apply le_antisymm
      · rcases Finset.exists_mem_eq_inf' hS (dotIR u) with ⟨x, hxS, hxeq⟩
        rw [hxeq]
        have hmem : f_m m0 x ∈ Sm m0 := Finset.mem_image_of_mem _ hxS
        have hle := Finset.inf'_le (dotIR u) hmem
        rw [hdot_fm x] at hle
        exact hle
      · rw [Finset.le_inf'_iff]
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨x, hxS, rfl⟩
        rw [hdot_fm x]
        have hx := Finset.inf'_le (dotIR u) hxS
        dsimp only [c0]; gcongr
    unfold polyWidth at huw ⊢
    rw [hsup_eq, hinf_eq] at huw
    have hscale : (1 / ((N : ℝ) + 1)) * (S.sup' hS (dotIR u) - S.inf' hS (dotIR u)) ≤ F := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hscale (le_of_lt hN1_pos)
    have hlhs : ((N : ℝ) + 1) * ((1 / ((N : ℝ) + 1)) * (S.sup' hS (dotIR u) - S.inf' hS (dotIR u))) =
        S.sup' hS (dotIR u) - S.inf' hS (dotIR u) := by
      field_simp [ne_of_gt hN1_pos]
    linarith
  · push Not at hInt
    rcases hF.2 S hS (fun z => hInt (coePt z)) with ⟨u, hu0, huw⟩
    refine ⟨u, hu0, le_trans huw ?_⟩
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith [hF.1]

/-! ### 2. Quotient Eta-Inequality (All Dimensions r >= 1) -/

/-- Pair a vector u in R^r and scalar alpha in R into EuclideanSpace R (Fin (r + 1)). -/
def pairEuc {r : ℕ} (u : RealPt r) (α : ℝ) : EuclideanSpace ℝ (Fin (r + 1)) :=
  WithLp.equiv 2 (Fin (r + 1) → ℝ) |>.symm (Fin.snoc u α)

/-- Coordinate evaluation of a linearly parametrized family on EuclideanSpace R (Fin (r + 1)). -/
def paramEval {r s : ℕ} (lam : Fin s → ℝ) (c : Fin s → RealPt r)
    (v : EuclideanSpace ℝ (Fin (r + 1))) (i : Fin s) : ℝ :=
  (∑ j : Fin r, v (Fin.castSucc j) * c i j) + v (Fin.last r) * lam i

lemma paramEval_pairEuc {r s : ℕ} (lam : Fin s → ℝ) (c : Fin s → RealPt r)
    (u : RealPt r) (α : ℝ) (i : Fin s) :
    paramEval lam c (pairEuc u α) i = dotR u (c i) + α * lam i := by
  unfold paramEval pairEuc dotR
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Span (max - min) of paramEval over i in Fin s. -/
def paramSpan {r s : ℕ} (hs : 0 < s) (lam : Fin s → ℝ) (c : Fin s → RealPt r)
    (v : EuclideanSpace ℝ (Fin (r + 1))) : ℝ :=
  let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  Finset.univ.sup' hne (paramEval lam c v) - Finset.univ.inf' hne (paramEval lam c v)

/-- The relation subspace V subset R^(r+1) where paramEval is independent of i. -/
def relSubspace {r s : ℕ} (lam : Fin s → ℝ) (c : Fin s → RealPt r) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (r + 1))) where
  carrier := { v | ∀ i j : Fin s, paramEval lam c v i = paramEval lam c v j }
  add_mem' := by
    intro v1 v2 h1 h2 i j
    unfold paramEval at h1 h2 ⊢
    have hv1 := h1 i j
    have hv2 := h2 i j
    simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
    linarith
  zero_mem' := by
    intro i j; unfold paramEval; simp
  smul_mem' := by
    intro t v hv i j
    unfold paramEval at hv ⊢
    have h := hv i j
    simp only [PiLp.smul_apply, smul_eq_mul]
    have s1 : ∀ k : Fin s, (∑ l : Fin r, (t * v (Fin.castSucc l)) * c k l) +
        (t * v (Fin.last r)) * lam k =
        t * ((∑ l : Fin r, v (Fin.castSucc l) * c k l) + v (Fin.last r) * lam k) := by
      intro k; rw [mul_add, Finset.mul_sum]
      have hA : ∑ l : Fin r, (t * v (Fin.castSucc l)) * c k l =
          ∑ l : Fin r, t * (v (Fin.castSucc l) * c k l) :=
        Finset.sum_congr rfl (fun l _ => by ring)
      rw [hA]; ring
    rw [s1 i, s1 j, h]

lemma paramEval_continuous {r s : ℕ} (lam : Fin s → ℝ) (c : Fin s → RealPt r) (i : Fin s) :
    Continuous (fun v : EuclideanSpace ℝ (Fin (r + 1)) => paramEval lam c v i) := by
  unfold paramEval
  apply Continuous.add
  · apply continuous_finsetSum
    intro j _
    exact (PiLp.continuous_apply 2 _ (Fin.castSucc j)).mul continuous_const
  · exact (PiLp.continuous_apply 2 _ (Fin.last r)).mul continuous_const

lemma paramSpan_continuous {r s : ℕ} (hs : 0 < s) (lam : Fin s → ℝ) (c : Fin s → RealPt r) :
    Continuous (paramSpan hs lam c) := by
  let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  unfold paramSpan
  apply Continuous.sub
  · exact Continuous.finset_sup'_apply hne (fun i _ => paramEval_continuous lam c i)
  · exact Continuous.finset_inf'_apply hne (fun i _ => paramEval_continuous lam c i)

lemma paramSpan_add_rel {r s : ℕ} (hs : 0 < s) (lam : Fin s → ℝ) (c : Fin s → RealPt r)
    (v w : EuclideanSpace ℝ (Fin (r + 1))) (hw : w ∈ relSubspace lam c) :
    paramSpan hs lam c (v + w) = paramSpan hs lam c v := by
  let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  let i0 : Fin s := ⟨0, hs⟩
  let γ : ℝ := paramEval lam c w i0
  have hshift : ∀ i : Fin s, paramEval lam c (v + w) i = paramEval lam c v i + γ := by
    intro i
    have hwi : paramEval lam c w i = γ := hw i i0
    unfold paramEval at hwi ⊢
    simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
    linarith
  have hsup : Finset.univ.sup' hne (paramEval lam c (v + w)) =
      Finset.univ.sup' hne (paramEval lam c v) + γ := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _; rw [hshift i]
      linarith [Finset.le_sup' (paramEval lam c v) (Finset.mem_univ i)]
    · rcases Finset.exists_mem_eq_sup' hne (paramEval lam c v) with ⟨i, _, hi⟩
      rw [hi, ← hshift i]
      exact Finset.le_sup' (paramEval lam c (v + w)) (Finset.mem_univ i)
  have hinf : Finset.univ.inf' hne (paramEval lam c (v + w)) =
      Finset.univ.inf' hne (paramEval lam c v) + γ := by
    apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' hne (paramEval lam c v) with ⟨i, _, hi⟩
      rw [hi, ← hshift i]
      exact Finset.inf'_le (paramEval lam c (v + w)) (Finset.mem_univ i)
    · rw [Finset.le_inf'_iff]; intro i _; rw [hshift i]
      linarith [Finset.inf'_le (paramEval lam c v) (Finset.mem_univ i)]
  unfold paramSpan
  linarith

lemma paramSpan_smul_nonneg {r s : ℕ} (hs : 0 < s) (lam : Fin s → ℝ) (c : Fin s → RealPt r)
    {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin (r + 1))) :
    paramSpan hs lam c (t • v) = t * paramSpan hs lam c v := by
  let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have hsmul : ∀ i : Fin s, paramEval lam c (t • v) i = t * paramEval lam c v i := by
    intro i; unfold paramEval
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    have hA : ∑ l : Fin r, (t * v (Fin.castSucc l)) * c i l =
        ∑ l : Fin r, t * (v (Fin.castSucc l) * c i l) :=
      Finset.sum_congr rfl (fun l _ => by ring)
    rw [hA]; ring
  have hsup : Finset.univ.sup' hne (paramEval lam c (t • v)) =
      t * Finset.univ.sup' hne (paramEval lam c v) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _; rw [hsmul i]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (paramEval lam c v) (Finset.mem_univ i)) ht
    · rcases Finset.exists_mem_eq_sup' hne (paramEval lam c v) with ⟨i, _, hi⟩
      rw [hi, ← hsmul i]
      exact Finset.le_sup' (paramEval lam c (t • v)) (Finset.mem_univ i)
  have hinf : Finset.univ.inf' hne (paramEval lam c (t • v)) =
      t * Finset.univ.inf' hne (paramEval lam c v) := by
    apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' hne (paramEval lam c v) with ⟨i, _, hi⟩
      rw [hi, ← hsmul i]
      exact Finset.inf'_le (paramEval lam c (t • v)) (Finset.mem_univ i)
    · rw [Finset.le_inf'_iff]; intro i _; rw [hsmul i]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le (paramEval lam c v) (Finset.mem_univ i)) ht
  change Finset.univ.sup' hne (paramEval lam c (t • v)) - Finset.univ.inf' hne (paramEval lam c (t • v)) =
    t * (Finset.univ.sup' hne (paramEval lam c v) - Finset.univ.inf' hne (paramEval lam c v))
  rw [hsup, hinf]; ring

lemma paramSpan_pos_of_not_mem {r s : ℕ} (hs : 0 < s) (lam : Fin s → ℝ) (c : Fin s → RealPt r)
    {v : EuclideanSpace ℝ (Fin (r + 1))} (hv : v ∉ relSubspace lam c) :
    0 < paramSpan hs lam c v := by
  let hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have hne_val : ∃ i j : Fin s, paramEval lam c v i ≠ paramEval lam c v j := by
    by_contra h
    push Not at h
    exact hv h
  rcases hne_val with ⟨i, j, hij⟩
  unfold paramSpan
  have hi_le : paramEval lam c v i ≤ Finset.univ.sup' hne (paramEval lam c v) :=
    Finset.le_sup' _ (Finset.mem_univ i)
  have hj_le : paramEval lam c v j ≤ Finset.univ.sup' hne (paramEval lam c v) :=
    Finset.le_sup' _ (Finset.mem_univ j)
  have hinf_i : Finset.univ.inf' hne (paramEval lam c v) ≤ paramEval lam c v i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have hinf_j : Finset.univ.inf' hne (paramEval lam c v) ≤ paramEval lam c v j :=
    Finset.inf'_le _ (Finset.mem_univ j)
  rcases lt_or_gt_of_ne hij with hlt | hgt <;> linarith

/-- Theorem 2 (Quotient Eta-Inequality):
    There exists eta > 0 such that for every v in R^(r+1),
    paramSpan(v) >= eta * ||proj_{V^perp}(v)||. -/
theorem eta_inequality {r s : ℕ} (hs : 0 < s) (lam : Fin s → ℝ) (c : Fin s → RealPt r) :
    ∃ η : ℝ, 0 < η ∧
      ∀ v : EuclideanSpace ℝ (Fin (r + 1)),
        η * ‖((relSubspace lam c)ᗮ).starProjection v‖ ≤ paramSpan hs lam c v := by
  let V := relSubspace lam c
  let S_sph : Set (EuclideanSpace ℝ (Fin (r + 1))) :=
    (Vᗮ : Set (EuclideanSpace ℝ (Fin (r + 1)))) ∩ Metric.sphere 0 1
  by_cases hne : S_sph.Nonempty
  · have hcomp : IsCompact S_sph :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1).inter_left
        (Submodule.closed_of_finiteDimensional Vᗮ)
    rcases hcomp.exists_isMinOn hne (paramSpan_continuous hs lam c).continuousOn with
      ⟨v0, hv0_mem, hv0_min⟩
    have hv0_not_V : v0 ∉ V := by
      intro hv0V
      have hv0_perp : v0 ∈ Vᗮ := hv0_mem.1
      have hinner : inner ℝ v0 v0 = 0 := hv0_perp v0 hv0V
      have hzero : v0 = 0 := inner_self_eq_zero.mp hinner
      have hnorm : ‖v0‖ = 1 := by simpa [Metric.mem_sphere] using hv0_mem.2
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hη_pos : 0 < paramSpan hs lam c v0 := paramSpan_pos_of_not_mem hs lam c hv0_not_V
    refine ⟨paramSpan hs lam c v0, hη_pos, fun v => ?_⟩
    let v_par : EuclideanSpace ℝ (Fin (r + 1)) := V.starProjection v
    let v_perp : EuclideanSpace ℝ (Fin (r + 1)) := (Vᗮ).starProjection v
    have hv_decomp : v = v_perp + v_par := by
      have h := Submodule.starProjection_add_starProjection_orthogonal (K := V) v
      exact (add_comm (V.starProjection v) ((Vᗮ).starProjection v) ▸ h).symm
    have hspan_eq : paramSpan hs lam c v = paramSpan hs lam c v_perp := by
      rw [hv_decomp]
      exact paramSpan_add_rel hs lam c v_perp v_par (Submodule.starProjection_apply_mem V v)
    rw [hspan_eq]
    by_cases hzp : ‖v_perp‖ = 0
    · change paramSpan hs lam c v0 * ‖v_perp‖ ≤ paramSpan hs lam c v_perp
      rw [hzp, mul_zero]
      have hnorm0 : v_perp = 0 := norm_eq_zero.mp hzp
      rw [hnorm0]
      have h0 : ∀ i : Fin s, paramEval lam c 0 i = 0 := fun i => by unfold paramEval; simp
      let hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
      change 0 ≤ Finset.univ.sup' hne_s (paramEval lam c 0) - Finset.univ.inf' hne_s (paramEval lam c 0)
      have hsup0 : Finset.univ.sup' hne_s (paramEval lam c 0) = 0 := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]; intro i _; rw [h0 i]
        · rw [← h0 ⟨0, hs⟩]; exact Finset.le_sup' _ (Finset.mem_univ _)
      have hinf0 : Finset.univ.inf' hne_s (paramEval lam c 0) = 0 := by
        apply le_antisymm
        · rw [← h0 ⟨0, hs⟩]; exact Finset.inf'_le _ (Finset.mem_univ _)
        · rw [Finset.le_inf'_iff]; intro i _; rw [h0 i]
      linarith
    · have hnorm_pos : 0 < ‖v_perp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzp)
      let unit_v : EuclideanSpace ℝ (Fin (r + 1)) := (‖v_perp‖⁻¹) • v_perp
      have hunit_mem : unit_v ∈ S_sph := by
        refine ⟨(Vᗮ).smul_mem _ (Submodule.starProjection_apply_mem (Vᗮ) v), ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
      have hmin : paramSpan hs lam c v0 ≤ paramSpan hs lam c unit_v := hv0_min hunit_mem
      have hscale : paramSpan hs lam c v_perp = ‖v_perp‖ * paramSpan hs lam c unit_v := by
        have h1 : v_perp = ‖v_perp‖ • unit_v := by
          simp [unit_v, smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm_pos)]
        conv_lhs => rw [h1]
        exact paramSpan_smul_nonneg hs lam c (le_of_lt hnorm_pos) unit_v
      change paramSpan hs lam c v0 * ‖v_perp‖ ≤ paramSpan hs lam c v_perp
      rw [hscale]
      nlinarith
  · -- V^perp = {0}, so projection onto V^perp is always 0.
    refine ⟨1, zero_lt_one, fun v => ?_⟩
    have hperp_zero : (Vᗮ).starProjection v = 0 := by
      by_contra hnz
      have hpos : 0 < ‖(Vᗮ).starProjection v‖ := norm_pos_iff.mpr hnz
      apply hne
      refine ⟨(‖(Vᗮ).starProjection v‖⁻¹) • ((Vᗮ).starProjection v), ?_, ?_⟩
      · exact (Vᗮ).smul_mem _ (Submodule.starProjection_apply_mem (Vᗮ) v)
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
    change 1 * ‖(Vᗮ).starProjection v‖ ≤ paramSpan hs lam c v
    rw [hperp_zero, norm_zero, mul_zero]
    let hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    unfold paramSpan
    have hle : Finset.univ.inf' hne_s (paramEval lam c v) ≤
        Finset.univ.sup' hne_s (paramEval lam c v) :=
      le_trans (Finset.inf'_le _ (Finset.mem_univ (⟨0, hs⟩ : Fin s)))
        (Finset.le_sup' _ (Finset.mem_univ (⟨0, hs⟩ : Fin s)))
    linarith

/-! ### 3. Discrete Coset Finiteness for Rational Subspaces -/

/-- Theorem 3 (Discrete Coset Finiteness):
    If B is an integer matrix and every z in a set S subset Z^n has |B z|_inf <= C,
    then the image B(S) subset Z^t is finite. -/
theorem discrete_coset_finiteness {t n : ℕ} (B : Matrix (Fin t) (Fin n) ℤ) (C : ℝ) :
    Set.Finite { w : Fin t → ℤ | ∃ z : Fin n → ℤ, B.mulVec z = w ∧ ∀ i : Fin t, |(w i : ℝ)| ≤ C } := by
  let M : ℤ := ⌈max C 0⌉
  have hsub : { w : Fin t → ℤ | ∃ z : Fin n → ℤ, B.mulVec z = w ∧ ∀ i : Fin t, |(w i : ℝ)| ≤ C } ⊆
      Set.pi Set.univ (fun _ : Fin t => Set.Icc (-M) M) := by
    intro w ⟨_, _, hbound⟩ i _
    have hi := hbound i
    have hC : C ≤ (M : ℝ) := le_trans (le_max_left C 0) (Int.le_ceil _)
    have h1 : -(M : ℝ) ≤ (w i : ℝ) := by linarith [(abs_le.mp hi).1]
    have h2 : (w i : ℝ) ≤ (M : ℝ) := by linarith [(abs_le.mp hi).2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  exact (Set.Finite.pi (fun _ => Set.finite_Icc (-M) M)).subset hsub

/-! ### 4. Step 5: Existence of Common Kernel Direction w in W_1 cap Z^r \ {0} -/

/-- Rational linear algebra helper: if a system of integer vectors u_i in Z^r (i in I)
    admits a nonzero real orthogonal vector theta in R^r \ {0}, then it admits a
    nonzero integer orthogonal vector w in Z^r \ {0}. -/
theorem exists_int_kernel_of_real_kernel {r : ℕ} {ι : Type*} (I : Finset ι) (u : ι → IntPt r)
    (θ : RealPt r) (hθ : θ ≠ 0) (horth : ∀ i ∈ I, dotIR (u i) θ = 0) :
    ∃ w : IntPt r, w ≠ 0 ∧ ∀ i ∈ I, dotI (u i) w = 0 := by
  classical
  -- Consider the Q-linear map L : (Fin r -> Q) -> (I -> Q) given by dot products with u_i.
  -- Its base change to R has nontrivial kernel (containing theta), so its Q-rank < r,
  -- hence its Q-kernel is nontrivial; clearing denominators yields w in Z^r \ {0}.
  let A_Q : Matrix I (Fin r) ℚ := fun i j => (u i.1 j : ℚ)
  let A_R : Matrix I (Fin r) ℝ := fun i j => (u i.1 j : ℝ)
  have hkerR : ∃ v : Fin r → ℝ, v ≠ 0 ∧ A_R.mulVec v = 0 := by
    refine ⟨θ, hθ, ?_⟩
    funext ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A_R]
    exact horth i hi
  -- A nonzero real kernel vector forces a nonzero rational kernel vector.
  -- If ker(A_Q.mulVecLin) = ⊥, then A_Q.mulVecLin is injective over Q,
  -- so there is a left inverse matrix B_Q : Matrix (Fin r) I Q with B_Q * A_Q = 1,
  -- whose cast to R gives B_R * A_R = 1, contradicting A_R * θ = 0 with θ ≠ 0.
  have hkerQ : ∃ q : Fin r → ℚ, q ≠ 0 ∧ A_Q.mulVec q = 0 := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective A_Q.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      by_contra hxz
      exact hno x hxz hx
    -- Injective linear map between finite-dimensional Q-vector spaces has a left inverse.
    rcases A_Q.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj) with
      ⟨g, hg⟩
    let B_Q : Matrix (Fin r) I ℚ := LinearMap.toMatrix' g
    have hBA_Q : B_Q * A_Q = 1 := by
      have h1 := congrArg LinearMap.toMatrix' hg
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at h1
      have hAQ : LinearMap.toMatrix' A_Q.mulVecLin = A_Q := by
        ext i j; simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hAQ] at h1
      exact h1
    let B_R : Matrix (Fin r) I ℝ := B_Q.map (algebraMap ℚ ℝ)
    have hAR_map : A_R = A_Q.map (algebraMap ℚ ℝ) := by
      ext i j; change (u i.1 j : ℝ) = (algebraMap ℚ ℝ) (u i.1 j : ℚ); simp
    have hBA_R : B_R * A_R = 1 := by
      rw [hAR_map, ← Matrix.map_mul, hBA_Q, Matrix.map_one (algebraMap ℚ ℝ) (map_zero _) (map_one _)]
    have hAR_θ : A_R.mulVec θ = 0 := by
      funext ⟨i, hi⟩; simp [Matrix.mulVec, dotProduct, A_R]; exact horth i hi
    have hθ0 : θ = 0 := by
      calc
        θ = (1 : Matrix (Fin r) (Fin r) ℝ).mulVec θ := (Matrix.one_mulVec θ).symm
        _ = (B_R * A_R).mulVec θ := by rw [hBA_R]
        _ = B_R.mulVec (A_R.mulVec θ) := (Matrix.mulVec_mulVec θ B_R A_R).symm
        _ = B_R.mulVec 0 := by rw [hAR_θ]
        _ = 0 := Matrix.mulVec_zero _
    exact hθ hθ0
  rcases hkerQ with ⟨q, hq_ne, hq_ker⟩
  let D : ℤ := ∏ j : Fin r, ((q j).den : ℤ)
  have hD_pos : 0 < D := by
    apply Finset.prod_pos
    intro j _
    exact_mod_cast (q j).pos
  let w : IntPt r := fun j => (D / ((q j).den : ℤ)) * (q j).num
  have hw_coe : ∀ j : Fin r, (w j : ℚ) = (D : ℚ) * q j := by
    intro j
    have hdvd : ((q j).den : ℤ) ∣ D :=
      Finset.dvd_prod_of_mem (fun k => ((q k).den : ℤ)) (Finset.mem_univ j)
    have hden_ne : ((q j).den : ℚ) ≠ 0 := by exact_mod_cast (q j).den_nz
    have hmul : ((D / ((q j).den : ℤ) : ℤ) : ℚ) * ((q j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Int.ediv_mul_cancel hdvd
    calc
      (w j : ℚ) = ((D / ((q j).den : ℤ) : ℤ) : ℚ) * ((q j).num : ℚ) := by push_cast [w]; rfl
      _ = (((D / ((q j).den : ℤ) : ℤ) : ℚ) * ((q j).den : ℚ)) * ((q j).num / (q j).den : ℚ) := by
            field_simp [hden_ne]
      _ = (D : ℚ) * q j := by rw [hmul, Rat.num_div_den]
  refine ⟨w, ?_, ?_⟩
  · intro hw0
    apply hq_ne
    funext j
    have hj : (w j : ℚ) = 0 := by simp [hw0]
    rw [hw_coe j] at hj
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hD_pos
    exact (mul_eq_zero.mp hj).resolve_left hD_ne
  · intro i hi
    have hQ : (dotI (u i) w : ℚ) = 0 := by
      unfold dotI
      push_cast
      calc
        ∑ j : Fin r, (u i j : ℚ) * (w j : ℚ)
          = ∑ j : Fin r, (u i j : ℚ) * ((D : ℚ) * q j) := by
              apply Finset.sum_congr rfl; intro j _; rw [hw_coe j]
        _ = (D : ℚ) * ∑ j : Fin r, (u i j : ℚ) * q j := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = (D : ℚ) * (A_Q.mulVec q ⟨i, hi⟩) := rfl
        _ = 0 := by rw [hq_ker]; simp
    exact_mod_cast hQ

/-- Theorem 4 (Step 5: Common Kernel Existence from Unbounded Flatness Sequence):
    If an infinite sequence y_n in Z^r with ||y_n|| -> infinity satisfies
    m_{i,n} * h_i * u_i · (y_n - a_i) = s_i - q_i · y_n with |m_{i,n}| -> infinity
    for every i in I, then there exists w in Z^r \ {0} orthogonal to all u_i (i in I). -/
theorem step5_common_kernel_exists {r : ℕ} {ι : Type*} (I : Finset ι)
    (u : ι → IntPt r) (a : ι → RealPt r) (h : ι → ℤ) (hh : ∀ i ∈ I, h i ≠ 0)
    (q : ι → IntPt r) (s : ι → ℤ)
    (y : ℕ → IntPt r) (m : ι → ℕ → ℤ)
    (hy_norm : Filter.Tendsto (fun n => ‖(WithLp.equiv 2 (Fin r → ℝ)).symm (coePt (y n))‖)
      Filter.atTop Filter.atTop)
    (hm_inf : ∀ i ∈ I, Filter.Tendsto (fun n => |(m i n : ℝ)|) Filter.atTop Filter.atTop)
    (heq : ∀ i ∈ I, ∀ n : ℕ,
      (m i n : ℝ) * (h i : ℝ) * dotIR (u i) (fun j => (y n j : ℝ) - a i j) =
        (s i : ℝ) - dotIR (q i) (coePt (y n))) :
    ∃ w : IntPt r, w ≠ 0 ∧ ∀ i ∈ I, dotI (u i) w = 0 := by
  let ynE : ℕ → EuclideanSpace ℝ (Fin r) := fun n =>
    (WithLp.equiv 2 (Fin r → ℝ)).symm (coePt (y n))
  -- Eventually ||ynE n|| >= 1
  have hev_pos : ∀ᶠ n in Filter.atTop, 1 ≤ ‖ynE n‖ :=
    hy_norm.eventually (Filter.eventually_ge_atTop 1)
  rcases Filter.eventually_atTop.mp hev_pos with ⟨N0, hN0⟩
  let unitSeq : ℕ → EuclideanSpace ℝ (Fin r) := fun k =>
    (‖ynE (k + N0)‖⁻¹) • ynE (k + N0)
  have hunit_mem : ∀ k, unitSeq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := by
    intro k
    have hpos : 0 < ‖ynE (k + N0)‖ := lt_of_lt_of_le zero_lt_one (hN0 (k + N0) (Nat.le_add_left N0 k))
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) := isCompact_sphere 0 1
  rcases hcomp.tendsto_subseq hunit_mem with ⟨θ, hθ_sph, φ, hφ_mono, hφ_lim⟩
  have hθ_ne : (fun j => θ j) ≠ 0 := by
    intro h0
    have hnorm : ‖θ‖ = 1 := by simpa [Metric.mem_sphere] using hθ_sph
    have hθ0 : θ = 0 := by ext j; exact congrFun h0 j
    rw [hθ0, norm_zero] at hnorm
    norm_num at hnorm
  apply exists_int_kernel_of_real_kernel I u (fun j => θ j) hθ_ne
  intro i hi
  -- Show dotIR (u i) (unitSeq (φ k)) -> dotIR (u i) θ and also -> 0.
  have hdot_cont : Continuous (fun v : EuclideanSpace ℝ (Fin r) => dotIR (u i) (fun j => v j)) := by
    unfold dotIR
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (PiLp.continuous_apply 2 _ j)
  have hlim1 : Filter.Tendsto (fun k => dotIR (u i) (fun j => unitSeq (φ k) j))
      Filter.atTop (nhds (dotIR (u i) (fun j => θ j))) :=
    (hdot_cont.tendsto θ).comp hφ_lim
  -- Bound |dotIR (u i) (unitSeq (φ k))| -> 0 from heq.
  let idx : ℕ → ℕ := fun k => φ k + N0
  have hidx_top : Filter.Tendsto idx Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [(Filter.tendsto_atTop.mp hφ_mono.tendsto_atTop) b] with k hk
    exact le_trans hk (Nat.le_add_right _ _)
  have hyn_top : Filter.Tendsto (fun k => ‖ynE (idx k)‖) Filter.atTop Filter.atTop :=
    hy_norm.comp hidx_top
  have hm_top : Filter.Tendsto (fun k => |(m i (idx k) : ℝ)|) Filter.atTop Filter.atTop :=
    (hm_inf i hi).comp hidx_top
  let Cq : ℝ := ∑ j : Fin r, |(q i j : ℝ)|
  let Ca : ℝ := |dotIR (u i) (a i)|
  have hbound : ∀ k, |(m i (idx k) : ℝ)| ≥ 1 →
      |dotIR (u i) (fun j => unitSeq (φ k) j)| ≤
        Ca / ‖ynE (idx k)‖ + (|(s i : ℝ)| / ‖ynE (idx k)‖ + Cq) / (|(m i (idx k) : ℝ)| * |(h i : ℝ)|) := by
    intro k hm1
    have hyn_pos : 0 < ‖ynE (idx k)‖ :=
      lt_of_lt_of_le zero_lt_one (hN0 (idx k) (Nat.le_add_left N0 (φ k)))
    have hhi_pos : 0 < |(h i : ℝ)| := abs_pos.mpr (by exact_mod_cast hh i hi)
    have hmh_pos : 0 < |(m i (idx k) : ℝ)| * |(h i : ℝ)| := mul_pos (by linarith) hhi_pos
    have hmh_ne : (m i (idx k) : ℝ) * (h i : ℝ) ≠ 0 := by
      intro hz; have := congrArg abs hz; rw [abs_mul, abs_zero] at this; linarith
    have heqk := heq i hi (idx k)
    have hsplit : dotIR (u i) (fun j => (y (idx k) j : ℝ) - a i j) =
        dotIR (u i) (coePt (y (idx k))) - dotIR (u i) (a i) := by
      unfold dotIR coePt; simp [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit] at heqk
    have hunit_dot : dotIR (u i) (fun j => unitSeq (φ k) j) =
        dotIR (u i) (coePt (y (idx k))) / ‖ynE (idx k)‖ := by
      unfold dotIR unitSeq
      simp only [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      change (u i j : ℝ) * (‖ynE (idx k)‖⁻¹ * (y (idx k) j : ℝ)) =
        ‖ynE (idx k)‖⁻¹ * ((u i j : ℝ) * (y (idx k) j : ℝ))
      ring
    have hsolve : dotIR (u i) (coePt (y (idx k))) =
        dotIR (u i) (a i) + ((s i : ℝ) - dotIR (q i) (coePt (y (idx k)))) /
          ((m i (idx k) : ℝ) * (h i : ℝ)) := by
      have h1 : (dotIR (u i) (coePt (y (idx k))) - dotIR (u i) (a i)) *
          ((m i (idx k) : ℝ) * (h i : ℝ)) =
          (s i : ℝ) - dotIR (q i) (coePt (y (idx k))) := by linarith [heqk]
      have h2 : dotIR (u i) (coePt (y (idx k))) - dotIR (u i) (a i) =
          ((s i : ℝ) - dotIR (q i) (coePt (y (idx k)))) /
            ((m i (idx k) : ℝ) * (h i : ℝ)) := eq_div_of_mul_eq hmh_ne h1
      linarith
    rw [hunit_dot, hsolve, add_div]
    have hq_le : |dotIR (q i) (coePt (y (idx k)))| ≤ Cq * ‖ynE (idx k)‖ := by
      unfold dotIR coePt
      calc
        |∑ j : Fin r, (q i j : ℝ) * (y (idx k) j : ℝ)|
          ≤ ∑ j : Fin r, |(q i j : ℝ) * (y (idx k) j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin r, |(q i j : ℝ)| * |(y (idx k) j : ℝ)| := by
              apply Finset.sum_congr rfl; intro j _; exact abs_mul _ _
        _ ≤ ∑ j : Fin r, |(q i j : ℝ)| * ‖ynE (idx k)‖ := by
              apply Finset.sum_le_sum; intro j _
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              have hcoord : ‖ynE (idx k) j‖ ≤ ‖ynE (idx k)‖ := PiLp.norm_apply_le _ j
              simpa [ynE, coePt, Real.norm_eq_abs] using hcoord
        _ = Cq * ‖ynE (idx k)‖ := (Finset.sum_mul _ _ _).symm
    calc
      |dotIR (u i) (a i) / ‖ynE (idx k)‖ +
          ((s i : ℝ) - dotIR (q i) (coePt (y (idx k)))) / ((m i (idx k) : ℝ) * (h i : ℝ)) /
            ‖ynE (idx k)‖|
        ≤ |dotIR (u i) (a i) / ‖ynE (idx k)‖| +
          |((s i : ℝ) - dotIR (q i) (coePt (y (idx k)))) / ((m i (idx k) : ℝ) * (h i : ℝ)) /
            ‖ynE (idx k)‖| := abs_add_le _ _
      _ = Ca / ‖ynE (idx k)‖ +
          |(s i : ℝ) - dotIR (q i) (coePt (y (idx k)))| /
            (|(m i (idx k) : ℝ)| * |(h i : ℝ)| * ‖ynE (idx k)‖) := by
          rw [abs_div, abs_div, abs_div, abs_mul, abs_of_pos hyn_pos, div_div]
      _ ≤ Ca / ‖ynE (idx k)‖ +
          (|(s i : ℝ)| + Cq * ‖ynE (idx k)‖) /
            (|(m i (idx k) : ℝ)| * |(h i : ℝ)| * ‖ynE (idx k)‖) := by
          gcongr
          calc
            |(s i : ℝ) - dotIR (q i) (coePt (y (idx k)))|
              ≤ |(s i : ℝ)| + |dotIR (q i) (coePt (y (idx k)))| := abs_sub _ _
            _ ≤ |(s i : ℝ)| + Cq * ‖ynE (idx k)‖ := by linarith
      _ = Ca / ‖ynE (idx k)‖ +
          (|(s i : ℝ)| / ‖ynE (idx k)‖ + Cq) / (|(m i (idx k) : ℝ)| * |(h i : ℝ)|) := by
          congr 1
          field_simp [ne_of_gt hyn_pos, ne_of_gt hmh_pos]
  have hlim_rhs : Filter.Tendsto (fun k =>
      Ca / ‖ynE (idx k)‖ + (|(s i : ℝ)| / ‖ynE (idx k)‖ + Cq) / (|(m i (idx k) : ℝ)| * |(h i : ℝ)|))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k => Ca / ‖ynE (idx k)‖) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hyn_top
    have h2a : Filter.Tendsto (fun k => |(s i : ℝ)| / ‖ynE (idx k)‖ + Cq) Filter.atTop (nhds (0 + Cq)) :=
      (tendsto_const_nhds.div_atTop hyn_top).add tendsto_const_nhds
    have hhi_pos : 0 < |(h i : ℝ)| := abs_pos.mpr (by exact_mod_cast hh i hi)
    have h2b : Filter.Tendsto (fun k => |(m i (idx k) : ℝ)| * |(h i : ℝ)|) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const hhi_pos hm_top
    have h2 : Filter.Tendsto (fun k => (|(s i : ℝ)| / ‖ynE (idx k)‖ + Cq) / (|(m i (idx k) : ℝ)| * |(h i : ℝ)|))
        Filter.atTop (nhds 0) :=
      h2a.div_atTop h2b
    simpa using h1.add h2
  have hlim0 : Filter.Tendsto (fun k => |dotIR (u i) (fun j => unitSeq (φ k) j)|) Filter.atTop (nhds 0) := by
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
    · filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop 1)] with k hk
      exact hbound k hk
    · exact hlim_rhs
  have hlim_abs := hlim1.abs
  have habs0 : |dotIR (u i) (fun j => θ j)| = 0 := tendsto_nhds_unique hlim_abs hlim0
  exact abs_eq_zero.mp habs0

/-! ### 5. Step 7: Universal Arithmetic-Line Closure Theorem (All Dimensions d = r + m) -/

/-- Split an integer point in Z^(r + m) into (x' in Z^r, x'' in Z^m). -/
def splitL {r m : ℕ} (x : IntPt (r + m)) : IntPt r := fun i => x (Fin.castAdd m i)
def splitR {r m : ℕ} (x : IntPt (r + m)) : IntPt m := fun j => x (Fin.natAdd r j)
def joinI {r m : ℕ} (x' : IntPt r) (x'' : IntPt m) : IntPt (r + m) := Fin.addCases x' x''

lemma splitL_joinI {r m : ℕ} (x' : IntPt r) (x'' : IntPt m) : splitL (joinI x' x'') = x' := by
  funext i; simp [splitL, joinI]

lemma splitR_joinI {r m : ℕ} (x' : IntPt r) (x'' : IntPt m) : splitR (joinI x' x'') = x'' := by
  funext j; simp [splitR, joinI]

lemma joinI_split {r m : ℕ} (x : IntPt (r + m)) : joinI (splitL x) (splitR x) = x := by
  funext k
  refine Fin.addCases (fun i => by simp [joinI, splitL]) (fun j => by simp [joinI, splitR]) k

/-- Algebraic slice certificate at a fixed projection value z'' in Z^m relative to p0 and w.
    Covers all three exhaustive cases of Theorem A:
    1. Pure translate (constant lambda_0 in Q with denominator dividing M_slice),
    2. Perpendicular non-translate (b in U cap Z^r with b · w = 0 and D * b · (p0 - a) = Delta != 0),
    3. Rank >= 2 non-perpendicular non-translate (b1, b2 in U cap Z^r with 2x2 minor Delta != 0). -/
structure SliceLineCert {r m : ℕ} (X : Finset (IntPt (r + m))) (p0 w : IntPt r) (z'' : IntPt m) where
  M_slice : ℕ
  M_pos : 0 < M_slice
  /-- Any integer point z = (z', z'') in conv(X union {(p0 + k*M*w, 0)}) with weight lam
      has M_slice * lam in Z (when M_slice divides M), and satisfies the vanishing / recovery rules. -/
  lam_mul_int : ∀ (M : ℕ) (k : ℤ) (z' : IntPt r) (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
    (M_slice : ℤ) ∣ (M : ℤ) →
    0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
    (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
    (∀ i : Fin r, w0 * ((p0 i + k * ((M : ℤ) * w i) : ℤ) : ℝ) +
      ∑ x ∈ X, wt x * (splitL x i : ℝ) = (z' i : ℝ)) →
    ∃ n : ℤ, (M : ℝ) * w0 = (n : ℝ)
  zero_on_X : ∀ (z' : IntPt r) (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
    joinI z' z'' ∈ X →
    0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
    (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
    (∀ i : Fin r, w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ) = (z' i : ℝ)) →
    w0 = 0
  one_on_p0 : z'' = 0 → ∀ (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
    0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
    (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = 0) →
    (∀ i : Fin r, w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ) = (p0 i : ℝ)) →
    w0 = 1
  line_disjoint_X : z'' = 0 → ∀ (M : ℕ) (k : ℤ),
    joinI (fun i => p0 i + k * ((M : ℤ) * w i)) 0 ∉ X

/-- Construct a SliceLineCert for Case 1 (Pure Translate: w0 = lam0 constant on Lambda(z'')). -/
def mkPureTranslateCert {r m : ℕ} (X : Finset (IntPt (r + m))) (p0 w : IntPt r) (z'' : IntPt m)
    (lam0 : ℚ)
    (hconst : ∀ (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
      0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
      (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
      w0 = (lam0 : ℝ)) :
    SliceLineCert X p0 w z'' where
  M_slice := lam0.den
  M_pos := lam0.pos
  lam_mul_int := by
    intro M _ _ w0 wt hdvd hw0 hwt hsum hproj _
    have hlam := hconst w0 wt hw0 hwt hsum hproj
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q * lam0.num, ?_⟩
    rw [hlam]
    have hqR : (M : ℝ) = (lam0.den : ℝ) * (q : ℝ) := by exact_mod_cast hq
    have hden_ne : (lam0.den : ℝ) ≠ 0 := by exact_mod_cast lam0.den_nz
    have hrat : (lam0 : ℝ) = (lam0.num : ℝ) / (lam0.den : ℝ) := by
      rw [Rat.cast_def]
    rw [hqR, hrat]
    push_cast
    field_simp [hden_ne]
  zero_on_X := by
    intro z' w0 wt hmem hw0 hwt hsum hproj _
    -- Weight 1 on joinI z' z'' in X gives w0' = 0 in Lambda(z''), hence lam0 = 0.
    classical
    let wt0 : IntPt (r + m) → ℝ := fun x => if x = joinI z' z'' then 1 else 0
    have h0 : (0 : ℝ) = (lam0 : ℝ) := by
      apply hconst 0 wt0 (le_refl 0)
      · intro x _; dsimp only [wt0]; split_ifs <;> norm_num
      · simp [wt0, hmem]
      · intro j
        have : ∀ x ∈ X, wt0 x * (splitR x j : ℝ) =
            if x = joinI z' z'' then (splitR x j : ℝ) else 0 := by
          intro x _; dsimp only [wt0]; split_ifs <;> ring
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp [hmem, splitR_joinI]
    rw [hconst w0 wt hw0 hwt hsum hproj, ← h0]
  one_on_p0 := by
    intro hz0 w0 wt hw0 hwt hsum hproj _
    have h1 : (1 : ℝ) = (lam0 : ℝ) := by
      apply hconst 1 (fun _ => 0) (by norm_num) (fun _ _ => le_refl 0) (by simp)
      intro j; simp [hz0]
    rw [hconst w0 wt hw0 hwt hsum (by simpa [hz0] using hproj), ← h1]
  line_disjoint_X := by
    intro hz0 M k hmem
    classical
    let yk : IntPt (r + m) := joinI (fun i => p0 i + k * ((M : ℤ) * w i)) 0
    have hyk_mem : yk ∈ X := hmem
    let wt0 : IntPt (r + m) → ℝ := fun x => if x = yk then 1 else 0
    have h0 : (0 : ℝ) = (lam0 : ℝ) := by
      apply hconst 0 wt0 (le_refl 0)
      · intro x _; dsimp only [wt0]; split_ifs <;> norm_num
      · simp [wt0, hyk_mem]
      · intro j
        have : ∀ x ∈ X, wt0 x * (splitR x j : ℝ) = if x = yk then (splitR x j : ℝ) else 0 := by
          intro x _; dsimp only [wt0]; split_ifs <;> ring
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp [hyk_mem, yk, splitR_joinI, hz0]
    have h1 : (1 : ℝ) = (lam0 : ℝ) := by
      apply hconst 1 (fun _ => 0) (by norm_num) (fun _ _ => le_refl 0) (by simp)
      intro j; simp [hz0]
    linarith

/-- Construct a SliceLineCert for Case 2 (Perpendicular Non-Translate: b · w = 0, b · (p0 - a) != 0). -/
noncomputable def mkPerpSliceCert {r m : ℕ} (X : Finset (IntPt (r + m))) (p0 w : IntPt r) (z'' : IntPt m)
    (b : IntPt r) (a : RatPt r) (γ : ℚ) (D : ℕ) (_hD_pos : 0 < D)
    (hbw : dotI b w = 0)
    (hrel : ∀ (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
      0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
      (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
      ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) + w0 * (∑ i : Fin r, (b i : ℝ) * (a i : ℝ)) = (γ : ℝ))
    (hγ_int : ∃ γI : ℤ, (D : ℝ) * (γ : ℝ) = (γI : ℝ))
    (hΔ_int : ∃ Δ : ℤ, Δ ≠ 0 ∧
      (D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = (Δ : ℝ))
    (hγ0 : z'' = 0 → (γ : ℝ) = ∑ i : Fin r, (b i : ℝ) * (a i : ℝ)) :
    SliceLineCert X p0 w z'' where
  M_slice := (Classical.choose hΔ_int).natAbs
  M_pos := Int.natAbs_pos.mpr (Classical.choose_spec hΔ_int).1
  lam_mul_int := by
    intro M k z' w0 wt hdvd hw0 hwt hsum hproj hcoord
    let Δ : ℤ := Classical.choose hΔ_int
    have hΔ_spec := Classical.choose_spec hΔ_int
    rcases hγ_int with ⟨γI, hγI⟩
    have hdot_z : (dotI b z' : ℝ) =
        w0 * (dotI b p0 : ℝ) + w0 * (k : ℝ) * (M : ℝ) * (dotI b w : ℝ) +
        ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
      have h1 : (dotI b z' : ℝ) = ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ) := by
        unfold dotI; push_cast; rfl
      rw [h1]
      calc
        ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ)
          = ∑ i : Fin r, (b i : ℝ) * (w0 * ((p0 i + k * ((M : ℤ) * w i) : ℤ) : ℝ) +
              ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
              apply Finset.sum_congr rfl; intro i _; rw [hcoord i]
        _ = (∑ i : Fin r, (b i : ℝ) * (w0 * ((p0 i : ℝ) + (k : ℝ) * ((M : ℝ) * (w i : ℝ))))) +
            (∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
              simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add, Finset.sum_add_distrib]
        _ = w0 * (∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)) +
            w0 * (k : ℝ) * (M : ℝ) * (∑ i : Fin r, (b i : ℝ) * (w i : ℝ)) +
            ∑ x ∈ X, wt x * (∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ)) := by
              congr 1
              · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro i _; ring
              · calc
                  ∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)
                    = ∑ i : Fin r, ∑ x ∈ X, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := by
                        apply Finset.sum_congr rfl; intro i _
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
                  _ = ∑ x ∈ X, ∑ i : Fin r, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := Finset.sum_comm
                  _ = ∑ x ∈ X, wt x * ∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ) := by
                        apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
        _ = w0 * (dotI b p0 : ℝ) + w0 * (k : ℝ) * (M : ℝ) * (dotI b w : ℝ) +
            ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
              unfold dotI; push_cast; rfl
    rw [hbw, Int.cast_zero, mul_zero, add_zero] at hdot_z
    have hrel_eq := hrel w0 wt hw0 hwt hsum hproj
    have hdiff : (dotI b z' : ℝ) - (γ : ℝ) =
        w0 * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) := by
      have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
        unfold dotI; push_cast; rfl
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]; linarith
    have hmulD : ((D : ℤ) * dotI b z' - γI : ℤ) = w0 * (Δ : ℝ) := by
      push_cast
      calc
        (D : ℝ) * (dotI b z' : ℝ) - (γI : ℝ)
          = (D : ℝ) * ((dotI b z' : ℝ) - (γ : ℝ)) := by rw [← hγI]; ring
        _ = w0 * ((D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)))) := by
              rw [hdiff]; ring
        _ = w0 * (Δ : ℝ) := by rw [hΔ_spec.2]
    have hdvd_Δ : Δ ∣ (M : ℤ) := Int.natAbs_dvd.mp hdvd
    rcases hdvd_Δ with ⟨q, hq⟩
    refine ⟨q * ((D : ℤ) * dotI b z' - γI), ?_⟩
    have hqR : (M : ℝ) = (Δ : ℝ) * (q : ℝ) := by exact_mod_cast hq
    push_cast
    rw [hqR]
    have hmulD' : ((D : ℝ) * (dotI b z' : ℝ) - (γI : ℝ)) = w0 * (Δ : ℝ) := by
      push_cast at hmulD; exact hmulD
    rw [hmulD']; ring
  zero_on_X := by
    intro z' w0 wt hmem hw0 hwt hsum hproj hcoord
    classical
    let wt0 : IntPt (r + m) → ℝ := fun x => if x = joinI z' z'' then 1 else 0
    have hbz' : (dotI b z' : ℝ) = (γ : ℝ) := by
      have h := hrel 0 wt0 (le_refl 0) (fun x _ => by dsimp [wt0]; split_ifs <;> norm_num)
        (by simp [wt0, hmem]) (fun j => by
          have : ∀ x ∈ X, wt0 x * (splitR x j : ℝ) =
              if x = joinI z' z'' then (splitR x j : ℝ) else 0 := by
            intro x _; dsimp [wt0]; split_ifs <;> ring
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
          simp [hmem, splitR_joinI])
      simp only [zero_mul, add_zero] at h
      have hsum' : ∑ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) = (dotI b z' : ℝ) := by
        have : ∀ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) =
            if x = joinI z' z'' then (dotI b (splitL x) : ℝ) else 0 := by
          intro x _; dsimp [wt0]; split_ifs <;> ring
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp [hmem, splitL_joinI]
      linarith
    have hdot_z : (dotI b z' : ℝ) =
        w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
      have h1 : (dotI b z' : ℝ) = ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ) := by
        unfold dotI; push_cast; rfl
      rw [h1]
      calc
        ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ)
          = ∑ i : Fin r, (b i : ℝ) * (w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
              apply Finset.sum_congr rfl; intro i _; rw [hcoord i]
        _ = w0 * (∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)) +
            ∑ x ∈ X, wt x * (∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ)) := by
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
              · calc
                  ∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)
                    = ∑ i : Fin r, ∑ x ∈ X, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := by
                        apply Finset.sum_congr rfl; intro i _
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
                  _ = ∑ x ∈ X, ∑ i : Fin r, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := Finset.sum_comm
                  _ = ∑ x ∈ X, wt x * ∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ) := by
                        apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
        _ = w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
              unfold dotI; push_cast; rfl
    have hrel_eq := hrel w0 wt hw0 hwt hsum hproj
    have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
      unfold dotI; push_cast; rfl
    have hzero_prod : w0 * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = 0 := by
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]; linarith
    have hne_sum : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) ≠ 0 := by
      intro hz
      have hΔ : (D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
          ((Classical.choose hΔ_int : ℤ) : ℝ) := (Classical.choose_spec hΔ_int).2
      have hΔ0 : ((Classical.choose hΔ_int : ℤ) : ℝ) = 0 := by rw [← hΔ, hz, mul_zero]
      exact (Classical.choose_spec hΔ_int).1 (by exact_mod_cast hΔ0)
    exact (mul_eq_zero.mp hzero_prod).resolve_right hne_sum
  one_on_p0 := by
    intro hz0 w0 wt hw0 hwt hsum hproj hcoord
    have hdot_p0 : (dotI b p0 : ℝ) =
        w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
      have h1 : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
        unfold dotI; push_cast; rfl
      conv_lhs => rw [h1]
      calc
        ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)
          = ∑ i : Fin r, (b i : ℝ) * (w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
              apply Finset.sum_congr rfl; intro i _; rw [hcoord i]
        _ = w0 * (∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)) +
            ∑ x ∈ X, wt x * (∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ)) := by
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
              · calc
                  ∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)
                    = ∑ i : Fin r, ∑ x ∈ X, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := by
                        apply Finset.sum_congr rfl; intro i _
                        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
                  _ = ∑ x ∈ X, ∑ i : Fin r, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := Finset.sum_comm
                  _ = ∑ x ∈ X, wt x * ∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ) := by
                        apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
        _ = w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
              unfold dotI; push_cast; rfl
    have hrel_eq := hrel w0 wt hw0 hwt hsum (by simpa [hz0] using hproj)
    have hγ_eq := hγ0 hz0
    have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
      unfold dotI; push_cast; rfl
    have hprod : (1 - w0) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = 0 := by
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]; linarith
    have hne_sum : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) ≠ 0 := by
      intro hz
      have hΔ : (D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
          ((Classical.choose hΔ_int : ℤ) : ℝ) := (Classical.choose_spec hΔ_int).2
      have hΔ0 : ((Classical.choose hΔ_int : ℤ) : ℝ) = 0 := by rw [← hΔ, hz, mul_zero]
      exact (Classical.choose_spec hΔ_int).1 (by exact_mod_cast hΔ0)
    have h1w : 1 - w0 = 0 := (mul_eq_zero.mp hprod).resolve_right hne_sum
    linarith
  line_disjoint_X := by
    intro hz0 M k hmem
    classical
    let z' : IntPt r := fun i => p0 i + k * ((M : ℤ) * w i)
    let yk : IntPt (r + m) := joinI z' 0
    have hyk_mem : yk ∈ X := hmem
    let wt0 : IntPt (r + m) → ℝ := fun x => if x = yk then 1 else 0
    have hrel0 := hrel 0 wt0 (le_refl 0) (fun x _ => by dsimp [wt0]; split_ifs <;> norm_num)
      (by simp [wt0, hyk_mem]) (fun j => by
        have : ∀ x ∈ X, wt0 x * (splitR x j : ℝ) = if x = yk then (splitR x j : ℝ) else 0 := by
          intro x _; dsimp [wt0]; split_ifs <;> ring
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp [hyk_mem, yk, splitR_joinI, hz0])
    simp only [zero_mul, add_zero] at hrel0
    have hsum' : ∑ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) = (dotI b z' : ℝ) := by
      have : ∀ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) =
          if x = yk then (dotI b (splitL x) : ℝ) else 0 := by
        intro x _; dsimp [wt0]; split_ifs <;> ring
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [hyk_mem, yk, splitL_joinI]
    have hbz' : dotI b z' = dotI b p0 + k * (M : ℤ) * dotI b w := by
      unfold dotI z'
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hbw, mul_zero, add_zero] at hbz'
    have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
      unfold dotI; push_cast; rfl
    have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) = 0 := by
      have h1 : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      have hγ_eq := hγ0 hz0
      have hbz'R : (dotI b z' : ℝ) = (dotI b p0 : ℝ) := by exact_mod_cast hbz'
      linarith
    have hΔ : (D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
        ((Classical.choose hΔ_int : ℤ) : ℝ) := (Classical.choose_spec hΔ_int).2
    have hΔ0 : ((Classical.choose hΔ_int : ℤ) : ℝ) = 0 := by rw [← hΔ, hsub, mul_zero]
    exact (Classical.choose_spec hΔ_int).1 (by exact_mod_cast hΔ0)

/-- Construct a SliceLineCert for Case 3 (Rank >= 2 Non-Perpendicular Non-Translate:
    2x2 determinant Delta = A1 * B2 - A2 * B1 != 0 kills the k * M shift identically!). -/
noncomputable def mkMinor2SliceCert {r m : ℕ} (X : Finset (IntPt (r + m))) (p0 w : IntPt r) (z'' : IntPt m)
    (b1 b2 : IntPt r) (a : RatPt r) (γ1 γ2 : ℚ) (D : ℕ) (_hD_pos : 0 < D)
    (hrel1 : ∀ (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
      0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
      (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
      ∑ x ∈ X, wt x * (dotI b1 (splitL x) : ℝ) + w0 * (∑ i : Fin r, (b1 i : ℝ) * (a i : ℝ)) = (γ1 : ℝ))
    (hrel2 : ∀ (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
      0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
      (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
      ∑ x ∈ X, wt x * (dotI b2 (splitL x) : ℝ) + w0 * (∑ i : Fin r, (b2 i : ℝ) * (a i : ℝ)) = (γ2 : ℝ))
    (hγ1_int : ∃ g1 : ℤ, (D : ℝ) * (γ1 : ℝ) = (g1 : ℝ))
    (hγ2_int : ∃ g2 : ℤ, (D : ℝ) * (γ2 : ℝ) = (g2 : ℝ))
    (hA1_int : ∃ A1 : ℤ, (D : ℝ) * (∑ i : Fin r, (b1 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = (A1 : ℝ))
    (hA2_int : ∃ A2 : ℤ, (D : ℝ) * (∑ i : Fin r, (b2 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = (A2 : ℝ))
    (hΔ_ne : (Classical.choose hA1_int) * ((D : ℤ) * dotI b2 w) -
             (Classical.choose hA2_int) * ((D : ℤ) * dotI b1 w) ≠ 0)
    (hγ0 : z'' = 0 →
      (γ1 : ℝ) = ∑ i : Fin r, (b1 i : ℝ) * (a i : ℝ) ∧
      (γ2 : ℝ) = ∑ i : Fin r, (b2 i : ℝ) * (a i : ℝ)) :
    SliceLineCert X p0 w z'' where
  M_slice := ((Classical.choose hA1_int) * ((D : ℤ) * dotI b2 w) -
              (Classical.choose hA2_int) * ((D : ℤ) * dotI b1 w)).natAbs
  M_pos := Int.natAbs_pos.mpr hΔ_ne
  lam_mul_int := by
    intro M k z' w0 wt hdvd hw0 hwt hsum hproj hcoord
    let A1 : ℤ := Classical.choose hA1_int
    let A2 : ℤ := Classical.choose hA2_int
    let B1 : ℤ := (D : ℤ) * dotI b1 w
    let B2 : ℤ := (D : ℤ) * dotI b2 w
    let Δ : ℤ := A1 * B2 - A2 * B1
    rcases hγ1_int with ⟨g1, hg1⟩
    rcases hγ2_int with ⟨g2, hg2⟩
    have hA1 := Classical.choose_spec hA1_int
    have hA2 := Classical.choose_spec hA2_int
    -- Helper to expand b · z'
    have hexpand : ∀ (b : IntPt r) (γ : ℚ) (g A : ℤ),
        (∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) + w0 * (∑ i : Fin r, (b i : ℝ) * (a i : ℝ)) = (γ : ℝ)) →
        (D : ℝ) * (γ : ℝ) = (g : ℝ) →
        (D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = (A : ℝ) →
        ((D : ℤ) * dotI b z' - g : ℤ) = w0 * ((A : ℝ) + (k : ℝ) * (M : ℝ) * ((D : ℤ) * dotI b w : ℤ)) := by
      intro b γ g A hrel hg hA
      have hdot : (dotI b z' : ℝ) =
          w0 * (dotI b p0 : ℝ) + w0 * (k : ℝ) * (M : ℝ) * (dotI b w : ℝ) +
          ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
        have h1 : (dotI b z' : ℝ) = ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ) := by
          unfold dotI; push_cast; rfl
        rw [h1]
        calc
          ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ)
            = ∑ i : Fin r, (b i : ℝ) * (w0 * ((p0 i + k * ((M : ℤ) * w i) : ℤ) : ℝ) +
                ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
                apply Finset.sum_congr rfl; intro i _; rw [hcoord i]
          _ = w0 * (∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)) +
              w0 * (k : ℝ) * (M : ℝ) * (∑ i : Fin r, (b i : ℝ) * (w i : ℝ)) +
              ∑ x ∈ X, wt x * (∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ)) := by
                simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add, Finset.sum_add_distrib]
                congr 1
                · rw [Finset.mul_sum, Finset.mul_sum]
                  congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
                · calc
                    ∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)
                      = ∑ i : Fin r, ∑ x ∈ X, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := by
                          apply Finset.sum_congr rfl; intro i _
                          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
                    _ = ∑ x ∈ X, ∑ i : Fin r, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := Finset.sum_comm
                    _ = ∑ x ∈ X, wt x * ∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ) := by
                          apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
          _ = w0 * (dotI b p0 : ℝ) + w0 * (k : ℝ) * (M : ℝ) * (dotI b w : ℝ) +
              ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by unfold dotI; push_cast; rfl
      have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
        unfold dotI; push_cast; rfl
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      push_cast
      have hdiff : (dotI b z' : ℝ) - (γ : ℝ) =
          w0 * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) +
          w0 * (k : ℝ) * (M : ℝ) * (dotI b w : ℝ) := by
        rw [hsub]; linarith
      calc
        (D : ℝ) * (dotI b z' : ℝ) - (g : ℝ)
          = (D : ℝ) * ((dotI b z' : ℝ) - (γ : ℝ)) := by rw [← hg]; ring
        _ = w0 * ((D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)))) +
            w0 * (k : ℝ) * (M : ℝ) * ((D : ℝ) * (dotI b w : ℝ)) := by rw [hdiff]; ring
        _ = w0 * ((A : ℝ) + (k : ℝ) * (M : ℝ) * ((D : ℝ) * (dotI b w : ℝ))) := by rw [hA]; ring
    have heq1 := hexpand b1 γ1 g1 A1 (hrel1 w0 wt hw0 hwt hsum hproj) hg1 hA1
    have heq2 := hexpand b2 γ2 g2 A2 (hrel2 w0 wt hw0 hwt hsum hproj) hg2 hA2
    let L : ℤ := B2 * ((D : ℤ) * dotI b1 z' - g1) - B1 * ((D : ℤ) * dotI b2 z' - g2)
    have hL : (L : ℝ) = w0 * (Δ : ℝ) := by
      dsimp only [L, Δ, B1, B2]
      push_cast
      have h1 : ((D : ℤ) * dotI b1 z' - g1 : ℤ) =
          w0 * ((A1 : ℝ) + (k : ℝ) * (M : ℝ) * ((D : ℝ) * (dotI b1 w : ℝ))) := by
        simpa using heq1
      have h2 : ((D : ℤ) * dotI b2 z' - g2 : ℤ) =
          w0 * ((A2 : ℝ) + (k : ℝ) * (M : ℝ) * ((D : ℝ) * (dotI b2 w : ℝ))) := by
        simpa using heq2
      push_cast at h1 h2
      linear_combination ((D : ℝ) * (dotI b2 w : ℝ)) * h1 - ((D : ℝ) * (dotI b1 w : ℝ)) * h2
    have hdvd_Δ : Δ ∣ (M : ℤ) := Int.natAbs_dvd.mp hdvd
    rcases hdvd_Δ with ⟨q, hq⟩
    refine ⟨q * L, ?_⟩
    have hqR : (M : ℝ) = (Δ : ℝ) * (q : ℝ) := by exact_mod_cast hq
    push_cast
    rw [hqR, hL]
    ring
  zero_on_X := by
    intro z' w0 wt hmem hw0 hwt hsum hproj hcoord
    classical
    let wt0 : IntPt (r + m) → ℝ := fun x => if x = joinI z' z'' then 1 else 0
    have hzero_b : ∀ (b : IntPt r) (γ : ℚ),
        (∀ (w0' : ℝ) (wt' : IntPt (r + m) → ℝ), 0 ≤ w0' → (∀ x ∈ X, 0 ≤ wt' x) → w0' + ∑ x ∈ X, wt' x = 1 →
          (∀ j : Fin m, ∑ x ∈ X, wt' x * (splitR x j : ℝ) = (z'' j : ℝ)) →
          ∑ x ∈ X, wt' x * (dotI b (splitL x) : ℝ) + w0' * (∑ i : Fin r, (b i : ℝ) * (a i : ℝ)) = (γ : ℝ)) →
        w0 * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = 0 := by
      intro b γ hrel
      have hbz' : (dotI b z' : ℝ) = (γ : ℝ) := by
        have h := hrel 0 wt0 (le_refl 0) (fun x _ => by dsimp [wt0]; split_ifs <;> norm_num)
          (by simp [wt0, hmem]) (fun j => by
            have : ∀ x ∈ X, wt0 x * (splitR x j : ℝ) =
                if x = joinI z' z'' then (splitR x j : ℝ) else 0 := by
              intro x _; dsimp [wt0]; split_ifs <;> ring
            rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
            simp [hmem, splitR_joinI])
        simp only [zero_mul, add_zero] at h
        have hsum' : ∑ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) = (dotI b z' : ℝ) := by
          have : ∀ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) =
              if x = joinI z' z'' then (dotI b (splitL x) : ℝ) else 0 := by
            intro x _; dsimp [wt0]; split_ifs <;> ring
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
          simp [hmem, splitL_joinI]
        linarith
      have hdot_z : (dotI b z' : ℝ) =
          w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
        have h1 : (dotI b z' : ℝ) = ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ) := by
          unfold dotI; push_cast; rfl
        rw [h1]
        calc
          ∑ i : Fin r, (b i : ℝ) * (z' i : ℝ)
            = ∑ i : Fin r, (b i : ℝ) * (w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
                apply Finset.sum_congr rfl; intro i _; rw [hcoord i]
          _ = w0 * (∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)) +
              ∑ x ∈ X, wt x * (∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ)) := by
                simp only [mul_add, Finset.sum_add_distrib]
                congr 1
                · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
                · calc
                    ∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)
                      = ∑ i : Fin r, ∑ x ∈ X, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := by
                          apply Finset.sum_congr rfl; intro i _
                          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
                    _ = ∑ x ∈ X, ∑ i : Fin r, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := Finset.sum_comm
                    _ = ∑ x ∈ X, wt x * ∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ) := by
                          apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
          _ = w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
                unfold dotI; push_cast; rfl
      have hrel_eq := hrel w0 wt hw0 hwt hsum hproj
      have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
        unfold dotI; push_cast; rfl
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]; linarith
    have hz1 := hzero_b b1 γ1 hrel1
    have hz2 := hzero_b b2 γ2 hrel2
    -- At least one of A1, A2 is nonzero since A1 * B2 - A2 * B1 != 0.
    by_cases h1 : ∑ i : Fin r, (b1 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) = 0
    · have hA1_0 : Classical.choose hA1_int = 0 := by
        have h : (D : ℝ) * (∑ i : Fin r, (b1 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
            ((Classical.choose hA1_int : ℤ) : ℝ) := Classical.choose_spec hA1_int
        have h0 : ((Classical.choose hA1_int : ℤ) : ℝ) = 0 := by rw [← h, h1, mul_zero]
        exact_mod_cast h0
      have h2_ne : ∑ i : Fin r, (b2 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) ≠ 0 := by
        intro h2
        have hA2_0 : Classical.choose hA2_int = 0 := by
          have h : (D : ℝ) * (∑ i : Fin r, (b2 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
              ((Classical.choose hA2_int : ℤ) : ℝ) := Classical.choose_spec hA2_int
          have h0 : ((Classical.choose hA2_int : ℤ) : ℝ) = 0 := by rw [← h, h2, mul_zero]
          exact_mod_cast h0
        apply hΔ_ne; rw [hA1_0, hA2_0]; ring
      exact (mul_eq_zero.mp hz2).resolve_right h2_ne
    · exact (mul_eq_zero.mp hz1).resolve_right h1
  one_on_p0 := by
    intro hz0 w0 wt hw0 hwt hsum hproj hcoord
    have hone_b : ∀ (b : IntPt r) (γ : ℚ),
        (∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) + w0 * (∑ i : Fin r, (b i : ℝ) * (a i : ℝ)) = (γ : ℝ)) →
        (γ : ℝ) = ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) →
        (1 - w0) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = 0 := by
      intro b γ hrel hγ_eq
      have hdot_p0 : (dotI b p0 : ℝ) =
          w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
        have h1 : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
          unfold dotI; push_cast; rfl
        conv_lhs => rw [h1]
        calc
          ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)
            = ∑ i : Fin r, (b i : ℝ) * (w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ)) := by
                apply Finset.sum_congr rfl; intro i _; rw [hcoord i]
          _ = w0 * (∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ)) +
              ∑ x ∈ X, wt x * (∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ)) := by
                simp only [mul_add, Finset.sum_add_distrib]
                congr 1
                · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
                · calc
                    ∑ i : Fin r, (b i : ℝ) * ∑ x ∈ X, wt x * (splitL x i : ℝ)
                      = ∑ i : Fin r, ∑ x ∈ X, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := by
                          apply Finset.sum_congr rfl; intro i _
                          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
                    _ = ∑ x ∈ X, ∑ i : Fin r, wt x * ((b i : ℝ) * (splitL x i : ℝ)) := Finset.sum_comm
                    _ = ∑ x ∈ X, wt x * ∑ i : Fin r, (b i : ℝ) * (splitL x i : ℝ) := by
                          apply Finset.sum_congr rfl; intro x _; rw [← Finset.mul_sum]
          _ = w0 * (dotI b p0 : ℝ) + ∑ x ∈ X, wt x * (dotI b (splitL x) : ℝ) := by
                unfold dotI; push_cast; rfl
      have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
        unfold dotI; push_cast; rfl
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]; linarith
    have h1 := hone_b b1 γ1 (hrel1 w0 wt hw0 hwt hsum (by simpa [hz0] using hproj)) (hγ0 hz0).1
    have h2 := hone_b b2 γ2 (hrel2 w0 wt hw0 hwt hsum (by simpa [hz0] using hproj)) (hγ0 hz0).2
    by_cases hs1 : ∑ i : Fin r, (b1 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) = 0
    · have hA1_0 : Classical.choose hA1_int = 0 := by
        have h : (D : ℝ) * (∑ i : Fin r, (b1 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
            ((Classical.choose hA1_int : ℤ) : ℝ) := Classical.choose_spec hA1_int
        have h0 : ((Classical.choose hA1_int : ℤ) : ℝ) = 0 := by rw [← h, hs1, mul_zero]
        exact_mod_cast h0
      have hs2 : ∑ i : Fin r, (b2 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) ≠ 0 := by
        intro h2z
        have hA2_0 : Classical.choose hA2_int = 0 := by
          have h : (D : ℝ) * (∑ i : Fin r, (b2 i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) =
              ((Classical.choose hA2_int : ℤ) : ℝ) := Classical.choose_spec hA2_int
          have h0 : ((Classical.choose hA2_int : ℤ) : ℝ) = 0 := by rw [← h, h2z, mul_zero]
          exact_mod_cast h0
        apply hΔ_ne; rw [hA1_0, hA2_0]; ring
      have h1w : 1 - w0 = 0 := (mul_eq_zero.mp h2).resolve_right hs2
      linarith
    · have h1w : 1 - w0 = 0 := (mul_eq_zero.mp h1).resolve_right hs1
      linarith
  line_disjoint_X := by
    intro hz0 M k hmem
    classical
    let z' : IntPt r := fun i => p0 i + k * ((M : ℤ) * w i)
    let yk : IntPt (r + m) := joinI z' 0
    have hyk_mem : yk ∈ X := hmem
    let wt0 : IntPt (r + m) → ℝ := fun x => if x = yk then 1 else 0
    have hvan : ∀ (b : IntPt r) (γ : ℚ) (A : ℤ),
        (∀ (w0' : ℝ) (wt' : IntPt (r + m) → ℝ), 0 ≤ w0' → (∀ x ∈ X, 0 ≤ wt' x) → w0' + ∑ x ∈ X, wt' x = 1 →
          (∀ j : Fin m, ∑ x ∈ X, wt' x * (splitR x j : ℝ) = (z'' j : ℝ)) →
          ∑ x ∈ X, wt' x * (dotI b (splitL x) : ℝ) + w0' * (∑ i : Fin r, (b i : ℝ) * (a i : ℝ)) = (γ : ℝ)) →
        (γ : ℝ) = ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) →
        (D : ℝ) * (∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ))) = (A : ℝ) →
        A + k * (M : ℤ) * ((D : ℤ) * dotI b w) = 0 := by
      intro b γ A hrel hγ_eq hA
      have hrel0 := hrel 0 wt0 (le_refl 0) (fun x _ => by dsimp [wt0]; split_ifs <;> norm_num)
        (by simp [wt0, hyk_mem]) (fun j => by
          have : ∀ x ∈ X, wt0 x * (splitR x j : ℝ) = if x = yk then (splitR x j : ℝ) else 0 := by
            intro x _; dsimp [wt0]; split_ifs <;> ring
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
          simp [hyk_mem, yk, splitR_joinI, hz0])
      simp only [zero_mul, add_zero] at hrel0
      have hsum' : ∑ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) = (dotI b z' : ℝ) := by
        have : ∀ x ∈ X, wt0 x * (dotI b (splitL x) : ℝ) =
            if x = yk then (dotI b (splitL x) : ℝ) else 0 := by
          intro x _; dsimp [wt0]; split_ifs <;> ring
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
        simp [hyk_mem, yk, splitL_joinI]
      have hbz' : dotI b z' = dotI b p0 + k * (M : ℤ) * dotI b w := by
        unfold dotI z'
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      have hbp : (dotI b p0 : ℝ) = ∑ i : Fin r, (b i : ℝ) * (p0 i : ℝ) := by
        unfold dotI; push_cast; rfl
      have hsub : ∑ i : Fin r, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) =
          (dotI b p0 : ℝ) - ∑ i : Fin r, (b i : ℝ) * (a i : ℝ) := by
        rw [hbp]; simp [mul_sub, Finset.sum_sub_distrib]
      have hbz'R : (dotI b z' : ℝ) = (dotI b p0 : ℝ) + (k : ℝ) * (M : ℝ) * (dotI b w : ℝ) := by
        exact_mod_cast hbz'
      have hR : (A : ℝ) + (k : ℝ) * (M : ℝ) * ((D : ℝ) * (dotI b w : ℝ)) = 0 := by
        rw [← hA, hsub]; nlinarith
      exact_mod_cast hR
    have hv1 := hvan b1 γ1 (Classical.choose hA1_int) hrel1 (hγ0 hz0).1 (Classical.choose_spec hA1_int)
    have hv2 := hvan b2 γ2 (Classical.choose hA2_int) hrel2 (hγ0 hz0).2 (Classical.choose_spec hA2_int)
    apply hΔ_ne
    linear_combination ((D : ℤ) * dotI b2 w) * hv1 - ((D : ℤ) * dotI b1 w) * hv2

/-- Theorem 5 (Step 7: Universal Arithmetic-Line Closure Theorem in All Dimensions d = r + m):
    Given p0 with (p0, 0) in Obs(X), nonzero direction w in Z^r, and a SliceLineCert
    for every projection slice z'' in Z covering conv(pi(X) union {0}) cap Z^m,
    setting M := prod_{z'' in Z} M_slice(z'') > 0 yields an ENTIRE BI-INFINITE ARITHMETIC LINE
    (p0 + k * M * w, 0) in Obs(X) for ALL k in Z! -/
theorem step7_arithmetic_line_closure {r m : ℕ}
    (X : Finset (IntPt (r + m))) (p0 w : IntPt r) (hw : w ≠ 0)
    (hp0_obs : IsObserver X (joinI p0 0))
    (Z : Finset (IntPt m))
    (hZ_cover : ∀ (z'' : IntPt m) (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
      0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
      (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
      z'' ∈ Z)
    (certs : ∀ z'' ∈ Z, SliceLineCert X p0 w z'') :
    HasArithLine (ObsSet X) := by
  let M : ℕ := ∏ z'' ∈ Z.attach, (certs z''.1 z''.2).M_slice
  have hM_pos : 0 < M := Finset.prod_pos (fun z _ => (certs z.1 z.2).M_pos)
  have hM_dvd : ∀ z'' (hz : z'' ∈ Z), ((certs z'' hz).M_slice : ℤ) ∣ (M : ℤ) := by
    intro z'' hz
    exact_mod_cast Finset.dvd_prod_of_mem (fun x : { a // a ∈ Z } => (certs x.1 x.2).M_slice)
      (Finset.mem_attach Z ⟨z'', hz⟩)
  let v : IntPt (r + m) := joinI (smulI (M : ℤ) w) 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hw
    funext i
    have hi : v (Fin.castAdd m i) = 0 := congrFun hv0 (Fin.castAdd m i)
    simp only [v, joinI, smulI, Fin.addCases_left] at hi
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast ne_of_gt hM_pos)
  refine ⟨joinI p0 0, v, hv_ne, fun k => ?_⟩
  have hline_eq : linePt (joinI p0 0) v k = joinI (fun i => p0 i + k * ((M : ℤ) * w i)) 0 := by
    funext idx
    refine Fin.addCases (fun i => by simp [linePt, joinI, v, smulI])
      (fun j => by simp [linePt, joinI, v]) idx
  rw [hline_eq]
  -- Step 7a: Prove y_k := joinI (p0 + k*M*w) 0 lies outside X.
  have hyk_not_X : joinI (fun i => p0 i + k * ((M : ℤ) * w i)) 0 ∉ X := by
    have h0Z : (0 : IntPt m) ∈ Z := by
      apply hZ_cover 0 1 (fun _ => 0) (by norm_num) (fun _ _ => le_refl 0) (by simp)
      intro j; simp
    exact (certs 0 h0Z).line_disjoint_X rfl M k
  refine ⟨hyk_not_X, fun z hz => ?_⟩
  rcases (inConvHull_insert_iff X _ hyk_not_X (coePt z)).mp hz with ⟨w0, wt, hw0, hwt, hsum, hcoord⟩
  let z' : IntPt r := splitL z
  let z'' : IntPt m := splitR z
  have hproj : ∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ) := by
    intro j
    have hj := hcoord (Fin.natAdd r j)
    simp only [joinI, Fin.addCases_right, Pi.zero_apply, Int.cast_zero, mul_zero, zero_add] at hj
    exact hj
  have hcoordL : ∀ i : Fin r,
      w0 * ((p0 i + k * ((M : ℤ) * w i) : ℤ) : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ) = (z' i : ℝ) := by
    intro i
    have hi := hcoord (Fin.castAdd m i)
    simp only [joinI, Fin.addCases_left] at hi
    exact hi
  have hz''_mem : z'' ∈ Z := hZ_cover z'' w0 wt hw0 hwt hsum hproj
  let cert := certs z'' hz''_mem
  rcases cert.lam_mul_int M k z' w0 wt (hM_dvd z'' hz''_mem) hw0 hwt hsum hproj hcoordL with ⟨n, hn⟩
  -- Define shifted integer point z'_shift = z' - k * n * w in Z^r
  let z'_shift : IntPt r := fun i => z' i - k * n * w i
  let z_shift : IntPt (r + m) := joinI z'_shift z''
  -- Show z_shift in conv(X union {(p0, 0)}).
  have hz_shift_in : InConvHull ((insert (joinI p0 0) X).image coePt) (coePt z_shift) := by
    rw [inConvHull_insert_iff X (joinI p0 0) hp0_obs.1 (coePt z_shift)]
    refine ⟨w0, wt, hw0, hwt, hsum, fun idx => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp only [z_shift, joinI, Fin.addCases_left, coePt, z'_shift]
      have hi := hcoordL i
      push_cast at hi ⊢
      have hsum_eq : ∑ x ∈ X, wt x * (x (Fin.castAdd m i) : ℝ) = ∑ x ∈ X, wt x * (splitL x i : ℝ) := rfl
      rw [hsum_eq]
      have hsub : w0 * ((k : ℝ) * ((M : ℝ) * (w i : ℝ))) = (k : ℝ) * (n : ℝ) * (w i : ℝ) := by
        calc
          w0 * ((k : ℝ) * ((M : ℝ) * (w i : ℝ)))
            = (k : ℝ) * ((M : ℝ) * w0) * (w i : ℝ) := by ring
          _ = (k : ℝ) * (n : ℝ) * (w i : ℝ) := by rw [hn]
      linarith
    · simp only [z_shift, joinI, Fin.addCases_right, coePt, Pi.zero_apply, Int.cast_zero, mul_zero, zero_add]
      exact hproj j
  have hmem_shift := hp0_obs.2 z_shift hz_shift_in
  rcases Finset.mem_insert.mp hmem_shift with heq_p0 | hin_X
  · -- z_shift = joinI p0 0 => z'' = 0 and z'_shift = p0 => w0 = 1 => n = M => z = y_k!
    have hz''0 : z'' = 0 := by
      have h := congrArg splitR heq_p0
      simpa [z_shift, splitR_joinI] using h
    have hz'p0 : z'_shift = p0 := by
      have h := congrArg splitL heq_p0
      simpa [z_shift, splitL_joinI] using h
    have hcoord_p0 : ∀ i : Fin r, w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ) = (p0 i : ℝ) := by
      intro i
      have hi := hcoordL i
      have hp0i : z' i - k * n * w i = p0 i := congrFun hz'p0 i
      have hp0iR : (z' i : ℝ) - (k : ℝ) * (n : ℝ) * (w i : ℝ) = (p0 i : ℝ) := by exact_mod_cast hp0i
      push_cast at hi
      have hsub : w0 * ((k : ℝ) * ((M : ℝ) * (w i : ℝ))) = (k : ℝ) * (n : ℝ) * (w i : ℝ) := by
        calc
          w0 * ((k : ℝ) * ((M : ℝ) * (w i : ℝ)))
            = (k : ℝ) * ((M : ℝ) * w0) * (w i : ℝ) := by ring
          _ = (k : ℝ) * (n : ℝ) * (w i : ℝ) := by rw [hn]
      linarith
    have hw0_1 : w0 = 1 := cert.one_on_p0 hz''0 w0 wt hw0 hwt hsum (by simpa [hz''0] using hproj) hcoord_p0
    have hnM : n = (M : ℤ) := by
      rw [hw0_1, mul_one] at hn
      exact_mod_cast hn.symm
    have hz_eq : z = joinI (fun i => p0 i + k * ((M : ℤ) * w i)) 0 := by
      rw [← joinI_split z]
      have hz'eq : z' = fun i => p0 i + k * ((M : ℤ) * w i) := by
        funext i
        have hp0i : z' i - k * n * w i = p0 i := congrFun hz'p0 i
        rw [hnM] at hp0i
        linarith
      change joinI z' z'' = _
      rw [hz'eq, hz''0]
    rw [hz_eq]
    exact Finset.mem_insert_self _ _
  · -- z_shift in X => w0 = 0 => n = 0 => z = z_shift in X!
    have hcoord_shift : ∀ i : Fin r,
        w0 * (p0 i : ℝ) + ∑ x ∈ X, wt x * (splitL x i : ℝ) = (z'_shift i : ℝ) := by
      intro i
      have hi := hcoordL i
      push_cast [z'_shift] at hi ⊢
      have hsub : w0 * ((k : ℝ) * ((M : ℝ) * (w i : ℝ))) = (k : ℝ) * (n : ℝ) * (w i : ℝ) := by
        calc
          w0 * ((k : ℝ) * ((M : ℝ) * (w i : ℝ)))
            = (k : ℝ) * ((M : ℝ) * w0) * (w i : ℝ) := by ring
          _ = (k : ℝ) * (n : ℝ) * (w i : ℝ) := by rw [hn]
      linarith
    have hw0_0 : w0 = 0 := cert.zero_on_X z'_shift w0 wt hin_X hw0 hwt hsum hproj hcoord_shift
    have hn0 : n = 0 := by
      rw [hw0_0, mul_zero] at hn
      exact_mod_cast hn.symm
    have hz_eq : z = z_shift := by
      rw [← joinI_split z]
      change joinI z' z'' = joinI z'_shift z''
      congr 1
      funext i
      simp [z'_shift, hn0]
    rw [hz_eq]
    exact Finset.mem_insert_of_mem hin_X

end AHSQ22

-- Source file AHS_Q22_RayDecide.lean

namespace AHSQ22

open scoped BigOperators

/-! ### Part A of Question 22: Exact Finite-Time Decidability of Arithmetic Rays in All Dimensions d = 1 + m -/

/-- Split coordinates in Z^(1 + m): head coordinate x_0 in Z and tail vector in Z^m. -/
def headI {m : ℕ} (x : IntPt (1 + m)) : ℤ := x (Fin.castAdd m ⟨0, Nat.zero_lt_one⟩)
def tailI {m : ℕ} (x : IntPt (1 + m)) : IntPt m := fun j => x (Fin.natAdd 1 j)
def consI {m : ℕ} (a : ℤ) (c : IntPt m) : IntPt (1 + m) :=
  Fin.addCases (fun _ : Fin 1 => a) c

lemma headI_consI {m : ℕ} (a : ℤ) (c : IntPt m) : headI (consI a c) = a := by
  unfold headI consI
  rw [Fin.addCases_left]

lemma tailI_consI {m : ℕ} (a : ℤ) (c : IntPt m) : tailI (consI a c) = c := by
  funext j
  unfold tailI consI
  rw [Fin.addCases_right]

lemma consI_head_tail {m : ℕ} (x : IntPt (1 + m)) : consI (headI x) (tailI x) = x := by
  funext idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
  · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i
    subst hi
    unfold consI headI
    rw [Fin.addCases_left]
  · unfold consI tailI
    rw [Fin.addCases_right]

/-- Unimodular-normalized arithmetic ray p0 + k * (M, 0, ..., 0) in Z^(1 + m). -/
def rayPt {m : ℕ} (a0 : ℤ) (M : ℕ) (c : IntPt m) (k : ℕ) : IntPt (1 + m) :=
  consI (a0 + (k : ℤ) * (M : ℤ)) c

/-- Feasible weight vector in Lambda(z'') for the projection onto the last m coordinates. -/
def InWeightPoly {m : ℕ} (X : Finset (IntPt (1 + m))) (c z'' : IntPt m)
    (w0 : ℝ) (wt : IntPt (1 + m) → ℝ) : Prop :=
  0 ≤ w0 ∧ (∀ x ∈ X, 0 ≤ wt x) ∧ w0 + ∑ x ∈ X, wt x = 1 ∧
  (∀ j : Fin m, w0 * (c j : ℝ) + ∑ x ∈ X, wt x * (tailI x j : ℝ) = (z'' j : ℝ))

/-- Theorem 6 (Growing Fiber Breaks Any Arithmetic Ray):
    If over some projection lattice point z'' in Z^m there exist two feasible weight vectors
    in Lambda(z'') with strictly different ray-weights w0_min < w0_max, then for sufficiently
    large k the fiber over z'' contains more than |X| + 1 integer points, so rayPt(k) cannot
    be an observer for all k in N. -/
theorem growing_fiber_breaks_ray {m : ℕ} (X : Finset (IntPt (1 + m)))
    (a0 : ℤ) (M : ℕ) (hM : 0 < M) (c z'' : IntPt m)
    (w0_1 w0_2 : ℝ) (wt1 wt2 : IntPt (1 + m) → ℝ)
    (h1 : InWeightPoly X c z'' w0_1 wt1)
    (h2 : InWeightPoly X c z'' w0_2 wt2)
    (hlt : w0_1 < w0_2) :
    ¬ ∀ k : ℕ, IsObserver X (rayPt a0 M c k) := by
  intro hall
  let x1_base : ℝ := ∑ x ∈ X, wt1 x * (headI x : ℝ)
  let x2_base : ℝ := ∑ x ∈ X, wt2 x * (headI x : ℝ)
  have hdiff_pos : 0 < w0_2 - w0_1 := sub_pos.mpr hlt
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  -- Choose k : N large enough that (w0_2 - w0_1) * (a0 + k * M) + (x2_base - x1_base) > X.card + 2
  let target : ℝ := ((X.card : ℝ) + 3 - (x2_base - x1_base)) / ((w0_2 - w0_1) * (M : ℝ)) - (a0 : ℝ) / (M : ℝ)
  let k : ℕ := Int.toNat (⌈max target 0⌉ + 1)
  have hk_ge : target < (k : ℝ) := by
    have h0 : 0 ≤ ⌈max target 0⌉ + 1 := by
      have : (0 : ℤ) ≤ ⌈max target 0⌉ := Int.ceil_nonneg (le_max_right target 0)
      omega
    have hk_cast : (k : ℝ) = ((⌈max target 0⌉ + 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    have hceil : target ≤ (⌈max target 0⌉ : ℝ) := le_trans (le_max_left target 0) (Int.le_ceil _)
    push_cast at hk_cast
    linarith
  let yk : IntPt (1 + m) := rayPt a0 M c k
  have hobs_k := hall k
  let ak : ℝ := (a0 : ℝ) + (k : ℝ) * (M : ℝ)
  let L : ℝ := w0_1 * ak + x1_base
  let U : ℝ := w0_2 * ak + x2_base
  have hgap : (X.card : ℝ) + 3 < U - L := by
    have hprod_pos : 0 < (w0_2 - w0_1) * (M : ℝ) := mul_pos hdiff_pos hM_pos
    have hmul := mul_lt_mul_of_pos_right hk_ge hprod_pos
    have hsimp : target * ((w0_2 - w0_1) * (M : ℝ)) =
        (X.card : ℝ) + 3 - (x2_base - x1_base) - (w0_2 - w0_1) * (a0 : ℝ) := by
      dsimp only [target]
      field_simp [ne_of_gt hdiff_pos, ne_of_gt hM_pos]
    rw [hsimp] at hmul
    dsimp only [U, L, ak]
    linarith
  -- Every integer n in [ceil L, ceil L + X.card + 1] satisfies L <= n <= U,
  -- giving X.card + 2 distinct integer points in conv(X union {yk}), contradicting |insert yk X| <= X.card + 1.
  let n0 : ℤ := ⌈L⌉
  have hseg_in : ∀ t : Fin (X.card + 2),
      InConvHull ((insert yk X).image coePt) (coePt (consI (n0 + (t.val : ℤ)) z'')) := by
    intro t
    rw [inConvHull_insert_iff X yk hobs_k.1]
    have ht_lo : L ≤ ((n0 + (t.val : ℤ) : ℤ) : ℝ) := by
      push_cast
      linarith [Int.le_ceil L, Nat.cast_nonneg (α := ℝ) t.val]
    have ht_hi : ((n0 + (t.val : ℤ) : ℤ) : ℝ) ≤ U := by
      have hn0_lt : (n0 : ℝ) < L + 1 := Int.ceil_lt_add_one L
      have ht_le : (t.val : ℝ) ≤ (X.card : ℝ) + 1 := by
        have : t.val ≤ X.card + 1 := Nat.lt_succ_iff.mp t.isLt
        exact_mod_cast this
      push_cast
      linarith
    have hUL_pos : 0 < U - L := by linarith [Nat.cast_nonneg (α := ℝ) X.card]
    let θ : ℝ := (((n0 + (t.val : ℤ) : ℤ) : ℝ) - L) / (U - L)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht_lo) (le_of_lt hUL_pos)
    have hθ1 : θ ≤ 1 := (div_le_one hUL_pos).mpr (by linarith)
    refine ⟨(1 - θ) * w0_1 + θ * w0_2, fun x => (1 - θ) * wt1 x + θ * wt2 x, ?_, ?_, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (by linarith) h1.1) (mul_nonneg hθ0 h2.1)
    · intro x hx
      exact add_nonneg (mul_nonneg (by linarith) (h1.2.1 x hx)) (mul_nonneg hθ0 (h2.2.1 x hx))
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have s1 := h1.2.2.1; have s2 := h2.2.2.1
      nlinarith
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i
        subst hi
        have hyk0 : (yk (Fin.castAdd m ⟨0, Nat.zero_lt_one⟩) : ℝ) = ak := by
          change (headI (rayPt a0 M c k) : ℝ) = ak
          rw [rayPt, headI_consI]; push_cast [ak]; rfl
        have hcons0 : coePt (consI (n0 + (t.val : ℤ)) z'') (Fin.castAdd m ⟨0, Nat.zero_lt_one⟩) =
            ((n0 + (t.val : ℤ) : ℤ) : ℝ) := by
          change (headI (consI (n0 + (t.val : ℤ)) z'') : ℝ) = _
          rw [headI_consI]
        rw [hyk0, hcons0]
        have hsum_split : ∑ x ∈ X, ((1 - θ) * wt1 x + θ * wt2 x) * (x (Fin.castAdd m ⟨0, Nat.zero_lt_one⟩) : ℝ) =
            (1 - θ) * x1_base + θ * x2_base := by
          have : ∀ x ∈ X, ((1 - θ) * wt1 x + θ * wt2 x) * (x (Fin.castAdd m ⟨0, Nat.zero_lt_one⟩) : ℝ) =
              (1 - θ) * (wt1 x * (headI x : ℝ)) + θ * (wt2 x * (headI x : ℝ)) := by
            intro x _; unfold headI; ring
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hsum_split]
        have hcomb : ((1 - θ) * w0_1 + θ * w0_2) * ak + ((1 - θ) * x1_base + θ * x2_base) =
            L + θ * (U - L) := by dsimp only [L, U]; ring
        rw [hcomb]
        dsimp only [θ]
        field_simp [ne_of_gt hUL_pos]
        ring
      · have hykj : (yk (Fin.natAdd 1 j) : ℝ) = (c j : ℝ) := by
          change (tailI (rayPt a0 M c k) j : ℝ) = (c j : ℝ)
          rw [rayPt, tailI_consI]
        have hconsj : coePt (consI (n0 + (t.val : ℤ)) z'') (Fin.natAdd 1 j) = (z'' j : ℝ) := by
          change (tailI (consI (n0 + (t.val : ℤ)) z'') j : ℝ) = (z'' j : ℝ)
          rw [tailI_consI]
        rw [hykj, hconsj]
        have hsum_split : ∑ x ∈ X, ((1 - θ) * wt1 x + θ * wt2 x) * (x (Fin.natAdd 1 j) : ℝ) =
            (1 - θ) * (∑ x ∈ X, wt1 x * (tailI x j : ℝ)) + θ * (∑ x ∈ X, wt2 x * (tailI x j : ℝ)) := by
          have : ∀ x ∈ X, ((1 - θ) * wt1 x + θ * wt2 x) * (x (Fin.natAdd 1 j) : ℝ) =
              (1 - θ) * (wt1 x * (tailI x j : ℝ)) + θ * (wt2 x * (tailI x j : ℝ)) := by
            intro x _; unfold tailI; ring
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hsum_split]
        have hj1 := h1.2.2.2 j
        have hj2 := h2.2.2.2 j
        nlinarith
  let f : Fin (X.card + 2) → IntPt (1 + m) := fun t => consI (n0 + (t.val : ℤ)) z''
  have hf_inj : Function.Injective f := by
    intro t1 t2 hfeq
    have h0 := congrArg headI hfeq
    simp only [f, headI_consI] at h0
    ext
    omega
  have hf_mem : ∀ t, f t ∈ insert yk X := fun t => hobs_k.2 (f t) (hseg_in t)
  have hcard : X.card + 2 ≤ (insert yk X).card := by
    calc
      X.card + 2 = (Finset.univ : Finset (Fin (X.card + 2))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (insert yk X).card := Finset.card_le_card (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; exact hf_mem t)
  have hcard_ins : (insert yk X).card ≤ X.card + 1 := Finset.card_insert_le yk X
  omega

/-- Exact constant-slope rational fiber bounds over a projection lattice point z'' in Z^m. -/
structure ConstantFiberSpec {m : ℕ} (X : Finset (IntPt (1 + m))) (c z'' : IntPt m) where
  lam0 : ℚ
  L : ℚ
  U : ℚ
  hlam_const : ∀ w0 wt, InWeightPoly X c z'' w0 wt → w0 = (lam0 : ℝ)
  hLU_bound : ∀ w0 wt, InWeightPoly X c z'' w0 wt →
    (L : ℝ) ≤ ∑ x ∈ X, wt x * (headI x : ℝ) ∧ ∑ x ∈ X, wt x * (headI x : ℝ) ≤ (U : ℝ)
  hL_attained : ∃ wt, InWeightPoly X c z'' (lam0 : ℝ) wt ∧ ∑ x ∈ X, wt x * (headI x : ℝ) = (L : ℝ)
  hU_attained : ∃ wt, InWeightPoly X c z'' (lam0 : ℝ) wt ∧ ∑ x ∈ X, wt x * (headI x : ℝ) = (U : ℝ)

/-- Finite decidable condition for a single constant-slope fiber over z'' != c with lam0 > 0:
    over one full period q = (lam0 * M).den, the shifted rational interval contains no integer. -/
def MovingFiberClean (a0 : ℤ) (M : ℕ) (lam0 L U : ℚ) : Prop :=
  ∀ k : Fin (lam0 * (M : ℚ)).den,
    ⌊lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + U⌋ <
    ⌈lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + L⌉

instance (a0 : ℤ) (M : ℕ) (lam0 L U : ℚ) : Decidable (MovingFiberClean a0 M lam0 L U) := by
  unfold MovingFiberClean
  infer_instance

/-- Finite decidable condition for a fixed fiber (lam0 = 0):
    every integer x1 in [ceil L, floor U] satisfies (x1, z'') in X. -/
def FixedFiberClean {m : ℕ} (X : Finset (IntPt (1 + m))) (z'' : IntPt m) (L U : ℚ) : Prop :=
  ∀ x1 ∈ Finset.Icc ⌈L⌉ ⌊U⌋, consI x1 z'' ∈ X

instance {m : ℕ} (X : Finset (IntPt (1 + m))) (z'' : IntPt m) (L U : ℚ) :
    Decidable (FixedFiberClean X z'' L U) := by
  unfold FixedFiberClean
  infer_instance

/-- Periodicity lemma: MovingFiberClean holds over Fin q iff the shifted interval avoids Z for all k in N. -/
theorem movingFiberClean_iff_forall_nat (a0 : ℤ) (M : ℕ) (lam0 L U : ℚ) :
    MovingFiberClean a0 M lam0 L U ↔
      ∀ (k : ℕ) (x1 : ℤ),
        ¬ ((lam0 : ℝ) * ((a0 : ℝ) + (k : ℝ) * (M : ℝ)) + (L : ℝ) ≤ (x1 : ℝ) ∧
           (x1 : ℝ) ≤ (lam0 : ℝ) * ((a0 : ℝ) + (k : ℝ) * (M : ℝ)) + (U : ℝ)) := by
  let step : ℚ := lam0 * (M : ℚ)
  let q : ℕ := step.den
  have hq_pos : 0 < q := step.pos
  have hstep_q : (q : ℚ) * step = (step.num : ℚ) := by
    have h := Rat.mul_den_eq_num step
    have hq_eq : (q : ℚ) = (step.den : ℚ) := rfl
    rw [hq_eq, mul_comm]
    exact_mod_cast h
  constructor
  · intro hclean k x1 ⟨hlo, hhi⟩
    let r : ℕ := k % q
    let t : ℕ := k / q
    have hr_lt : r < q := Nat.mod_lt k hq_pos
    have hk_eq : k = q * t + r := (Nat.div_add_mod k q).symm
    let x1' : ℤ := x1 - (t : ℤ) * step.num
    have hshift : (lam0 : ℝ) * ((a0 : ℝ) + (k : ℝ) * (M : ℝ)) =
        (lam0 : ℝ) * ((a0 : ℝ) + (r : ℝ) * (M : ℝ)) + ((t : ℤ) * step.num : ℤ) := by
      have hkQ : lam0 * ((a0 : ℚ) + (k : ℚ) * (M : ℚ)) =
          lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + ((t : ℤ) * step.num : ℚ) := by
        have hk_cast : (k : ℚ) = (q : ℚ) * (t : ℚ) + (r : ℚ) := by exact_mod_cast hk_eq
        rw [hk_cast]
        calc
          lam0 * ((a0 : ℚ) + ((q : ℚ) * (t : ℚ) + (r : ℚ)) * (M : ℚ))
            = lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + (t : ℚ) * ((q : ℚ) * (lam0 * (M : ℚ))) := by ring
          _ = lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + (t : ℚ) * (step.num : ℚ) := by rw [hstep_q]
          _ = lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + ((t : ℤ) * step.num : ℚ) := by push_cast; ring
      have hR := congrArg (fun u : ℚ => (u : ℝ)) hkQ
      push_cast at hR ⊢
      exact hR
    rw [hshift] at hlo hhi
    push_cast at hlo hhi
    have hloQ : lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + L ≤ (x1' : ℚ) := by
      have hloR : ((lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + L : ℚ) : ℝ) ≤ ((x1' : ℚ) : ℝ) := by
        push_cast [x1']; linarith
      exact_mod_cast hloR
    have hhiQ : (x1' : ℚ) ≤ lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + U := by
      have hhiR : ((x1' : ℚ) : ℝ) ≤ ((lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + U : ℚ) : ℝ) := by
        push_cast [x1']; linarith
      exact_mod_cast hhiR
    have hceil_le : ⌈lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + L⌉ ≤ x1' := Int.ceil_le.mpr hloQ
    have hle_floor : x1' ≤ ⌊lam0 * ((a0 : ℚ) + (r : ℚ) * (M : ℚ)) + U⌋ := Int.le_floor.mpr hhiQ
    have hlt := hclean ⟨r, hr_lt⟩
    dsimp only at hlt
    omega
  · intro hall k
    by_contra hnot
    push Not at hnot
    let x1 : ℤ := ⌈lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + L⌉
    have hloQ : lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + L ≤ (x1 : ℚ) := Int.le_ceil _
    have hhiQ : (x1 : ℚ) ≤ lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + U := by
      have h1 : (x1 : ℚ) ≤ (⌊lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + U⌋ : ℚ) := by
        dsimp only [x1]; exact_mod_cast hnot
      exact le_trans h1 (Int.floor_le _)
    apply hall k.val x1
    constructor
    · have hR : ((lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + L : ℚ) : ℝ) ≤ ((x1 : ℚ) : ℝ) := by
        exact_mod_cast hloQ
      push_cast at hR; exact hR
    · have hR : ((x1 : ℚ) : ℝ) ≤ ((lam0 * ((a0 : ℚ) + (k.val : ℚ) * (M : ℚ)) + U : ℚ) : ℝ) := by
        exact_mod_cast hhiQ
      push_cast at hR; exact hR

/-- Theorem 7 (Exact Finite-Time Decidability Equivalence for Constant-Slope Rays):
    Given constant-slope exact rational fiber specs over every projection point z'' in Z
    (with rayPt(k) not in X for all k), the infinite quantifier
       forall k : N, IsObserver X (rayPt a0 M c k)
    holds IF AND ONLY IF the finite decidable predicate holds across all z'' in Z! -/
theorem constant_slope_ray_iff {m : ℕ} (X : Finset (IntPt (1 + m)))
    (a0 : ℤ) (M : ℕ) (c : IntPt m)
    (hray_not_X : ∀ k : ℕ, rayPt a0 M c k ∉ X)
    (Z : Finset (IntPt m))
    (hZ_cover : ∀ z'' w0 wt, InWeightPoly X c z'' w0 wt → z'' ∈ Z)
    (specs : ∀ z'' ∈ Z, ConstantFiberSpec X c z'')
    (h_c_clean : ∀ (hc : c ∈ Z),
      (specs c hc).lam0 = 1 → (specs c hc).L = 0 ∧ (specs c hc).U = 0) :
    (∀ k : ℕ, IsObserver X (rayPt a0 M c k)) ↔
      (∀ z'' (hz : z'' ∈ Z),
        if (specs z'' hz).lam0 = 0 then
          FixedFiberClean X z'' (specs z'' hz).L (specs z'' hz).U
        else if z'' = c then
          (specs z'' hz).lam0 = 1
        else
          MovingFiberClean a0 M (specs z'' hz).lam0 (specs z'' hz).L (specs z'' hz).U) := by
  constructor
  · intro hall z'' hz
    let sp := specs z'' hz
    by_cases hlam0 : sp.lam0 = 0
    · simp only [sp, hlam0, ite_true]
      intro x1 hx1
      have hloQ : sp.L ≤ (x1 : ℚ) := le_trans (Int.le_ceil _) (by exact_mod_cast (Finset.mem_Icc.mp hx1).1)
      have hhiQ : (x1 : ℚ) ≤ sp.U := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hx1).2) (Int.floor_le _)
      -- Show consI x1 z'' in conv(X union {rayPt 0}) with w0 = 0.
      rcases sp.hL_attained with ⟨wtL, hwtL_in, hwtL_eq⟩
      rcases sp.hU_attained with ⟨wtU, hwtU_in, hwtU_eq⟩
      have hLU_le : sp.L ≤ sp.U := le_trans hloQ hhiQ
      -- Convex combination of wtL and wtU achieves head coordinate x1 and w0 = 0.
      have hconv : InConvHull ((insert (rayPt a0 M c 0) X).image coePt) (coePt (consI x1 z'')) := by
        rw [inConvHull_insert_iff X (rayPt a0 M c 0) (hray_not_X 0)]
        by_cases hLU_eq : sp.L = sp.U
        · have hx1_eq : (x1 : ℝ) = (sp.L : ℝ) := by
            have : (x1 : ℚ) = sp.L := le_antisymm (hLU_eq ▸ hhiQ) hloQ
            exact_mod_cast this
          refine ⟨0, wtL, le_refl 0, hwtL_in.2.1, ?_, fun idx => ?_⟩
          · have := hwtL_in.2.2.1; rw [hlam0, Rat.cast_zero] at this; exact this
          · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
            · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i; subst hi
              change 0 * _ + ∑ x ∈ X, wtL x * (headI x : ℝ) = (headI (consI x1 z'') : ℝ)
              rw [zero_mul, zero_add, hwtL_eq, headI_consI, hx1_eq]
            · change 0 * _ + ∑ x ∈ X, wtL x * (tailI x j : ℝ) = (tailI (consI x1 z'') j : ℝ)
              rw [zero_mul, zero_add, tailI_consI]
              have := hwtL_in.2.2.2 j; rw [hlam0, Rat.cast_zero, zero_mul, zero_add] at this; exact this
        · have hUL_pos : (0 : ℝ) < (sp.U : ℝ) - (sp.L : ℝ) := by
            have : sp.L < sp.U := lt_of_le_of_ne hLU_le hLU_eq
            have : (sp.L : ℝ) < (sp.U : ℝ) := by exact_mod_cast this
            linarith
          let θ : ℝ := ((x1 : ℝ) - (sp.L : ℝ)) / ((sp.U : ℝ) - (sp.L : ℝ))
          have hloR : (sp.L : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast hloQ
          have hhiR : (x1 : ℝ) ≤ (sp.U : ℝ) := by exact_mod_cast hhiQ
          have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hloR) (le_of_lt hUL_pos)
          have hθ1 : θ ≤ 1 := (div_le_one hUL_pos).mpr (by linarith)
          refine ⟨0, fun x => (1 - θ) * wtL x + θ * wtU x, le_refl 0, ?_, ?_, fun idx => ?_⟩
          · intro x hx; exact add_nonneg (mul_nonneg (by linarith) (hwtL_in.2.1 x hx))
              (mul_nonneg hθ0 (hwtU_in.2.1 x hx))
          · simp only [zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
            have h1 := hwtL_in.2.2.1; rw [hlam0, Rat.cast_zero, zero_add] at h1
            have h2 := hwtU_in.2.2.1; rw [hlam0, Rat.cast_zero, zero_add] at h2
            rw [h1, h2]; ring
          · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
            · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i; subst hi
              change 0 * _ + ∑ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (headI x : ℝ) = (headI (consI x1 z'') : ℝ)
              rw [zero_mul, zero_add, headI_consI]
              have hs : ∑ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (headI x : ℝ) =
                  (1 - θ) * (sp.L : ℝ) + θ * (sp.U : ℝ) := by
                have : ∀ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (headI x : ℝ) =
                    (1 - θ) * (wtL x * (headI x : ℝ)) + θ * (wtU x * (headI x : ℝ)) := by
                  intro x _; ring
                rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                    hwtL_eq, hwtU_eq]
              rw [hs]; dsimp only [θ]; field_simp [ne_of_gt hUL_pos]; ring
            · change 0 * _ + ∑ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (tailI x j : ℝ) = (tailI (consI x1 z'') j : ℝ)
              rw [zero_mul, zero_add, tailI_consI]
              have h1 := hwtL_in.2.2.2 j; rw [hlam0, Rat.cast_zero, zero_mul, zero_add] at h1
              have h2 := hwtU_in.2.2.2 j; rw [hlam0, Rat.cast_zero, zero_mul, zero_add] at h2
              have : ∀ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (tailI x j : ℝ) =
                  (1 - θ) * (wtL x * (tailI x j : ℝ)) + θ * (wtU x * (tailI x j : ℝ)) := by
                intro x _; ring
              rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
              ring
      have hmem := (hall 0).2 (consI x1 z'') hconv
      rcases Finset.mem_insert.mp hmem with heq | hinX
      · -- Could consI x1 z'' = rayPt 0? Impossible because then z'' = c, so (w0=1, wt=0) in Lambda(c), forcing lam0 = 1 != 0!
        have hzc : z'' = c := by
          have := congrArg tailI heq; simpa [rayPt, tailI_consI] using this
        have h1 : (1 : ℝ) = (sp.lam0 : ℝ) := sp.hlam_const 1 (fun _ => 0) ⟨by norm_num, fun _ _ => le_refl 0, by simp, fun j => by simp [hzc]⟩
        rw [hlam0, Rat.cast_zero] at h1; norm_num at h1
      · exact hinX
    · simp only [sp, hlam0, ite_false]
      by_cases hzc : z'' = c
      · simp only [hzc, ite_true]
        have h1 : (1 : ℝ) = (sp.lam0 : ℝ) := sp.hlam_const 1 (fun _ => 0) ⟨by norm_num, fun _ _ => le_refl 0, by simp, fun j => by simp [hzc]⟩
        exact_mod_cast h1.symm
      · simp only [hzc, ite_false]
        rw [movingFiberClean_iff_forall_nat]
        intro k x1 ⟨hlo, hhi⟩
        rcases sp.hL_attained with ⟨wtL, hwtL_in, hwtL_eq⟩
        rcases sp.hU_attained with ⟨wtU, hwtU_in, hwtU_eq⟩
        let ak : ℝ := (a0 : ℝ) + (k : ℝ) * (M : ℝ)
        have hLU_le : (sp.L : ℝ) ≤ (sp.U : ℝ) := by linarith
        have hconv : InConvHull ((insert (rayPt a0 M c k) X).image coePt) (coePt (consI x1 z'')) := by
          rw [inConvHull_insert_iff X (rayPt a0 M c k) (hray_not_X k)]
          by_cases hLU_eq : (sp.L : ℝ) = (sp.U : ℝ)
          · have hx1_eq : (x1 : ℝ) = (sp.lam0 : ℝ) * ak + (sp.L : ℝ) := by linarith
            refine ⟨(sp.lam0 : ℝ), wtL, hwtL_in.1, hwtL_in.2.1, hwtL_in.2.2.1, fun idx => ?_⟩
            refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
            · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i; subst hi
              change (sp.lam0 : ℝ) * (headI (rayPt a0 M c k) : ℝ) + ∑ x ∈ X, wtL x * (headI x : ℝ) = (headI (consI x1 z'') : ℝ)
              rw [rayPt, headI_consI, headI_consI, hwtL_eq]; push_cast; linarith
            · change (sp.lam0 : ℝ) * (tailI (rayPt a0 M c k) j : ℝ) + ∑ x ∈ X, wtL x * (tailI x j : ℝ) = (tailI (consI x1 z'') j : ℝ)
              rw [rayPt, tailI_consI, tailI_consI]; exact hwtL_in.2.2.2 j
          · have hUL_pos : 0 < (sp.U : ℝ) - (sp.L : ℝ) := lt_of_le_of_ne hLU_le hLU_eq |> sub_pos.mpr
            let θ : ℝ := ((x1 : ℝ) - ((sp.lam0 : ℝ) * ak + (sp.L : ℝ))) / ((sp.U : ℝ) - (sp.L : ℝ))
            have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hUL_pos)
            have hθ1 : θ ≤ 1 := (div_le_one hUL_pos).mpr (by linarith)
            refine ⟨(sp.lam0 : ℝ), fun x => (1 - θ) * wtL x + θ * wtU x, hwtL_in.1, ?_, ?_, fun idx => ?_⟩
            · intro x hx; exact add_nonneg (mul_nonneg (by linarith) (hwtL_in.2.1 x hx))
                (mul_nonneg hθ0 (hwtU_in.2.1 x hx))
            · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
              have s1 := hwtL_in.2.2.1; have s2 := hwtU_in.2.2.1
              nlinarith
            · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
              · have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i; subst hi
                change (sp.lam0 : ℝ) * (headI (rayPt a0 M c k) : ℝ) +
                  ∑ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (headI x : ℝ) = (headI (consI x1 z'') : ℝ)
                rw [rayPt, headI_consI, headI_consI]
                have hs : ∑ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (headI x : ℝ) =
                    (1 - θ) * (sp.L : ℝ) + θ * (sp.U : ℝ) := by
                  have : ∀ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (headI x : ℝ) =
                      (1 - θ) * (wtL x * (headI x : ℝ)) + θ * (wtU x * (headI x : ℝ)) := by intro x _; ring
                  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                      hwtL_eq, hwtU_eq]
                rw [hs]; push_cast; dsimp only [θ, ak]; field_simp [ne_of_gt hUL_pos]; ring
              · change (sp.lam0 : ℝ) * (tailI (rayPt a0 M c k) j : ℝ) +
                  ∑ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (tailI x j : ℝ) = (tailI (consI x1 z'') j : ℝ)
                rw [rayPt, tailI_consI, tailI_consI]
                have : ∀ x ∈ X, ((1 - θ) * wtL x + θ * wtU x) * (tailI x j : ℝ) =
                    (1 - θ) * (wtL x * (tailI x j : ℝ)) + θ * (wtU x * (tailI x j : ℝ)) := by intro x _; ring
                rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                have s1 := hwtL_in.2.2.2 j; have s2 := hwtU_in.2.2.2 j
                nlinarith
        have hmem := (hall k).2 (consI x1 z'') hconv
        rcases Finset.mem_insert.mp hmem with heq | hinX
        · exact hzc (by have := congrArg tailI heq; simpa [rayPt, tailI_consI] using this)
        · -- consI x1 z'' in X forces w0 = 0 in Lambda(z''), contradicting lam0 != 0!
          classical
          let wt0 : IntPt (1 + m) → ℝ := fun x => if x = consI x1 z'' then 1 else 0
          have h0 : (0 : ℝ) = (sp.lam0 : ℝ) := sp.hlam_const 0 wt0 ⟨le_refl 0, fun x _ => by dsimp [wt0]; split_ifs <;> norm_num, by simp [wt0, hinX], fun j => by
            rw [zero_mul, zero_add]
            have : ∀ x ∈ X, wt0 x * (tailI x j : ℝ) = if x = consI x1 z'' then (tailI x j : ℝ) else 0 := by intro x _; dsimp [wt0]; split_ifs <;> ring
            rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
            simp [hinX, tailI_consI]⟩
          exact hlam0 (by exact_mod_cast h0.symm)
  · intro hcond k
    refine ⟨hray_not_X k, fun z hz => ?_⟩
    rcases (inConvHull_insert_iff X (rayPt a0 M c k) (hray_not_X k) (coePt z)).mp hz with
      ⟨w0, wt, hw0, hwt, hsum, hcoord⟩
    let x1 : ℤ := headI z
    let z'' : IntPt m := tailI z
    have hwp : InWeightPoly X c z'' w0 wt := ⟨hw0, hwt, hsum, fun j => by
      have hj := hcoord (Fin.natAdd 1 j)
      simpa [rayPt, tailI, consI, coePt, z''] using hj⟩
    have hzZ : z'' ∈ Z := hZ_cover z'' w0 wt hwp
    let sp := specs z'' hzZ
    have hw0_eq : w0 = (sp.lam0 : ℝ) := sp.hlam_const w0 wt hwp
    have hLU := sp.hLU_bound w0 wt hwp
    have hx1_eq : (sp.lam0 : ℝ) * ((a0 : ℝ) + (k : ℝ) * (M : ℝ)) + ∑ x ∈ X, wt x * (headI x : ℝ) = (x1 : ℝ) := by
      have h0 := hcoord (Fin.castAdd m ⟨0, Nat.zero_lt_one⟩)
      rw [hw0_eq] at h0
      change (sp.lam0 : ℝ) * (headI (rayPt a0 M c k) : ℝ) + ∑ x ∈ X, wt x * (headI x : ℝ) = (headI z : ℝ) at h0
      rw [rayPt, headI_consI] at h0
      push_cast at h0
      exact h0
    have hcz := hcond z'' hzZ
    by_cases hlam0 : sp.lam0 = 0
    · simp only [sp, hlam0, ite_true] at hcz
      rw [hlam0, Rat.cast_zero, zero_mul, zero_add] at hx1_eq
      have hloQ : sp.L ≤ (x1 : ℚ) := by exact_mod_cast (hx1_eq ▸ hLU.1)
      have hhiQ : (x1 : ℚ) ≤ sp.U := by exact_mod_cast (hx1_eq ▸ hLU.2)
      have hmemX : consI x1 z'' ∈ X := hcz x1 (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hloQ, Int.le_floor.mpr hhiQ⟩)
      rw [← consI_head_tail z]
      exact Finset.mem_insert_of_mem hmemX
    · simp only [sp, hlam0, ite_false] at hcz
      by_cases hzc : z'' = c
      · simp only [hzc, ite_true] at hcz
        have hLU0 : sp.L = 0 ∧ sp.U = 0 := by
          dsimp only [sp]; subst hzc; exact h_c_clean hzZ hcz
        have hL0 : sp.L = 0 := hLU0.1
        have hU0 : sp.U = 0 := hLU0.2
        have hsum0 : ∑ x ∈ X, wt x * (headI x : ℝ) = 0 := by
          rw [hL0, Rat.cast_zero] at hLU; rw [hU0, Rat.cast_zero] at hLU; linarith
        rw [hcz, Rat.cast_one, one_mul, hsum0, add_zero] at hx1_eq
        have hx1_val : x1 = a0 + (k : ℤ) * (M : ℤ) := by exact_mod_cast hx1_eq.symm
        have hz_eq : z = rayPt a0 M c k := by
          rw [← consI_head_tail z]
          change consI x1 z'' = consI (a0 + (k : ℤ) * (M : ℤ)) c
          rw [hx1_val, hzc]
        rw [hz_eq]; exact Finset.mem_insert_self _ _
      · simp only [hzc, ite_false] at hcz
        have hno := (movingFiberClean_iff_forall_nat a0 M sp.lam0 sp.L sp.U).mp hcz k x1
        exfalso
        exact hno ⟨by linarith, by linarith⟩

/-! ### Concrete 4D Width-2 Verification: 2 * Delta_4 has Infinite Observers via Arithmetic Line (k, 1, 1, 1) -/

/-- The 4-dimensional lattice-convex set 2 * Delta_4 = { x in Z^4_{>= 0} : sum x_i <= 2 }
    (15 lattice points, lattice width 2 = w^infty(4)). -/
def isTwoDelta4 (x : IntPt 4) : Bool :=
  (0 ≤ x 0) && (0 ≤ x 1) && (0 ≤ x 2) && (0 ≤ x 3) && (x 0 + x 1 + x 2 + x 3 ≤ 2)

/-- Membership characterization for 2 * Delta_4. -/
def twoDelta4Box : Finset (IntPt 4) :=
  (Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2).image
    (fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2])

def twoDelta4 : Finset (IntPt 4) :=
  twoDelta4Box.filter (fun x => isTwoDelta4 x)

lemma mem_twoDelta4_iff (x : IntPt 4) :
    x ∈ twoDelta4 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ x 0 + x 1 + x 2 + x 3 ≤ 2 := by
  unfold twoDelta4 twoDelta4Box isTwoDelta4
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hsum⟩⟩
    exact ⟨h0, h1, h2, h3, hsum⟩
  · rintro ⟨h0, h1, h2, h3, hsum⟩
    refine ⟨⟨(x 0, x 1, x 2, x 3), ?_, ?_⟩, ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hsum⟩⟩
    · dsimp only
      exact ⟨⟨h0, by omega⟩, ⟨h1, by omega⟩, ⟨h2, by omega⟩, ⟨h3, by omega⟩⟩
    · funext i
      fin_cases i <;> rfl

/-- 2 * Delta_4 is lattice-convex in Z^4. -/
theorem twoDelta4_latticeConvex : IsLatticeConvex twoDelta4 := by
  intro z hz
  rcases hz with ⟨w, hw0, hw1, hwc⟩
  have hcoord_nonneg : ∀ i : Fin 4, 0 ≤ z i := by
    intro i
    have hR : (0 : ℝ) ≤ (z i : ℝ) := by
      have hi := hwc i; dsimp only [coePt] at hi
      rw [← hi]
      apply Finset.sum_nonneg
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      rcases (mem_twoDelta4_iff x).mp hx with ⟨h0, h1, h2, h3, _⟩
      have hxi : (0 : ℝ) ≤ (x i : ℝ) := by
        fin_cases i
        · exact_mod_cast h0
        · exact_mod_cast h1
        · exact_mod_cast h2
        · exact_mod_cast h3
      exact mul_nonneg (hw0 _ hp) hxi
    exact_mod_cast hR
  have hsum_le : z 0 + z 1 + z 2 + z 3 ≤ 2 := by
    have hR : (z 0 : ℝ) + (z 1 : ℝ) + (z 2 : ℝ) + (z 3 : ℝ) ≤ 2 := by
      have hc0 := hwc 0; have hc1 := hwc 1; have hc2 := hwc 2; have hc3 := hwc 3
      dsimp only [coePt] at hc0 hc1 hc2 hc3
      rw [← hc0, ← hc1, ← hc2, ← hc3]
      calc
        ∑ p ∈ twoDelta4.image coePt, w p * p 0 +
          ∑ p ∈ twoDelta4.image coePt, w p * p 1 +
          ∑ p ∈ twoDelta4.image coePt, w p * p 2 +
          ∑ p ∈ twoDelta4.image coePt, w p * p 3
          = ∑ p ∈ twoDelta4.image coePt, w p * (p 0 + p 1 + p 2 + p 3) := by
              simp only [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ ∑ p ∈ twoDelta4.image coePt, w p * 2 := by
              apply Finset.sum_le_sum; intro p hp
              rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
              have hx4 := (mem_twoDelta4_iff x).mp hx
              have hle2 : (x 0 : ℝ) + (x 1 : ℝ) + (x 2 : ℝ) + (x 3 : ℝ) ≤ 2 := by exact_mod_cast hx4.2.2.2.2
              exact mul_le_mul_of_nonneg_left hle2 (hw0 _ hp)
        _ = (∑ p ∈ twoDelta4.image coePt, w p) * 2 := (Finset.sum_mul _ _ _).symm
        _ = 2 := by rw [hw1, one_mul]
    exact_mod_cast hR
  exact (mem_twoDelta4_iff z).mpr ⟨hcoord_nonneg 0, hcoord_nonneg 1, hcoord_nonneg 2, hcoord_nonneg 3, hsum_le⟩

/-- Theorem 8 (Concrete 4D Width-2 Arithmetic Line):
    Every point (k, 1, 1, 1) (k in Z) is an observer of the 4D width-2 polytope 2 * Delta_4.
    Hence Obs(2 * Delta_4) contains a bi-infinite arithmetic line and is infinite. -/
theorem twoDelta4_arith_line : HasArithLine (ObsSet twoDelta4) := by
  refine ⟨![0, 1, 1, 1], ![1, 0, 0, 0], ?_, fun k => ?_⟩
  · intro h0
    have := congrFun h0 0
    norm_num at this
  · let yk : IntPt 4 := linePt ![0, 1, 1, 1] ![1, 0, 0, 0] k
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

theorem twoDelta4_infinite_obs : (ObsSet twoDelta4).Infinite :=
  hasArithRay_imp_infinite (hasArithLine_imp_hasArithRay twoDelta4_arith_line)

end AHSQ22

-- Source file AHS_Q22_Main.lean

namespace AHSQ22

/-! ### Main Entry-Point Theorems for AHS (2023) Question 22 (All Dimensions d >= 1) -/

/-- Structural slice decomposition of an observer set after unimodular alignment
    of a minimal-dimension rational affine subspace A = R^r x {0}^m (d = r + m). -/
structure MinimalSubspaceSliceDecomp {r m : ℕ} (X : Finset (IntPt (r + m))) where
  p0 : IntPt r
  w : IntPt r
  hw_ne : w ≠ 0
  hp0_obs : IsObserver X (joinI p0 0)
  Z : Finset (IntPt m)
  hZ_cover : ∀ (z'' : IntPt m) (w0 : ℝ) (wt : IntPt (r + m) → ℝ),
    0 ≤ w0 → (∀ x ∈ X, 0 ≤ wt x) → w0 + ∑ x ∈ X, wt x = 1 →
    (∀ j : Fin m, ∑ x ∈ X, wt x * (splitR x j : ℝ) = (z'' j : ℝ)) →
    z'' ∈ Z
  certs : ∀ z'' ∈ Z, SliceLineCert X p0 w z''

/-- Theorem A (Arithmetic-Line & Arithmetic-Ray Characterization of Infinite Obs(X), All d = r + m):
    Given a unimodularly aligned minimal-dimension slice decomposition whenever Obs(X) is infinite,
    Obs(X) is infinite IF AND ONLY IF Obs(X) contains a bi-infinite arithmetic line,
    IF AND ONLY IF Obs(X) contains an arithmetic ray. -/
theorem ahs_q22_theorem_A {r m : ℕ} (X : Finset (IntPt (r + m)))
    (hDecomp : (ObsSet X).Infinite →
      ∃ T : UnimodularAffine (r + m), Nonempty (MinimalSubspaceSliceDecomp (X.image T.applyI))) :
    ((ObsSet X).Infinite ↔ HasArithLine (ObsSet X)) ∧
    ((ObsSet X).Infinite ↔ HasArithRay (ObsSet X)) := by
  have h1 : (ObsSet X).Infinite ↔ HasArithLine (ObsSet X) := by
    constructor
    · intro hinf
      rcases hDecomp hinf with ⟨T, ⟨D⟩⟩
      have hlineT : HasArithLine (ObsSet (X.image T.applyI)) :=
        step7_arithmetic_line_closure (X.image T.applyI) D.p0 D.w D.hw_ne D.hp0_obs D.Z D.hZ_cover D.certs
      exact (T.hasArithLine_iff_map X).mpr hlineT
    · intro hline
      exact hasArithRay_imp_infinite (hasArithLine_imp_hasArithRay hline)
  have h2 : (ObsSet X).Infinite ↔ HasArithRay (ObsSet X) := by
    constructor
    · intro hinf
      exact hasArithLine_imp_hasArithRay (h1.mp hinf)
    · exact hasArithRay_imp_infinite
  exact ⟨h1, h2⟩

/-- Unified Part A Decidability Theorem for Arithmetic Rays (All Dimensions d = 1 + m):
    For any normalized arithmetic ray rayPt a0 M c (with M > 0 and ray disjoint from X):
    - If any projection fiber z'' admits two weights w0_1 < w0_2 in Lambda(z''),
      then the ray is NOT contained in Obs(X).
    - If every projection fiber z'' in Z has constant slope lam0(z'') with exact rational bounds [L, U],
      then containment of the entire infinite ray in Obs(X) is equivalent to the finite decidable
      rational-arithmetic condition across Z. -/
theorem ahs_q22_ray_decidability_summary {m : ℕ} (X : Finset (IntPt (1 + m)))
    (a0 : ℤ) (M : ℕ) (hM : 0 < M) (c : IntPt m)
    (hray_not_X : ∀ k : ℕ, rayPt a0 M c k ∉ X)
    (Z : Finset (IntPt m))
    (hZ_cover : ∀ z'' w0 wt, InWeightPoly X c z'' w0 wt → z'' ∈ Z) :
    (∀ z'' w0_1 w0_2 wt1 wt2,
      InWeightPoly X c z'' w0_1 wt1 → InWeightPoly X c z'' w0_2 wt2 → w0_1 < w0_2 →
      ¬ ∀ k : ℕ, IsObserver X (rayPt a0 M c k)) ∧
    (∀ (specs : ∀ z'' ∈ Z, ConstantFiberSpec X c z''),
      (∀ (hc : c ∈ Z), (specs c hc).lam0 = 1 → (specs c hc).L = 0 ∧ (specs c hc).U = 0) →
      ((∀ k : ℕ, IsObserver X (rayPt a0 M c k)) ↔
        ∀ z'' (hz : z'' ∈ Z),
          if (specs z'' hz).lam0 = 0 then
            FixedFiberClean X z'' (specs z'' hz).L (specs z'' hz).U
          else if z'' = c then
            (specs z'' hz).lam0 = 1
          else
            MovingFiberClean a0 M (specs z'' hz).lam0 (specs z'' hz).L (specs z'' hz).U)) := by
  refine ⟨fun z'' w0_1 w0_2 wt1 wt2 h1 h2 hlt =>
    growing_fiber_breaks_ray X a0 M hM c z'' w0_1 w0_2 wt1 wt2 h1 h2 hlt,
    fun specs hclean =>
    constant_slope_ray_iff X a0 M c hray_not_X Z hZ_cover specs hclean⟩

/-- Concrete 4D Width-2 Witness: 2 * Delta_4 is lattice-convex and has infinitely many observers
    certified by the bi-infinite arithmetic line (k, 1, 1, 1). -/
theorem ahs_q22_width2_4d_witness :
    IsLatticeConvex twoDelta4 ∧ HasArithLine (ObsSet twoDelta4) ∧ (ObsSet twoDelta4).Infinite :=
  ⟨twoDelta4_latticeConvex, twoDelta4_arith_line, twoDelta4_infinite_obs⟩

end AHSQ22

-- Source file Q22F_Basic.lean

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

-- Source file Q22F_Poly.lean

/-!
# Rational polytopes `{ω ≥ 0, A ω = b}` are convex hulls of finitely many rational points

This replaces the appeal to the Minkowski–Weyl theorem in Section 3 of the paper:
every extreme point of a bounded rational polyhedron in standard form is rational,
there are finitely many of them, and by the Krein–Milman theorem the polyhedron is
their convex hull.
-/

namespace AHSQ22

open scoped BigOperators

section RatKernel

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- A rational matrix with a nonzero real kernel vector has a nonzero rational kernel vector. -/
theorem exists_rat_ker_of_real_ker (N : κ → n → ℚ) (θ : n → ℝ) (hθ : θ ≠ 0)
    (h : ∀ k, ∑ j, (N k j : ℝ) * θ j = 0) :
    ∃ q : n → ℚ, q ≠ 0 ∧ ∀ k, ∑ j, N k j * q j = 0 := by
  classical
  by_contra hno
  push Not at hno
  let A_Q : Matrix κ n ℚ := fun k j => N k j
  have hinj : LinearMap.ker A_Q.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hxz
    obtain ⟨k, hk⟩ := hno x hxz
    apply hk
    have hk0 : (A_Q.mulVec x) k = 0 := congrFun (LinearMap.mem_ker.mp hx) k
    simpa [A_Q, Matrix.mulVec, dotProduct] using hk0
  obtain ⟨g, hg⟩ := A_Q.mulVecLin.exists_leftInverse_of_injective hinj
  let B_Q : Matrix n κ ℚ := LinearMap.toMatrix' g
  have hBA_Q : B_Q * A_Q = 1 := by
    have h1 := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at h1
    have hAQ : LinearMap.toMatrix' A_Q.mulVecLin = A_Q := by
      ext i j; simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hAQ] at h1
    exact h1
  let A_R : Matrix κ n ℝ := A_Q.map (algebraMap ℚ ℝ)
  let B_R : Matrix n κ ℝ := B_Q.map (algebraMap ℚ ℝ)
  have hBA_R : B_R * A_R = 1 := by
    rw [← Matrix.map_mul, hBA_Q, Matrix.map_one (algebraMap ℚ ℝ) (map_zero _) (map_one _)]
  have hARθ : A_R.mulVec θ = 0 := by
    funext k
    change ∑ j, (algebraMap ℚ ℝ) (N k j) * θ j = 0
    simpa using h k
  apply hθ
  calc θ = (1 : Matrix n n ℝ).mulVec θ := (Matrix.one_mulVec θ).symm
    _ = (B_R * A_R).mulVec θ := by rw [hBA_R]
    _ = B_R.mulVec (A_R.mulVec θ) := (Matrix.mulVec_mulVec θ B_R A_R).symm
    _ = 0 := by rw [hARθ, Matrix.mulVec_zero]

end RatKernel

section Poly

variable {ι κ : Type*} [Fintype ι]

/-- Real points of the rational polyhedron `{ω ≥ 0, A ω = b}`. -/
def polyR (A : κ → ι → ℚ) (b : κ → ℚ) : Set (ι → ℝ) :=
  { ω | (∀ i, 0 ≤ ω i) ∧ ∀ k, ∑ i, (A k i : ℝ) * ω i = b k }

/-- Coordinatewise cast `ℚ^ι → ℝ^ι`. -/
def castQ (q : ι → ℚ) : ι → ℝ := fun i => (q i : ℝ)

lemma polyR_convex (A : κ → ι → ℚ) (b : κ → ℚ) : Convex ℝ (polyR A b) := by
  intro x hx y hy a c ha hc hac
  refine ⟨fun i => ?_, fun k => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hc (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : ∑ i, (A k i : ℝ) * (a * x i + c * y i) =
        a * ∑ i, (A k i : ℝ) * x i + c * ∑ i, (A k i : ℝ) * y i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [e, hx.2 k, hy.2 k]
    linear_combination (b k : ℝ) * hac

lemma polyR_isClosed (A : κ → ι → ℚ) (b : κ → ℚ) : IsClosed (polyR A b) := by
  have h1 : IsClosed {ω : ι → ℝ | ∀ i, 0 ≤ ω i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {ω : ι → ℝ | ∀ k, ∑ i, (A k i : ℝ) * ω i = b k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)) continuous_const
  exact h1.inter h2

lemma polyR_isCompact (A : κ → ι → ℚ) (b : κ → ℚ)
    (hbdd : ∀ ω ∈ polyR A b, ∀ i, ω i ≤ 1) : IsCompact (polyR A b) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi (fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1))) (polyR_isClosed A b)
  intro ω hω
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  exact fun i => ⟨hω.1 i, hbdd ω hω i⟩

/-- At an extreme point, no nonzero kernel direction of `A` is supported on the support. -/
lemma extreme_indep (A : κ → ι → ℚ) (b : κ → ℚ) {ω : ι → ℝ}
    (hω : ω ∈ (polyR A b).extremePoints ℝ)
    (δ : ι → ℝ) (hδS : ∀ i, ω i = 0 → δ i = 0) (hδA : ∀ k, ∑ i, (A k i : ℝ) * δ i = 0) :
    δ = 0 := by
  classical
  rw [mem_extremePoints] at hω
  obtain ⟨hωP, hext⟩ := hω
  by_contra hδ
  obtain ⟨i0, hi0⟩ : ∃ i0, δ i0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hδ (funext hall)
  let f : ι → ℝ := fun i => if ω i = 0 then 1 else ω i / (|δ i| + 1)
  have hf_pos : ∀ i, 0 < f i := by
    intro i
    by_cases h0 : ω i = 0
    · simp [f, h0]
    · have hpos : 0 < ω i := lt_of_le_of_ne (hωP.1 i) (Ne.symm h0)
      simp only [f, h0, ite_false]
      positivity
  let ε : ℝ := Finset.univ.inf' ⟨i0, Finset.mem_univ _⟩ f
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr (fun i _ => hf_pos i)
  have hε_le : ∀ i, ε ≤ f i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hsmall : ∀ i, ε * |δ i| ≤ ω i := by
    intro i
    by_cases h0 : ω i = 0
    · simp [hδS i h0, h0]
    · have hpos : 0 < ω i := lt_of_le_of_ne (hωP.1 i) (Ne.symm h0)
      have hfi : f i = ω i / (|δ i| + 1) := by simp [f, h0]
      have h1 := hε_le i
      rw [hfi, le_div_iff₀ (by positivity)] at h1
      nlinarith [abs_nonneg (δ i), hε_pos.le]
  have hmem : ∀ s : ℝ, |s| ≤ 1 → ω + (s * ε) • δ ∈ polyR A b := by
    intro s hs
    refine ⟨fun i => ?_, fun k => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : |s * ε * δ i| ≤ ε * |δ i| := by
        rw [abs_mul, abs_mul, abs_of_pos hε_pos]
        have := mul_le_mul_of_nonneg_right hs (mul_nonneg hε_pos.le (abs_nonneg (δ i)))
        linarith [this]
      have h2 := neg_abs_le (s * ε * δ i)
      linarith [hsmall i]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have e : ∑ i, (A k i : ℝ) * (ω i + s * ε * δ i) =
          ∑ i, (A k i : ℝ) * ω i + s * ε * ∑ i, (A k i : ℝ) * δ i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [e, hωP.2 k, hδA k, mul_zero, add_zero]
  have hx1 := hmem (-1) (by norm_num)
  have hx2 := hmem 1 (by norm_num)
  have hseg : ω ∈ openSegment ℝ (ω + ((-1) * ε) • δ) (ω + (1 * ε) • δ) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨h1, _⟩ := hext _ hx1 _ hx2 hseg
  have h3 : ((-1) * ε) • δ = 0 := by
    have := congrArg (fun v => v - ω) h1
    simpa using this
  have h4 : ((-1) * ε) * δ i0 = 0 := by
    have := congrFun h3 i0
    simpa [smul_eq_mul] using this
  rcases mul_eq_zero.mp h4 with h5 | h5
  · linarith
  · exact hi0 h5

/-- Every extreme point of `{ω ≥ 0, A ω = b}` is rational. -/
lemma extreme_rational [DecidableEq ι] [Fintype κ] (A : κ → ι → ℚ) (b : κ → ℚ) {ω : ι → ℝ}
    (hω : ω ∈ (polyR A b).extremePoints ℝ) : ∃ q : ι → ℚ, castQ q = ω := by
  classical
  have hωP : ω ∈ polyR A b := (mem_extremePoints.mp hω).1
  let N : κ ⊕ ι → Option ι → ℚ := fun r j =>
    match r, j with
    | Sum.inl k, some i => A k i
    | Sum.inl k, none => - b k
    | Sum.inr i, some i' => if i' = i ∧ ω i = 0 then 1 else 0
    | Sum.inr _, none => 0
  let θ : Option ι → ℝ := fun j =>
    match j with
    | some i => ω i
    | none => 1
  have hθ : θ ≠ 0 := by
    intro h
    have := congrFun h none
    simp [θ] at this
  have hker : ∀ r, ∑ j, (N r j : ℝ) * θ j = 0 := by
    intro r
    rcases r with k | i
    · rw [Fintype.sum_option]
      simp only [N, θ, Rat.cast_neg, mul_one]
      rw [hωP.2 k]; ring
    · rw [Fintype.sum_option]
      simp only [N, θ, Rat.cast_zero, zero_mul, zero_add]
      rw [Finset.sum_eq_single i]
      · by_cases h0 : ω i = 0
        · simp [h0]
        · simp [h0]
      · intro i' _ hi'; simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨q, hq_ne, hq_ker⟩ := exists_rat_ker_of_real_ker N θ hθ hker
  let τ : ℚ := q none
  let q' : ι → ℚ := fun i => q (some i)
  have hrowA : ∀ k, ∑ i, A k i * q' i = b k * τ := by
    intro k
    have h := hq_ker (Sum.inl k)
    rw [Fintype.sum_option] at h
    simp only [N] at h
    simp only [q', τ]
    linarith
  have hrowS : ∀ i, ω i = 0 → q' i = 0 := by
    intro i h0
    have h := hq_ker (Sum.inr i)
    rw [Fintype.sum_option] at h
    simp only [N, zero_mul, zero_add] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [h0, q'] using h
    · intro i' _ hi'; simp [hi']
    · intro h'; exact absurd (Finset.mem_univ i) h'
  by_cases hτ : τ = 0
  · exfalso
    have hδ := extreme_indep A b hω (castQ q')
      (fun i h0 => by simp [castQ, hrowS i h0])
      (fun k => by
        have h := hrowA k
        rw [hτ, mul_zero] at h
        have h' : ((∑ i, A k i * q' i : ℚ) : ℝ) = 0 := by rw [h]; simp
        push_cast at h'
        simpa [castQ] using h')
    apply hq_ne
    funext j
    rcases j with _ | i
    · exact hτ
    · have := congrFun hδ i
      simpa [castQ, q'] using this
  · refine ⟨fun i => q' i / τ, ?_⟩
    have hδ := extreme_indep A b hω (ω - castQ (fun i => q' i / τ))
      (fun i h0 => by simp [castQ, hrowS i h0, h0])
      (fun k => by
        have h := hrowA k
        have h' : ∑ i, A k i * (q' i / τ) = b k := by
          have e : ∑ i, A k i * (q' i / τ) = (∑ i, A k i * q' i) / τ := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
          rw [e, h]; field_simp
        have h'' : ((∑ i, A k i * (q' i / τ) : ℚ) : ℝ) = (b k : ℝ) := by rw [h']
        push_cast at h''
        simp only [Pi.sub_apply, castQ, mul_sub, Finset.sum_sub_distrib]
        push_cast
        rw [hωP.2 k, h'', sub_self])
    funext i
    have := congrFun hδ i
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm

lemma extreme_eq_of_support (A : κ → ι → ℚ) (b : κ → ℚ) {ω ω' : ι → ℝ}
    (hω : ω ∈ (polyR A b).extremePoints ℝ) (hω' : ω' ∈ (polyR A b).extremePoints ℝ)
    (hsupp : ∀ i, ω i = 0 ↔ ω' i = 0) : ω = ω' := by
  have hP := (mem_extremePoints.mp hω).1
  have hP' := (mem_extremePoints.mp hω').1
  have h := extreme_indep A b hω (ω - ω')
    (fun i hi => by simp [hi, (hsupp i).1 hi])
    (fun k => by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hP.2 k, hP'.2 k, sub_self])
  exact sub_eq_zero.mp h

lemma extremePoints_finite (A : κ → ι → ℚ) (b : κ → ℚ) :
    ((polyR A b).extremePoints ℝ).Finite := by
  classical
  apply Set.Finite.of_finite_image (f := fun ω : ι → ℝ => Finset.univ.filter (fun i => ω i = 0))
  · exact Set.toFinite _
  · intro ω hω ω' hω' heq
    apply extreme_eq_of_support A b hω hω'
    intro i
    have := congrArg (fun s : Finset ι => i ∈ s) heq
    simpa using this

/-- **Rational vertices.** A bounded rational polyhedron in standard form is the convex hull
of finitely many of its rational points. -/
theorem polyR_subset_convexHull_rat [DecidableEq ι] [Fintype κ] (A : κ → ι → ℚ) (b : κ → ℚ)
    (hbdd : ∀ ω ∈ polyR A b, ∀ i, ω i ≤ 1) :
    ∃ E : Finset (ι → ℚ), (∀ e ∈ E, castQ e ∈ polyR A b) ∧
      polyR A b ⊆ convexHull ℝ (castQ '' (E : Set (ι → ℚ))) := by
  classical
  have hfin := extremePoints_finite A b
  have hrat : ∀ ω ∈ (polyR A b).extremePoints ℝ, ∃ q, castQ q = ω :=
    fun ω h => extreme_rational A b h
  let g : (ι → ℝ) → (ι → ℚ) := fun ω =>
    if h : ω ∈ (polyR A b).extremePoints ℝ then Classical.choose (hrat ω h) else 0
  have hg : ∀ ω ∈ (polyR A b).extremePoints ℝ, castQ (g ω) = ω := by
    intro ω h
    have hg' : g ω = Classical.choose (hrat ω h) := by simp [g, h]
    rw [hg']
    exact Classical.choose_spec (hrat ω h)
  have himg : castQ '' ((hfin.toFinset.image g : Finset (ι → ℚ)) : Set (ι → ℚ)) =
      (polyR A b).extremePoints ℝ := by
    ext ω
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [Finset.coe_image] at he
      obtain ⟨ω', hω', rfl⟩ := he
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hω'
      rw [hg ω' hω']
      exact hω'
    · intro hω
      refine ⟨g ω, ?_, hg ω hω⟩
      rw [Finset.coe_image]
      exact ⟨ω, by rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact hω, rfl⟩
  refine ⟨hfin.toFinset.image g, ?_, ?_⟩
  · intro e he
    have he' : castQ e ∈ castQ '' ((hfin.toFinset.image g : Finset (ι → ℚ)) : Set (ι → ℚ)) :=
      ⟨e, he, rfl⟩
    rw [himg] at he'
    exact (mem_extremePoints.mp he').1
  · have hKM := closure_convexHull_extremePoints (polyR_isCompact A b hbdd) (polyR_convex A b)
    rw [(hfin.isClosed_convexHull ℝ).closure_eq] at hKM
    rw [himg, hKM]

end Poly

end AHSQ22

-- Source file Q22F_Unimod.lean

/-!
# Reduction to the minimal-subspace normal form

If `Obs(X)` is infinite, choose the least `r` such that some unimodular affine image of `X`
has infinitely many observers in `ℤ^r × {0}`.  In that normal form, `Omega` is infinite and
the minimality property `HMin` holds (otherwise an integral hyperplane could be moved onto
`ℤ^(r-1) × {0}` by a unimodular map, contradicting minimality).  The black-box `core`
then yields an arithmetic line, which is transported back to `X`.

Main result: `hasArithLine_of_core`.
-/

namespace AHSQ22

open scoped BigOperators

/-! ### 1. Euclidean reduction of an integer row vector -/

/-- Right multiplication by `transvection src dst t` adds `t * ℓ src` to the `dst` entry. -/
lemma vecMul_transvection {n : ℕ} (ℓ : Fin n → ℤ) (src dst : Fin n) (t : ℤ) (b : Fin n) :
    Matrix.vecMul ℓ (Matrix.transvection src dst t) b = ℓ b + if b = dst then t * ℓ src else 0 := by
  simp only [Matrix.transvection, Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply]
  congr 1
  simp only [Matrix.vecMul, dotProduct, Matrix.single_apply]
  by_cases hb : b = dst
  · subst hb
    simp [mul_comm]
  · have hb' : ¬ dst = b := fun h => hb h.symm
    simp [hb, hb']

/-- The transvection `src → dst` (with `src ≠ dst`) as a unit of the matrix ring. -/
def shearUnit {n : ℕ} (src dst : Fin n) (h : src ≠ dst) (t : ℤ) :
    (Matrix (Fin n) (Fin n) ℤ)ˣ where
  val := Matrix.transvection src dst t
  inv := Matrix.transvection src dst (-t)
  val_inv := by
    rw [Matrix.transvection_mul_transvection_same src dst h, add_neg_cancel,
      Matrix.transvection_zero]
  inv_val := by
    rw [Matrix.transvection_mul_transvection_same src dst h, neg_add_cancel,
      Matrix.transvection_zero]

lemma shearUnit_val {n : ℕ} (src dst : Fin n) (h : src ≠ dst) (t : ℤ) :
    ((shearUnit src dst h t : (Matrix (Fin n) (Fin n) ℤ)ˣ) : Matrix (Fin n) (Fin n) ℤ) =
      Matrix.transvection src dst t := rfl

/-- Euclid's algorithm by column operations: every nonzero `ℓ ∈ ℤ^(n+1)` is carried by an
invertible integer matrix to `g • e_last` with `g ≠ 0`.  Strong induction on `∑ |ℓ i|`. -/
lemma exists_unit_vecMul_eq_single (n : ℕ) (N : ℕ) :
    ∀ ℓ : Fin (n + 1) → ℤ, ∑ i, (ℓ i).natAbs = N → ℓ ≠ 0 →
      ∃ (V : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) (g : ℤ), g ≠ 0 ∧
        Matrix.vecMul ℓ (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) =
          Pi.single (Fin.last n) g := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro ℓ hN hℓ
  by_cases hA : ∃ i j, i ≠ j ∧ ℓ i ≠ 0 ∧ ℓ j ≠ 0
  · -- two nonzero entries: subtract the smaller from the larger
    have key : ∀ i j : Fin (n + 1), i ≠ j → ℓ j ≠ 0 → (ℓ j).natAbs ≤ (ℓ i).natAbs →
        ∃ (V : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) (g : ℤ), g ≠ 0 ∧
          Matrix.vecMul ℓ (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) =
            Pi.single (Fin.last n) g := by
      intro i j hij hj hle
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (ℓ i + t * ℓ j).natAbs < (ℓ i).natAbs := by
        rcases lt_or_gt_of_ne hj with h | h <;> rcases le_or_gt 0 (ℓ i) with h' | h'
        all_goals first
          | exact ⟨1, by omega⟩
          | exact ⟨-1, by omega⟩
      have hji : j ≠ i := fun h => hij h.symm
      obtain ⟨ℓ', hℓ'def⟩ : ∃ ℓ' : Fin (n + 1) → ℤ,
          ℓ' = Matrix.vecMul ℓ (Matrix.transvection j i t) := ⟨_, rfl⟩
      have hℓ' : ∀ b, ℓ' b = ℓ b + if b = i then t * ℓ j else 0 := by
        intro b
        rw [hℓ'def]
        exact vecMul_transvection ℓ j i t b
      have hlt : ∑ b, (ℓ' b).natAbs < N := by
        rw [← hN]
        apply Finset.sum_lt_sum
        · intro b _
          rw [hℓ']
          by_cases hb : b = i
          · subst hb
            simpa using ht.le
          · simp [hb]
        · exact ⟨i, Finset.mem_univ _, by rw [hℓ']; simpa using ht⟩
      have hne : ℓ' ≠ 0 := by
        intro h0
        have h1 := congrFun h0 j
        rw [hℓ'] at h1
        simp [hji] at h1
        exact hj h1
      obtain ⟨V, g, hg, hV⟩ := ih _ hlt ℓ' rfl hne
      refine ⟨shearUnit j i hji t * V, g, hg, ?_⟩
      rw [Units.val_mul, ← Matrix.vecMul_vecMul, shearUnit_val, ← hℓ'def]
      exact hV
    obtain ⟨i, j, hij, hi, hj⟩ := hA
    rcases le_total (ℓ j).natAbs (ℓ i).natAbs with h | h
    · exact key i j hij hj h
    · exact key j i (fun h' => hij h'.symm) hi h
  · -- exactly one nonzero entry `k`: move it to the last place
    push Not at hA
    obtain ⟨k, hk⟩ : ∃ k, ℓ k ≠ 0 := by
      by_contra h
      push Not at h
      exact hℓ (funext h)
    have hz : ∀ b, b ≠ k → ℓ b = 0 := fun b hb => hA k b (fun h => hb h.symm) hk
    by_cases hkl : k = Fin.last n
    · subst hkl
      refine ⟨1, ℓ (Fin.last n), hk, ?_⟩
      rw [Units.val_one, Matrix.vecMul_one]
      funext b
      by_cases hb : b = Fin.last n
      · subst hb
        rw [Pi.single_eq_same]
      · rw [hz b hb, Pi.single_eq_of_ne hb]
    · have hlk : Fin.last n ≠ k := fun h => hkl h.symm
      refine ⟨shearUnit k (Fin.last n) hkl 1 * shearUnit (Fin.last n) k hlk (-1),
        ℓ k, hk, ?_⟩
      rw [Units.val_mul, ← Matrix.vecMul_vecMul, shearUnit_val, shearUnit_val]
      funext b
      have hlast : ℓ (Fin.last n) = 0 := hz _ hlk
      simp only [vecMul_transvection]
      by_cases hbk : b = k
      · subst hbk
        rw [Pi.single_eq_of_ne hkl]
        simp [hkl, hlast]
      · by_cases hbl : b = Fin.last n
        · subst hbl
          rw [Pi.single_eq_same]
          simp [hlast, hlk]
        · rw [Pi.single_eq_of_ne hbl]
          simp [hbk, hbl, hz b hbk]

/-- Unimodular completion: a nonzero `ℓ ∈ ℤ^(n+1)` is `g` times the last row of a unimodular
matrix `U`. -/
lemma exists_unimod_row (n : ℕ) (ℓ : Fin (n + 1) → ℤ) (hℓ : ℓ ≠ 0) :
    ∃ (U Uinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (g : ℤ), g ≠ 0 ∧ U * Uinv = 1 ∧
      Uinv * U = 1 ∧ ∀ j, ℓ j = g * U (Fin.last n) j := by
  obtain ⟨V, g, hg, hV⟩ := exists_unit_vecMul_eq_single n _ ℓ rfl hℓ
  refine ⟨((V⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
    (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ), g, hg, Units.inv_mul V, Units.mul_inv V, ?_⟩
  have hback : Matrix.vecMul (Matrix.vecMul ℓ (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ))
      ((V⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) = ℓ := by
    rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  rw [hV, Matrix.single_vecMul] at hback
  intro j
  rw [← hback]
  simp [Matrix.row_apply]

/-! ### 2. Composition, identity and block unimodular maps -/

namespace UnimodularAffine

/-- Composition `S ∘ T` of unimodular affine maps. -/
def compose {d : ℕ} (S T : UnimodularAffine d) : UnimodularAffine d where
  mat := S.mat * T.mat
  inv := T.inv * S.inv
  shift := S.applyI T.shift
  mul_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T.mat, T.mul_inv, Matrix.one_mul, S.mul_inv]
  inv_mul := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.inv, S.inv_mul, Matrix.one_mul, T.inv_mul]

lemma applyI_compose {d : ℕ} (S T : UnimodularAffine d) (x : IntPt d) :
    (S.compose T).applyI x = S.applyI (T.applyI x) := by
  funext i
  simp only [applyI, compose, Matrix.mul_apply]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]
  ring

/-- The identity unimodular affine map. -/
def ident (d : ℕ) : UnimodularAffine d where
  mat := 1
  inv := 1
  shift := 0
  mul_inv := by simp
  inv_mul := by simp

lemma ident_applyI (d : ℕ) (x : IntPt d) : (ident d).applyI x = x := by
  funext i
  simp [applyI, ident, Matrix.one_apply]

/-- Block map on `ℤ^(r+m)`: `(x', x'') ↦ (U x' + s, x'')`. -/
def block {r m : ℕ} (U Uinv : Matrix (Fin r) (Fin r) ℤ) (h1 : U * Uinv = 1)
    (h2 : Uinv * U = 1) (s : IntPt r) : UnimodularAffine (r + m) where
  mat := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks U 0 0 (1 : Matrix (Fin m) (Fin m) ℤ))
  inv := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks Uinv 0 0 (1 : Matrix (Fin m) (Fin m) ℤ))
  shift := joinI s 0
  mul_inv := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    simp [h1]
  inv_mul := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    simp [h2]

lemma block_applyI_joinI {r m : ℕ} (U Uinv : Matrix (Fin r) (Fin r) ℤ) (h1 : U * Uinv = 1)
    (h2 : Uinv * U = 1) (s : IntPt r) (yb : IntPt r) :
    (block (m := m) U Uinv h1 h2 s).applyI (joinI yb 0) =
      joinI (fun i => (∑ j, U i j * yb j) + s i) 0 := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [applyI, block, Fin.sum_univ_add, joinI, Matrix.reindex_apply]
  · simp [applyI, block, Fin.sum_univ_add, joinI, Matrix.reindex_apply]

end UnimodularAffine

/-! ### 3. The minimal coordinate subspace and the reduction to `core` -/

/-- Observers of `T X` whose coordinates with index `≥ r` all vanish. -/
def lowObs {d : ℕ} (X : Finset (IntPt d)) (T : UnimodularAffine d) (r : ℕ) : Set (IntPt d) :=
  { y | y ∈ ObsSet (X.image T.applyI) ∧ ∀ i : Fin d, r ≤ i.val → y i = 0 }

lemma mem_lowObs {d : ℕ} (X : Finset (IntPt d)) (T : UnimodularAffine d) (r : ℕ) (y : IntPt d) :
    y ∈ lowObs X T r ↔ IsObserver (X.image T.applyI) y ∧ ∀ i : Fin d, r ≤ i.val → y i = 0 :=
  Iff.rfl

theorem hasArithLine_of_core
    (core : ∀ (r m : ℕ) (Y : Finset (IntPt (r + m))), 0 < r →
      (Omega Y).Infinite → HMin Y → HasArithLine (ObsSet Y))
    {d : ℕ} (X : Finset (IntPt d)) (hinf : (ObsSet X).Infinite) :
    HasArithLine (ObsSet X) := by
  classical
  have hd : ∃ T : UnimodularAffine d, (lowObs X T d).Infinite := by
    refine ⟨UnimodularAffine.ident d, hinf.mono ?_⟩
    intro y hy
    rw [mem_lowObs]
    refine ⟨?_, fun i hi => absurd i.isLt (not_lt.mpr hi)⟩
    have hid : (UnimodularAffine.ident d).applyI = id :=
      funext (UnimodularAffine.ident_applyI d)
    rw [hid, Finset.image_id]
    exact hy
  have hex : ∃ r, ∃ T : UnimodularAffine d, (lowObs X T r).Infinite := ⟨d, hd⟩
  obtain ⟨r, ⟨T, hT⟩, hmin, hrd⟩ : ∃ r, (∃ T : UnimodularAffine d, (lowObs X T r).Infinite) ∧
      (∀ r' < r, ¬ ∃ T : UnimodularAffine d, (lowObs X T r').Infinite) ∧ r ≤ d :=
    ⟨Nat.find hex, Nat.find_spec hex, fun r' h => Nat.find_min hex h, Nat.find_min' hex hd⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = r + m := ⟨d - r, by omega⟩
  have hr0 : r ≠ 0 := by
    intro h0
    apply hT
    apply (Set.finite_singleton (0 : IntPt (r + m))).subset
    intro y hy
    exact funext fun i => hy.2 i (by omega)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  -- the normal form
  obtain ⟨Y, hY⟩ : ∃ Y : Finset (IntPt (n + 1 + m)), Y = X.image T.applyI := ⟨_, rfl⟩
  -- `Omega Y` is infinite
  have hOmega : (Omega Y).Infinite := by
    intro hfin
    apply hT
    apply (hfin.image (fun yb => joinI yb (0 : IntPt m))).subset
    intro y hy
    rw [mem_lowObs] at hy
    have hy0 : joinI (splitL y) (0 : IntPt m) = y := by
      conv_rhs => rw [← joinI_split y]
      congr 1
      funext j
      exact (hy.2 _ (by rw [Fin.val_natAdd]; omega)).symm
    refine ⟨splitL y, ?_, hy0⟩
    show IsObserver Y (joinI (splitL y) 0)
    rw [hy0, hY]
    exact hy.1
  -- minimality `HMin Y`
  have hH : HMin Y := by
    intro ℓ hℓ c
    by_contra hA
    have hA' : Set.Infinite { yb | yb ∈ Omega Y ∧ dotI ℓ yb = c } := hA
    obtain ⟨U, Uinv, g, hg, h1, h2, hℓU⟩ := exists_unimod_row n ℓ hℓ
    have hdot : ∀ yb : IntPt (n + 1), dotI ℓ yb = g * ∑ j, U (Fin.last n) j * yb j := by
      intro yb
      unfold dotI
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [hℓU j]; ring)
    obtain ⟨yb0, hyb0⟩ := hA'.nonempty
    obtain ⟨c', hc'⟩ : ∃ c' : ℤ, c' = ∑ j, U (Fin.last n) j * yb0 j := ⟨_, rfl⟩
    have hc : c = g * c' := by rw [← hyb0.2, hdot, hc']
    have hrow : ∀ yb, yb ∈ { yb | yb ∈ Omega Y ∧ dotI ℓ yb = c } →
        ∑ j, U (Fin.last n) j * yb j = c' := by
      intro yb hyb
      apply mul_left_cancel₀ hg
      rw [← hdot, hyb.2, hc]
    obtain ⟨B, hB⟩ : ∃ B : UnimodularAffine (n + 1 + m),
        B = UnimodularAffine.block U Uinv h1 h2 (Pi.single (Fin.last n) (-c')) := ⟨_, rfl⟩
    have hinj : Set.InjOn (fun yb : IntPt (n + 1) => B.applyI (joinI yb 0))
        { yb | yb ∈ Omega Y ∧ dotI ℓ yb = c } := by
      intro a _ b _ hab
      have h3 := congrArg splitL (B.applyI_injective hab)
      simpa only [splitL_joinI] using h3
    apply hmin n (Nat.lt_succ_self n)
    refine ⟨B.compose T, (hA'.image hinj).mono ?_⟩
    rintro _ ⟨yb, hyb, rfl⟩
    rw [mem_lowObs]
    refine ⟨?_, ?_⟩
    · have hobs := (B.isObserver_iff_map Y (joinI yb 0)).mp hyb.1
      have himg : Y.image B.applyI = X.image (B.compose T).applyI := by
        rw [hY, Finset.image_image]
        congr 1
        funext x
        exact (UnimodularAffine.applyI_compose B T x).symm
      rw [← himg]
      exact hobs
    · intro i hi
      show B.applyI (joinI yb 0) i = 0
      rw [hB, UnimodularAffine.block_applyI_joinI]
      revert hi
      refine Fin.addCases (fun i hi => ?_) (fun j _ => ?_) i
      · have hlt := i.isLt
        rw [Fin.val_castAdd] at hi
        have hil : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
        subst hil
        simp only [joinI, Fin.addCases_left, Pi.single_eq_same]
        rw [hrow yb hyb]
        ring
      · simp [joinI]
  -- apply the core theorem and transport back
  have hline := core (n + 1) m Y (Nat.succ_pos n) hOmega hH
  rw [hY] at hline
  exact (UnimodularAffine.hasArithLine_iff_map T X).mpr hline

end AHSQ22

-- Source file Q22F_Slice.lean

/-!
# Slices of `conv(Y ∪ {(ȳ,0)})` and their relations (Section 3 of the paper)

Everything is phrased at the level of the feasible weights `(w₀, (w_x)_{x∈Y})` of a slice
`z''`; the finitely many rational vertices of the weight polytope (module `Q22F_Poly`)
enter only through the structure `SliceVerts`.
-/

namespace AHSQ22

open scoped BigOperators

/-! ### Convex hull bridge -/

lemma inConvHull_iff_mem_convexHull {d : ℕ} (S : Finset (RealPt d)) (z : RealPt d) :
    InConvHull S z ↔ z ∈ convexHull ℝ (S : Set (RealPt d)) := by
  rw [Finset.mem_convexHull]
  constructor
  · rintro ⟨w, hw0, hw1, hwc⟩
    refine ⟨w, hw0, hw1, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id]
    exact hwc i
  · rintro ⟨w, hw0, hw1, hwc⟩
    refine ⟨w, hw0, hw1, fun i => ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hwc
    have := congrFun hwc i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id] using this

lemma castQ_injective {ι : Type*} : Function.Injective (castQ : (ι → ℚ) → ι → ℝ) := by
  intro q1 q2 h
  funext i
  have := congrFun h i
  simpa [castQ] using this

lemma dotR_lin {d : ℕ} (a1 a2 : ℝ) (u1 u2 p : RealPt d) :
    dotR (a1 • u1 + a2 • u2) p = a1 * dotR u1 p + a2 * dotR u2 p := by
  simp only [dotR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

lemma dotR_coePt {d : ℕ} (b x : IntPt d) : dotR (coePt b) (coePt x) = (dotI b x : ℝ) := by
  simp [dotR, dotI, coePt]

lemma dotR_zero_left {d : ℕ} (p : RealPt d) : dotR 0 p = 0 := by
  simp [dotR]

section Slice

variable {r m : ℕ} (Y : Finset (IntPt (r + m)))

/-- Feasible weights `(w₀, w)` for the slice at height `z''`. -/
def Feas (z'' : IntPt m) (w0 : ℝ) (wt : IntPt (r + m) → ℝ) : Prop :=
  0 ≤ w0 ∧ (∀ x ∈ Y, 0 ≤ wt x) ∧ w0 + ∑ x ∈ Y, wt x = 1 ∧
    ∀ j : Fin m, ∑ x ∈ Y, wt x * (splitR x j : ℝ) = (z'' j : ℝ)

/-- The slice at height `z''` is nonempty. -/
def Feasible (z'' : IntPt m) : Prop := ∃ w0 wt, Feas Y z'' w0 wt

/-- Pure translate: the apex weight is constant on the feasible weights. -/
def Translate (z'' : IntPt m) : Prop := ∃ l0 : ℝ, ∀ w0 wt, Feas Y z'' w0 wt → w0 = l0

/-- `(u, α)` is a relation of the slice with value `γ`: the affine functional is constant. -/
def IsRelR (z'' : IntPt m) (u : RealPt r) (α γ : ℝ) : Prop :=
  ∀ w0 wt, Feas Y z'' w0 wt → ∑ x ∈ Y, wt x * dotR u (coePt (splitL x)) + w0 * α = γ

/-- Integral relation directions `b` of the slice. -/
def IntRel (z'' : IntPt m) (b : IntPt r) : Prop := ∃ α γ : ℝ, IsRelR Y z'' (coePt b) α γ

/-- All `2 × 2` minors of `b, b'` vanish. -/
def Parallel (b b' : IntPt r) : Prop := ∀ i j, b i * b' j = b j * b' i

/-- All integral relation directions of the slice are pairwise parallel. -/
def Rank1 (z'' : IntPt m) : Prop :=
  ∀ b b', IntRel Y z'' b → IntRel Y z'' b' → Parallel b b'

variable {Y}

lemma Feas.wt_le_one {z'' : IntPt m} {w0 : ℝ} {wt : IntPt (r + m) → ℝ}
    (h : Feas Y z'' w0 wt) : ∀ x ∈ Y, wt x ≤ 1 := by
  intro x hx
  have h1 : wt x ≤ ∑ y ∈ Y, wt y := Finset.single_le_sum (fun y hy => h.2.1 y hy) hx
  linarith [h.1, h.2.2.1]

lemma feas_zero_one : Feas Y (0 : IntPt m) 1 (fun _ => 0) := by
  refine ⟨zero_le_one, fun _ _ => le_refl 0, by simp, fun j => by simp⟩

lemma isRelR_lin {z'' : IntPt m} {u1 u2 : RealPt r} {α1 α2 γ1 γ2 : ℝ}
    (h1 : IsRelR Y z'' u1 α1 γ1) (h2 : IsRelR Y z'' u2 α2 γ2) (a1 a2 : ℝ) :
    IsRelR Y z'' (a1 • u1 + a2 • u2) (a1 * α1 + a2 * α2) (a1 * γ1 + a2 * γ2) := by
  intro w0 wt hf
  have e1 := h1 w0 wt hf
  have e2 := h2 w0 wt hf
  have hsum : ∑ x ∈ Y, wt x * dotR (a1 • u1 + a2 • u2) (coePt (splitL x)) =
      a1 * ∑ x ∈ Y, wt x * dotR u1 (coePt (splitL x)) +
        a2 * ∑ x ∈ Y, wt x * dotR u2 (coePt (splitL x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [dotR_lin]
    ring
  rw [hsum]
  linear_combination a1 * e1 + a2 * e2

lemma coePt_lin {d : ℕ} (n1 n2 : ℤ) (b1 b2 : IntPt d) :
    coePt (n1 • b1 + n2 • b2) = (n1 : ℝ) • coePt b1 + (n2 : ℝ) • coePt b2 := by
  funext i
  simp [coePt]

lemma intRel_lin {z'' : IntPt m} {b1 b2 : IntPt r} (h1 : IntRel Y z'' b1) (h2 : IntRel Y z'' b2)
    (n1 n2 : ℤ) : IntRel Y z'' (n1 • b1 + n2 • b2) := by
  obtain ⟨α1, γ1, e1⟩ := h1
  obtain ⟨α2, γ2, e2⟩ := h2
  refine ⟨(n1 : ℝ) * α1 + (n2 : ℝ) * α2, (n1 : ℝ) * γ1 + (n2 : ℝ) * γ2, ?_⟩
  rw [coePt_lin]
  exact isRelR_lin e1 e2 (n1 : ℝ) (n2 : ℝ)

lemma translate_of_isRelR_zero {z'' : IntPt m} {α γ : ℝ} (h : IsRelR Y z'' 0 α γ) (hα : α ≠ 0) :
    Translate Y z'' := by
  refine ⟨γ / α, fun w0 wt hf => ?_⟩
  have e := h w0 wt hf
  simp only [dotR_zero_left, mul_zero, Finset.sum_const_zero, zero_add] at e
  field_simp
  linarith

/-! ### Parallel integral vectors -/

lemma parallel_orth_eq_zero {b u : IntPt r} (hp : Parallel b u) (horth : dotI b u = 0)
    (hu : u ≠ 0) : b = 0 := by
  obtain ⟨k0, hk0⟩ : ∃ k0, u k0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  have hsq : 0 < ∑ i, u i * u i := by
    apply lt_of_lt_of_le (mul_self_pos.mpr hk0)
    exact Finset.single_le_sum (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ k0)
  have key : (∑ i, b i * u i) * u k0 = b k0 * ∑ i, u i * u i := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have := hp i k0
    linear_combination u i * this
  have hdot : ∑ i, b i * u i = 0 := by simpa [dotI] using horth
  rw [hdot, zero_mul] at key
  have hbk0 : b k0 = 0 := by
    rcases mul_eq_zero.mp key.symm with h | h
    · exact h
    · linarith
  funext i
  have := hp i k0
  rw [hbk0, zero_mul] at this
  exact (mul_eq_zero.mp this).resolve_right hk0

lemma ne_zero_of_not_parallel_left {b1 b2 : IntPt r} (h : ¬Parallel b1 b2) : b1 ≠ 0 := by
  rintro rfl
  exact h (fun i j => by simp)

lemma ne_zero_of_not_parallel_right {b1 b2 : IntPt r} (h : ¬Parallel b1 b2) : b2 ≠ 0 := by
  rintro rfl
  exact h (fun i j => by simp)

lemma dotI_combo (b1 b2 w : IntPt r) :
    dotI (dotI b2 w • b1 + (-dotI b1 w) • b2) w = 0 := by
  simp only [dotI, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

lemma combo_zero_imp {b1 b2 w : IntPt r} (h : ¬Parallel b1 b2)
    (hl : dotI b2 w • b1 + (-dotI b1 w) • b2 = 0) : dotI b1 w = 0 := by
  have hcoord : ∀ k, dotI b2 w * b1 k = dotI b1 w * b2 k := by
    intro k
    have := congrFun hl k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith
  obtain ⟨i, j, hij⟩ : ∃ i j, b1 i * b2 j ≠ b1 j * b2 i := by
    by_contra hc
    push Not at hc
    exact h hc
  have h2 : dotI b2 w = 0 := by
    have e : dotI b2 w * (b1 i * b2 j - b1 j * b2 i) = 0 := by
      linear_combination b2 j * hcoord i - b2 i * hcoord j
    rcases mul_eq_zero.mp e with e | e
    · exact e
    · exact absurd (sub_eq_zero.mp e) hij
  obtain ⟨k, hk⟩ : ∃ k, b2 k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ne_zero_of_not_parallel_right h (funext hc)
  have := hcoord k
  rw [h2, zero_mul] at this
  exact (mul_eq_zero.mp this.symm).resolve_right hk

/-! ### Rational vertices of the weight polytope -/

variable (Y) in
/-- Finitely many rational feasible weights whose convex hull contains every feasible weight. -/
structure SliceVerts (z'' : IntPt m) where
  s : ℕ
  hs : 0 < s
  lam : Fin s → ℚ
  cw : Fin s → IntPt (r + m) → ℚ
  feas : ∀ i, Feas Y z'' (lam i : ℝ) (fun x => (cw i x : ℝ))
  decomp : ∀ w0 wt, Feas Y z'' w0 wt → ∃ μ : Fin s → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧
    w0 = ∑ i, μ i * (lam i : ℝ) ∧ ∀ x ∈ Y, wt x = ∑ i, μ i * (cw i x : ℝ)

theorem exists_sliceVerts (z'' : IntPt m) (hfe : Feasible Y z'') : Nonempty (SliceVerts Y z'') := by
  classical
  let A : Option (Fin m) → Option {x // x ∈ Y} → ℚ := fun k i =>
    Option.elim k 1 (fun j => Option.elim i 0 (fun x => (splitR x.1 j : ℚ)))
  let b : Option (Fin m) → ℚ := fun k => Option.elim k 1 (fun j => (z'' j : ℚ))
  let toω : ℝ → (IntPt (r + m) → ℝ) → Option {x // x ∈ Y} → ℝ := fun w0 wt i =>
    Option.elim i w0 (fun x => wt x.1)
  have hto : ∀ w0 wt, Feas Y z'' w0 wt → toω w0 wt ∈ polyR A b := by
    intro w0 wt hf
    refine ⟨fun i => ?_, fun k => ?_⟩
    · rcases i with _ | x
      · exact hf.1
      · exact hf.2.1 x.1 x.2
    · rcases k with _ | j
      · rw [Fintype.sum_option]
        simp only [A, b, toω, Option.elim, Rat.cast_one, one_mul]
        rw [Finset.sum_coe_sort Y (fun x => wt x)]
        exact hf.2.2.1
      · rw [Fintype.sum_option]
        simp only [A, b, toω, Option.elim, Rat.cast_zero, zero_mul, zero_add, Rat.cast_intCast]
        rw [Finset.sum_coe_sort Y (fun x => (splitR x j : ℝ) * wt x)]
        rw [← hf.2.2.2 j]
        apply Finset.sum_congr rfl
        intro x _
        ring
  have hof : ∀ ω ∈ polyR A b,
      Feas Y z'' (ω none) (fun x => if h : x ∈ Y then ω (some ⟨x, h⟩) else 0) := by
    intro ω hω
    have hrow : ∀ k, ∑ i, (A k i : ℝ) * ω i = b k := hω.2
    have hsumY : ∀ g : IntPt (r + m) → ℝ,
        ∑ x ∈ Y, (if h : x ∈ Y then ω (some ⟨x, h⟩) else 0) * g x =
          ∑ x : {x // x ∈ Y}, ω (some x) * g x.1 := by
      intro g
      rw [← Finset.sum_coe_sort Y]
      apply Finset.sum_congr rfl
      intro x _
      simp [x.2]
    refine ⟨hω.1 none, fun x hx => ?_, ?_, fun j => ?_⟩
    · simp only [hx, dite_true]
      exact hω.1 _
    · have h0 := hrow none
      rw [Fintype.sum_option] at h0
      simp only [A, b, Option.elim, Rat.cast_one, one_mul] at h0
      have e := hsumY (fun _ => 1)
      simp only [mul_one] at e
      rw [e]
      exact h0
    · have hj := hrow (some j)
      rw [Fintype.sum_option] at hj
      simp only [A, b, Option.elim, Rat.cast_zero, zero_mul, zero_add, Rat.cast_intCast] at hj
      rw [hsumY (fun x => (splitR x j : ℝ)), ← hj]
      apply Finset.sum_congr rfl
      intro x _
      ring
  have hbdd : ∀ ω ∈ polyR A b, ∀ i, ω i ≤ 1 := by
    intro ω hω i
    have h0 := hω.2 none
    simp only [A, b, Option.elim, Rat.cast_one, one_mul] at h0
    have h1 : ω i ≤ ∑ j, ω j := Finset.single_le_sum (fun j _ => hω.1 j) (Finset.mem_univ i)
    linarith
  obtain ⟨E, hE, hsub⟩ := polyR_subset_convexHull_rat A b hbdd
  obtain ⟨w00, wt0, hf0⟩ := hfe
  have hEne : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with h | h
    · exfalso
      have := hsub (hto w00 wt0 hf0)
      rw [h, Finset.coe_empty, Set.image_empty, convexHull_empty] at this
      exact this
    · exact h
  let s := E.card
  have hs : 0 < s := Finset.card_pos.mpr hEne
  let ev : Fin s → Option {x // x ∈ Y} → ℚ := fun i => (E.equivFin.symm i).1
  have hev : ∀ i, ev i ∈ E := fun i => (E.equivFin.symm i).2
  let lam : Fin s → ℚ := fun i => ev i none
  let cw : Fin s → IntPt (r + m) → ℚ := fun i x => if h : x ∈ Y then ev i (some ⟨x, h⟩) else 0
  have hcw : ∀ i, (fun x => (cw i x : ℝ)) =
      (fun x => if h : x ∈ Y then castQ (ev i) (some ⟨x, h⟩) else 0) := by
    intro i
    funext x
    by_cases h : x ∈ Y <;> simp [cw, h, castQ]
  have hsumE : ∀ g : (Option {x // x ∈ Y} → ℝ) → ℝ,
      ∑ y ∈ E.image castQ, g y = ∑ i : Fin s, g (castQ (ev i)) := by
    intro g
    rw [Finset.sum_image (fun a _ b _ h => castQ_injective h)]
    rw [← Finset.sum_coe_sort E]
    exact (Equiv.sum_comp E.equivFin.symm (fun e => g (castQ e.1))).symm
  refine ⟨⟨s, hs, lam, cw, fun i => ?_, fun w0 wt hf => ?_⟩⟩
  · rw [hcw i]
    exact hof _ (hE _ (hev i))
  · have hmem := hsub (hto w0 wt hf)
    rw [← Finset.coe_image, Finset.mem_convexHull] at hmem
    obtain ⟨ν, hν0, hν1, hνc⟩ := hmem
    rw [Finset.centerMass_eq_of_sum_1 _ _ hν1] at hνc
    have hcoord : ∀ k, toω w0 wt k = ∑ i : Fin s, ν (castQ (ev i)) * castQ (ev i) k := by
      intro k
      rw [← hνc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id]
      exact hsumE (fun y => ν y * y k)
    refine ⟨fun i => ν (castQ (ev i)), fun i => hν0 _ (Finset.mem_image_of_mem _ (hev i)),
      ?_, ?_, fun x hx => ?_⟩
    · rw [← hν1]
      exact (hsumE ν).symm
    · have := hcoord none
      simpa [toω, castQ, lam] using this
    · have := hcoord (some ⟨x, hx⟩)
      simpa [toω, castQ, cw, hx] using this

end Slice

end AHSQ22

-- Source file Q22F_Flat.lean

/-!
# Width bounds for the slices (Lemmas 2.2, 2.3 and 3.1 of the paper, and their consequences)
-/

namespace AHSQ22

open scoped BigOperators

/-- Clearing denominators of a rational vector. -/
lemma exists_int_scale {n : Type*} [Fintype n] (q : n → ℚ) :
    ∃ (D : ℕ) (b : n → ℤ), 0 < D ∧ ∀ k, (b k : ℚ) = D * q k := by
  classical
  refine ⟨∏ k, (q k).den, fun k => (q k).num * (((∏ k', (q k').den) / (q k).den : ℕ) : ℤ),
    Finset.prod_pos (fun k _ => (q k).den_pos), fun k => ?_⟩
  have hdvd : (q k).den ∣ ∏ k', (q k').den := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have hden : ((q k).den : ℚ) ≠ 0 := by exact_mod_cast (q k).den_nz
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [Nat.cast_div hdvd hden]
  conv_rhs => rw [← Rat.num_div_den (q k)]
  field_simp

lemma dotR_smul {d : ℕ} (a : ℝ) (u p : RealPt d) : dotR (a • u) p = a * dotR u p := by
  simp [dotR, Finset.mul_sum, mul_assoc]

/-- Real join of two real points. -/
def joinR {r m : ℕ} (p : RealPt r) (q : RealPt m) : RealPt (r + m) := Fin.addCases p q

lemma coePt_joinI {r m : ℕ} (a : IntPt r) (b : IntPt m) :
    coePt (joinI a b) = joinR (coePt a) (coePt b) := by
  funext i
  induction i using Fin.addCases with
  | left k => simp [coePt, joinI, joinR]
  | right j => simp [coePt, joinI, joinR]

section Verts

variable {r m : ℕ} {Y : Finset (IntPt (r + m))}

/-- A bounded set of integral `(u, u·ȳ)` with `u ≠ 0` puts only finitely many observers in play. -/
theorem finite_of_bounded_rel (hmin : HMin Y) (S : Set (IntPt r)) (K : ℝ)
    (h : ∀ yb ∈ S, yb ∈ Omega Y ∧ ∃ u : IntPt r, u ≠ 0 ∧ (∀ k, |(u k : ℝ)| ≤ K) ∧
      |(dotI u yb : ℝ)| ≤ K) :
    S.Finite := by
  classical
  let N : ℤ := ⌈K⌉
  have bound : ∀ z : ℤ, |(z : ℝ)| ≤ K → -N ≤ z ∧ z ≤ N := by
    intro z hz
    have h1 := abs_le.mp hz
    have hK : K ≤ (N : ℝ) := Int.le_ceil K
    constructor
    · have : (-(N : ℝ)) ≤ (z : ℝ) := by linarith
      exact_mod_cast this
    · have : (z : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
  let U : Finset (IntPt r) := (Fintype.piFinset fun _ => Finset.Icc (-N) N).filter (· ≠ 0)
  let Cs : Finset ℤ := Finset.Icc (-N) N
  have hsub : S ⊆ ⋃ u ∈ (U : Set (IntPt r)), ⋃ c ∈ (Cs : Set ℤ),
      {yb | yb ∈ Omega Y ∧ dotI u yb = c} := by
    intro yb hyb
    obtain ⟨hΩ, u, hu, hk, hd⟩ := h yb hyb
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, exists_prop]
    refine ⟨u, ?_, dotI u yb, ?_, hΩ, rfl⟩
    · simp only [U, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      exact ⟨fun k => bound _ (hk k), hu⟩
    · simp only [Cs, Finset.mem_Icc]
      exact bound _ hd
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.biUnion (Finset.finite_toSet U) (fun u hu => ?_)
  refine Set.Finite.biUnion (Finset.finite_toSet Cs) (fun c _ => ?_)
  exact hmin u (Finset.mem_filter.mp hu).2 c

variable {z'' : IntPt m} (V : SliceVerts Y z'')

namespace SliceVerts

/-- The base vertex index. -/
def i0 : Fin V.s := ⟨0, V.hs⟩

/-- Rational points `c_i = Σ_x w^{(i)}_x x'`. -/
def cQ (i : Fin V.s) : RatPt r := fun k => ∑ x ∈ Y, V.cw i x * (splitL x k : ℚ)

/-- Real points `c_i`. -/
def c (i : Fin V.s) : RealPt r := fun k => ((V.cQ i k : ℚ) : ℝ)

/-- Real apex weights `λ_i`. -/
def lamR (i : Fin V.s) : ℝ := (V.lam i : ℝ)

lemma c_apply (i : Fin V.s) (k : Fin r) :
    V.c i k = ∑ x ∈ Y, (V.cw i x : ℝ) * (splitL x k : ℝ) := by
  simp [c, cQ]

/-- The vertex relation subspace `V_{z''}`, as a predicate. -/
def VRel (u : RealPt r) (α : ℝ) : Prop :=
  ∀ i j, dotR u (V.c i) + α * V.lamR i = dotR u (V.c j) + α * V.lamR j

lemma relVal_vertex (u : RealPt r) (α : ℝ) (i : Fin V.s) :
    ∑ x ∈ Y, (V.cw i x : ℝ) * dotR u (coePt (splitL x)) + (V.lam i : ℝ) * α =
      dotR u (V.c i) + α * V.lamR i := by
  have h : ∑ x ∈ Y, (V.cw i x : ℝ) * dotR u (coePt (splitL x)) = dotR u (V.c i) := by
    simp only [dotR, c_apply, coePt, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h, lamR]
  ring

lemma relVal_decomp (u : RealPt r) (α w0 : ℝ) (wt : IntPt (r + m) → ℝ) (μ : Fin V.s → ℝ)
    (h0 : w0 = ∑ i, μ i * (V.lam i : ℝ)) (hx : ∀ x ∈ Y, wt x = ∑ i, μ i * (V.cw i x : ℝ)) :
    ∑ x ∈ Y, wt x * dotR u (coePt (splitL x)) + w0 * α =
      ∑ i, μ i * (dotR u (V.c i) + α * V.lamR i) := by
  have e : ∀ i, dotR u (V.c i) + α * V.lamR i =
      ∑ x ∈ Y, (V.cw i x : ℝ) * dotR u (coePt (splitL x)) + (V.lam i : ℝ) * α :=
    fun i => (V.relVal_vertex u α i).symm
  simp only [e, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_congr rfl (fun x hxY => by rw [hx x hxY])]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    ring
  · rw [h0, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma isRelR_of_VRel {u : RealPt r} {α : ℝ} (h : V.VRel u α) :
    IsRelR Y z'' u α (dotR u (V.c V.i0) + α * V.lamR V.i0) := by
  intro w0 wt hf
  obtain ⟨μ, hμ0, hμ1, h0, hx⟩ := V.decomp w0 wt hf
  rw [V.relVal_decomp u α w0 wt μ h0 hx]
  rw [Finset.sum_congr rfl (fun i _ => by rw [h i V.i0]), ← Finset.sum_mul, hμ1, one_mul]

lemma VRel_of_isRelR {u : RealPt r} {α γ : ℝ} (h : IsRelR Y z'' u α γ) : V.VRel u α := by
  have hv : ∀ i, dotR u (V.c i) + α * V.lamR i = γ := by
    intro i
    rw [← V.relVal_vertex u α i]
    exact h _ _ (V.feas i)
  intro i j
  rw [hv i, hv j]

lemma VRel_smul {u : RealPt r} {α : ℝ} (h : V.VRel u α) (a : ℝ) : V.VRel (a • u) (a * α) := by
  intro i j
  have := h i j
  rw [dotR_smul, dotR_smul]
  linear_combination a * this

lemma translate_iff : Translate Y z'' ↔ ∀ i j, V.lam i = V.lam j := by
  constructor
  · rintro ⟨l0, hl⟩ i j
    have hi := hl _ _ (V.feas i)
    have hj := hl _ _ (V.feas j)
    exact_mod_cast hi.trans hj.symm
  · intro h
    refine ⟨(V.lam V.i0 : ℝ), fun w0 wt hf => ?_⟩
    obtain ⟨μ, hμ0, hμ1, h0, hx⟩ := V.decomp w0 wt hf
    rw [h0, Finset.sum_congr rfl (fun i _ => by rw [h i V.i0]), ← Finset.sum_mul, hμ1, one_mul]

/-- The rational matrix whose real kernel is the vertex relation space. -/
def N (i : Fin V.s) (j : Option (Fin r)) : ℚ :=
  Option.elim j (V.lam i - V.lam V.i0) (fun k => V.cQ i k - V.cQ V.i0 k)

lemma ker_eq (θ : Option (Fin r) → ℝ) (i : Fin V.s) :
    ∑ j, (V.N i j : ℝ) * θ j =
      (dotR (fun k => θ (some k)) (V.c i) + θ none * V.lamR i) -
        (dotR (fun k => θ (some k)) (V.c V.i0) + θ none * V.lamR V.i0) := by
  rw [Fintype.sum_option]
  simp only [N, Option.elim, Rat.cast_sub, dotR, c, lamR]
  rw [show ∑ k : Fin r, ((V.cQ i k : ℝ) - (V.cQ V.i0 k : ℝ)) * θ (some k) =
      ∑ k, θ (some k) * (V.cQ i k : ℝ) - ∑ k, θ (some k) * (V.cQ V.i0 k : ℝ) by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring]
  ring

lemma VRel_iff_ker (θ : Option (Fin r) → ℝ) :
    V.VRel (fun k => θ (some k)) (θ none) ↔ ∀ i, ∑ j, (V.N i j : ℝ) * θ j = 0 := by
  constructor
  · intro h i
    rw [V.ker_eq, h i V.i0, sub_self]
  · intro h i j
    have hi := h i
    have hj := h j
    rw [V.ker_eq] at hi hj
    linarith

/-- A nonzero real relation yields a nonzero integral relation direction (non-translate case). -/
lemma exists_intRel_of_VRel (hnt : ¬Translate Y z'') {u : RealPt r} {α : ℝ} (h : V.VRel u α)
    (hne : u ≠ 0 ∨ α ≠ 0) : ∃ b : IntPt r, b ≠ 0 ∧ IntRel Y z'' b := by
  classical
  let θ : Option (Fin r) → ℝ := fun j => Option.elim j α u
  have hθ : θ ≠ 0 := by
    intro h0
    rcases hne with hu | hα
    · exact hu (funext fun k => congrFun h0 (some k))
    · exact hα (congrFun h0 none)
  have hker : ∀ i, ∑ j, (V.N i j : ℝ) * θ j = 0 := (V.VRel_iff_ker θ).mp h
  obtain ⟨q, hq, hqker⟩ := exists_rat_ker_of_real_ker V.N θ hθ hker
  have hqR : ∀ i, ∑ j, (V.N i j : ℝ) * castQ q j = 0 := by
    intro i
    have := hqker i
    have h' : ((∑ j, V.N i j * q j : ℚ) : ℝ) = 0 := by rw [this]; simp
    push_cast at h'
    simpa [castQ] using h'
  have hVq : V.VRel (fun k => castQ q (some k)) (castQ q none) := (V.VRel_iff_ker _).mpr hqR
  by_cases hq0 : (fun k => q (some k)) = 0
  · exfalso
    have hnone : q none ≠ 0 := by
      intro hn
      apply hq
      funext j
      rcases j with _ | k
      · exact hn
      · exact congrFun hq0 k
    have hz : (fun k => castQ q (some k)) = (0 : RealPt r) := by
      funext k
      have := congrFun hq0 k
      simp [castQ, this]
    rw [hz] at hVq
    apply hnt
    exact translate_of_isRelR_zero (V.isRelR_of_VRel hVq) (by simpa [castQ] using hnone)
  · obtain ⟨D, b, hD, hb⟩ := exists_int_scale (fun k => q (some k))
    refine ⟨b, ?_, ?_⟩
    · intro hb0
      apply hq0
      funext k
      have := hb k
      rw [hb0] at this
      simp only [Pi.zero_apply, Int.cast_zero] at this
      have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
      simpa [hDq] using this.symm
    · have hcb : coePt b = (D : ℝ) • (fun k => castQ q (some k)) := by
        funext k
        have := hb k
        have h' : ((b k : ℚ) : ℝ) = ((D * q (some k) : ℚ) : ℝ) := by rw [this]
        push_cast at h'
        simpa [coePt, castQ] using h'
      have := V.isRelR_of_VRel (V.VRel_smul hVq (D : ℝ))
      rw [← hcb] at this
      exact ⟨_, _, this⟩

/-- Slice points `λ_i ȳ + c_i`. -/
noncomputable def slicePts (yb : IntPt r) : Finset (RealPt r) :=
  Finset.univ.image (fun i : Fin V.s => fun k => V.lamR i * (yb k : ℝ) + V.c i k)

/-- Lattice points of a slice of `conv(Y ∪ {(ȳ,0)})` lie in `Y ∪ {(ȳ,0)}` when `(ȳ,0)` observes `Y`. -/
lemma cover (yb : IntPt r) (hobs : IsObserver Y (joinI yb 0)) (z' : IntPt r)
    (hz : InConvHull (V.slicePts yb) (coePt z')) : joinI z' z'' ∈ insert (joinI yb 0) Y := by
  classical
  let T := (insert (joinI yb 0) Y).image coePt
  let K := convexHull ℝ (T : Set (RealPt (r + m)))
  have hK : Convex ℝ K := convex_convexHull ℝ _
  let φ : RealPt r → RealPt (r + m) := fun p => joinR p (coePt z'')
  have hconv : Convex ℝ {p | φ p ∈ K} := by
    intro x hx y hy a b ha hb hab
    show φ (a • x + b • y) ∈ K
    have e : φ (a • x + b • y) = a • φ x + b • φ y := by
      funext i
      induction i using Fin.addCases with
      | left k => simp [φ, joinR]
      | right j =>
        simp only [φ, joinR, Fin.addCases_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← add_mul, hab, one_mul]
    rw [e]
    exact hK hx hy ha hb hab
  have hpts : (V.slicePts yb : Set (RealPt r)) ⊆ {p | φ p ∈ K} := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    show φ _ ∈ convexHull ℝ (((insert (joinI yb 0) Y).image coePt : Finset (RealPt (r + m))) :
      Set (RealPt (r + m)))
    rw [← inConvHull_iff_mem_convexHull, inConvHull_insert_iff Y _ hobs.1]
    refine ⟨V.lamR i, fun x => (V.cw i x : ℝ), (V.feas i).1, (V.feas i).2.1, (V.feas i).2.2.1,
      fun idx => ?_⟩
    induction idx using Fin.addCases with
    | left k =>
      simp only [φ, joinR, Fin.addCases_left, joinI]
      rw [V.c_apply]
      simp [splitL]
    | right j =>
      simp only [φ, joinR, Fin.addCases_right, joinI, coePt, Pi.zero_apply, Int.cast_zero,
        mul_zero, zero_add]
      have := (V.feas i).2.2.2 j
      simpa [splitR] using this
  have hz' : coePt z' ∈ convexHull ℝ (V.slicePts yb : Set (RealPt r)) :=
    (inConvHull_iff_mem_convexHull _ _).mp hz
  have hmemK : φ (coePt z') ∈ K := convexHull_min hpts hconv hz'
  have hmem : InConvHull T (coePt (joinI z' z'')) := by
    rw [coePt_joinI, inConvHull_iff_mem_convexHull]
    exact hmemK
  exact hobs.2 _ hmem

/-- Flatness with few interior points and the width lower bound, applied to a slice. -/
theorem flat (hr : 0 < r) {F : ℝ} (hF : KhinchinFlatness r F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ yb ∈ Omega Y, ∃ u : IntPt r, u ≠ 0 ∧ ∃ (u' : RealPt r) (α' : ℝ),
      V.VRel u' α' ∧ (∀ k, |(u k : ℝ) - u' k| ≤ C) ∧ |(dotI u yb : ℝ) - α'| ≤ C := by
  classical
  obtain ⟨η, hη, heta⟩ := eta_inequality V.hs V.lamR V.c
  let N0 : ℕ := Y.card + 1
  have hC0 : 0 ≤ ((N0 : ℝ) + 1) * F := mul_nonneg (by positivity) hF.1
  refine ⟨((N0 : ℝ) + 1) * F / η, div_nonneg hC0 hη.le, fun yb hyb => ?_⟩
  let f : Fin V.s → RealPt r := fun i => fun k => V.lamR i * (yb k : ℝ) + V.c i k
  have hne : (Finset.univ : Finset (Fin V.s)).Nonempty := ⟨V.i0, Finset.mem_univ _⟩
  have hS : (V.slicePts yb).Nonempty := hne.image f
  let Ecov : Finset (IntPt r) := insert yb (Y.image splitL)
  have hcard : Ecov.card ≤ N0 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)
  have hcov : ∀ z : IntPt r, InOpenConv (V.slicePts yb) (coePt z) → z ∈ Ecov := by
    intro z hz
    have hm := V.cover yb hyb z (inConvHull_of_inOpenConv hz)
    rcases Finset.mem_insert.mp hm with h | h
    · have := congrArg splitL h
      rw [splitL_joinI, splitL_joinI] at this
      exact Finset.mem_insert.mpr (Or.inl this)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, h, splitL_joinI _ _⟩)
  obtain ⟨u, hu0, hw⟩ := multi_point_flatness hr hF (V.slicePts yb) hS Ecov hcard hcov
  let v := pairEuc (coePt u) (dotI u yb : ℝ)
  have hpt : ∀ i, dotIR u (f i) = paramEval V.lamR V.c v i := by
    intro i
    rw [paramEval_pairEuc]
    have e1 : dotIR u (f i) = ∑ k, (u k : ℝ) * V.c i k +
        (∑ k, (u k : ℝ) * (yb k : ℝ)) * V.lamR i := by
      simp only [dotIR, f, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    have e2 : ((dotI u yb : ℤ) : ℝ) = ∑ k, (u k : ℝ) * (yb k : ℝ) := by simp [dotI]
    rw [e1, e2]
    simp [dotR, coePt]
  have hsup : (V.slicePts yb).sup' hS (dotIR u) =
      Finset.univ.sup' hne (paramEval V.lamR V.c v) := by
    simp only [slicePts]
    rw [Finset.sup'_image]
    exact Finset.sup'_congr _ rfl (fun i _ => hpt i)
  have hinf : (V.slicePts yb).inf' hS (dotIR u) =
      Finset.univ.inf' hne (paramEval V.lamR V.c v) := by
    simp only [slicePts]
    rw [Finset.inf'_image]
    exact Finset.inf'_congr _ rfl (fun i _ => hpt i)
  have hpw : polyWidth (V.slicePts yb) hS u = paramSpan V.hs V.lamR V.c v := by
    show (V.slicePts yb).sup' hS (dotIR u) - (V.slicePts yb).inf' hS (dotIR u) =
      Finset.univ.sup' hne (paramEval V.lamR V.c v) - Finset.univ.inf' hne (paramEval V.lamR V.c v)
    rw [hsup, hinf]
  let W := relSubspace V.lamR V.c
  let vp := W.starProjection v
  let vq := Wᗮ.starProjection v
  have hdec : vp + vq = v := Submodule.starProjection_add_starProjection_orthogonal v
  have hq : ‖vq‖ ≤ ((N0 : ℝ) + 1) * F / η := by
    rw [le_div_iff₀ hη]
    have := heta v
    rw [← hpw] at this
    linarith
  have hcoord : ∀ i, v i = vp i + vq i := by
    intro i
    rw [← hdec]
    rfl
  have habs : ∀ i, |vq i| ≤ ((N0 : ℝ) + 1) * F / η := by
    intro i
    have := PiLp.norm_apply_le vq i
    rw [Real.norm_eq_abs] at this
    exact this.trans hq
  have hvp : vp ∈ W := Submodule.starProjection_apply_mem W v
  refine ⟨u, hu0, fun k => vp (Fin.castSucc k), vp (Fin.last r), ?_, fun k => ?_, ?_⟩
  · intro i j
    have := hvp i j
    simpa [paramEval, dotR, mul_comm] using this
  · have h1 := hcoord (Fin.castSucc k)
    have h2 : v (Fin.castSucc k) = (u k : ℝ) := by simp [v, pairEuc, coePt]
    rw [h2] at h1
    rw [h1, add_sub_cancel_left]
    exact habs _
  · have h1 := hcoord (Fin.last r)
    have h2 : v (Fin.last r) = (dotI u yb : ℝ) := by simp [v, pairEuc]
    rw [h2] at h1
    rw [h1, add_sub_cancel_left]
    exact habs _

/-- Lemma 3.1: the relation space of every slice is nonzero. -/
theorem exists_nontrivial_VRel (hr : 0 < r) {F : ℝ} (hF : KhinchinFlatness r F) (hmin : HMin Y)
    (hΩ : (Omega Y).Infinite) : ∃ u α, V.VRel u α ∧ (u ≠ 0 ∨ α ≠ 0) := by
  by_contra h
  push Not at h
  obtain ⟨C, _, hflat⟩ := V.flat hr hF
  apply hΩ
  apply finite_of_bounded_rel hmin (Omega Y) C
  intro yb hyb
  refine ⟨hyb, ?_⟩
  obtain ⟨u, hu, u', α', hv, h1, h2⟩ := hflat yb hyb
  obtain ⟨rfl, rfl⟩ := h u' α' hv
  exact ⟨u, hu, fun k => by simpa using h1 k, by simpa using h2⟩

include V in
/-- Every non-translate slice has a nonzero integral relation direction. -/
theorem exists_intRel (hr : 0 < r) {F : ℝ} (hF : KhinchinFlatness r F) (hmin : HMin Y)
    (hΩ : (Omega Y).Infinite) (hnt : ¬Translate Y z'') : ∃ b : IntPt r, b ≠ 0 ∧ IntRel Y z'' b := by
  obtain ⟨u, α, hv, hne⟩ := V.exists_nontrivial_VRel hr hF hmin hΩ
  exact V.exists_intRel_of_VRel hnt hv hne

include V in
/-- Rank one: every real relation is a multiple of a fixed integral one. -/
theorem rank1_line (hnt : ¬Translate Y z'') (h1 : Rank1 Y z'') {u : IntPt r} (hu : u ≠ 0)
    {αu γu : ℝ} (hrelu : IsRelR Y z'' (coePt u) αu γu) {u' : RealPt r} {α' γ' : ℝ}
    (hrel' : IsRelR Y z'' u' α' γ') : ∃ t : ℝ, (∀ k, u' k = t * u k) ∧ α' = t * αu := by
  classical
  have hnu : 0 < dotR (coePt u) (coePt u) := by
    rw [dotR_coePt]
    obtain ⟨k0, hk0⟩ : ∃ k0, u k0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    have : 0 < dotI u u := by
      apply lt_of_lt_of_le (mul_self_pos.mpr hk0)
      exact Finset.single_le_sum (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ k0)
    exact_mod_cast this
  let t : ℝ := dotR u' (coePt u) / dotR (coePt u) (coePt u)
  let u'' : RealPt r := (1 : ℝ) • u' + (-t) • coePt u
  let α'' : ℝ := 1 * α' + (-t) * αu
  have hrel'' : IsRelR Y z'' u'' α'' (1 * γ' + (-t) * γu) := isRelR_lin hrel' hrelu 1 (-t)
  have horth : dotR u'' (coePt u) = 0 := by
    simp only [u'', dotR_lin, t]
    field_simp
    ring
  by_cases hz : u'' = 0
  · have hα : α'' = 0 := by
      by_contra hα
      rw [hz] at hrel''
      exact hnt (translate_of_isRelR_zero hrel'' hα)
    refine ⟨t, fun k => ?_, ?_⟩
    · have := congrFun hz k
      simp only [u'', Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply,
        coePt] at this
      linarith
    · simp only [α''] at hα
      linarith
  · exfalso
    let N' : Fin V.s ⊕ Unit → Option (Fin r) → ℚ := fun ρ j =>
      Sum.elim (fun i => V.N i j) (fun _ => Option.elim j 0 (fun k => (u k : ℚ))) ρ
    let θ : Option (Fin r) → ℝ := fun j => Option.elim j α'' u''
    have hθ : θ ≠ 0 := by
      intro h0
      exact hz (funext fun k => congrFun h0 (some k))
    have hVθ : V.VRel (fun k => θ (some k)) (θ none) := V.VRel_of_isRelR hrel''
    have hker : ∀ ρ, ∑ j, (N' ρ j : ℝ) * θ j = 0 := by
      intro ρ
      rcases ρ with i | _
      · exact (V.VRel_iff_ker θ).mp hVθ i
      · rw [Fintype.sum_option]
        simp only [N', Sum.elim_inr, Option.elim, Rat.cast_zero, zero_mul, zero_add,
          Rat.cast_intCast]
        rw [← horth]
        simp only [dotR, coePt, θ, Option.elim]
        apply Finset.sum_congr rfl
        intro k _
        ring
    obtain ⟨q, hq, hqker⟩ := exists_rat_ker_of_real_ker N' θ hθ hker
    have hqR : ∀ i, ∑ j, (V.N i j : ℝ) * castQ q j = 0 := by
      intro i
      have := hqker (Sum.inl i)
      have h' : ((∑ j, N' (Sum.inl i) j * q j : ℚ) : ℝ) = 0 := by rw [this]; simp
      push_cast at h'
      simpa [castQ, N'] using h'
    have horthq : ∑ k, (u k : ℚ) * q (some k) = 0 := by
      have := hqker (Sum.inr ())
      rw [Fintype.sum_option] at this
      simpa [N'] using this
    have hVq : V.VRel (fun k => castQ q (some k)) (castQ q none) := (V.VRel_iff_ker _).mpr hqR
    by_cases hq0 : (fun k => q (some k)) = 0
    · have hnone : q none ≠ 0 := by
        intro hn
        apply hq
        funext j
        rcases j with _ | k
        · exact hn
        · exact congrFun hq0 k
      have hzq : (fun k => castQ q (some k)) = (0 : RealPt r) := by
        funext k
        have := congrFun hq0 k
        simp [castQ, this]
      rw [hzq] at hVq
      exact hnt (translate_of_isRelR_zero (V.isRelR_of_VRel hVq) (by simpa [castQ] using hnone))
    · obtain ⟨D, b, hD, hb⟩ := exists_int_scale (fun k => q (some k))
      have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
      have hbne : b ≠ 0 := by
        intro hb0
        apply hq0
        funext k
        have := hb k
        rw [hb0] at this
        simp only [Pi.zero_apply, Int.cast_zero] at this
        simpa [hDq] using this.symm
      have hcb : coePt b = (D : ℝ) • (fun k => castQ q (some k)) := by
        funext k
        have := hb k
        have h' : ((b k : ℚ) : ℝ) = ((D * q (some k) : ℚ) : ℝ) := by rw [this]
        push_cast at h'
        simpa [coePt, castQ] using h'
      have hrelb : IntRel Y z'' b := by
        have := V.isRelR_of_VRel (V.VRel_smul hVq (D : ℝ))
        rw [← hcb] at this
        exact ⟨_, _, this⟩
      have hpar := h1 b u hrelb ⟨αu, γu, hrelu⟩
      have hdot : dotI b u = 0 := by
        have h' : ((dotI b u : ℤ) : ℚ) = D * ∑ k, (u k : ℚ) * q (some k) := by
          simp only [dotI, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [hb k]
          ring
        rw [horthq, mul_zero] at h'
        exact_mod_cast h'
      exact hbne (parallel_orth_eq_zero hpar hdot hu)

include V in
/-- The values `α, γ` of an integral relation of a non-translate slice are rational. -/
theorem rat_of_isRelR (hnt : ¬Translate Y z'') {b : IntPt r} {α γ : ℝ}
    (h : IsRelR Y z'' (coePt b) α γ) : ∃ αq γq : ℚ, α = αq ∧ γ = γq := by
  obtain ⟨i, j, hij⟩ : ∃ i j, V.lam i ≠ V.lam j := by
    by_contra hc
    push Not at hc
    exact hnt ((V.translate_iff).mpr hc)
  have hv := V.VRel_of_isRelR h i j
  let P : Fin V.s → ℚ := fun l => ∑ k, (b k : ℚ) * V.cQ l k
  have hP : ∀ l, dotR (coePt b) (V.c l) = (P l : ℝ) := by
    intro l
    simp [dotR, coePt, c, P]
  rw [hP, hP] at hv
  have hlam : (V.lam i : ℝ) - V.lam j ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hij
  have hα : α = ((P j - P i) / (V.lam i - V.lam j) : ℚ) := by
    push_cast
    rw [eq_div_iff hlam]
    simp only [lamR] at hv
    linarith
  refine ⟨(P j - P i) / (V.lam i - V.lam j), P i + ((P j - P i) / (V.lam i - V.lam j)) * V.lam i,
    hα, ?_⟩
  have hγ := h _ _ (V.feas i)
  rw [V.relVal_vertex, hP] at hγ
  rw [← hγ, Rat.cast_add, Rat.cast_mul, ← hα]
  simp [lamR]

include V in
/-- The apex weight of a translate slice is a rational constant. -/
theorem rat_of_translate (ht : Translate Y z'') :
    ∃ l0 : ℚ, ∀ w0 wt, Feas Y z'' w0 wt → w0 = (l0 : ℝ) := by
  obtain ⟨l, hl⟩ := ht
  refine ⟨V.lam V.i0, fun w0 wt hf => ?_⟩
  rw [hl w0 wt hf, ← hl _ _ (V.feas V.i0)]

end SliceVerts

end Verts

end AHSQ22

-- Source file Q22F_Final.lean

/-!
# Infinite observer sets contain arithmetic lines (Theorem 1.1, (i) ⇒ (ii))

The structural argument of Section 3 of the paper, from the minimal subspace to the
certificates of the line-closure theorem `step7_arithmetic_line_closure`.  The only
remaining hypothesis is Khinchin's flatness theorem in the form `KhinchinFlatness`.
-/

namespace AHSQ22

open scoped BigOperators

lemma int_bound_of_abs_le (z : ℤ) (K : ℝ) (h : |(z : ℝ)| ≤ K) : -⌈K⌉ ≤ z ∧ z ≤ ⌈K⌉ := by
  have h1 := abs_le.mp h
  have hK : K ≤ (⌈K⌉ : ℝ) := Int.le_ceil K
  constructor
  · have : (-(⌈K⌉ : ℝ)) ≤ (z : ℝ) := by linarith
    exact_mod_cast this
  · have : (z : ℝ) ≤ (⌈K⌉ : ℝ) := by linarith
    exact_mod_cast this

lemma finite_box (r : ℕ) (B : ℝ) : {yb : IntPt r | ∀ k, |(yb k : ℝ)| ≤ B}.Finite := by
  classical
  refine Set.Finite.subset
    (Fintype.piFinset fun _ : Fin r => Finset.Icc (-⌈B⌉) ⌈B⌉).finite_toSet ?_
  intro yb hyb
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Icc]
  exact int_bound_of_abs_le _ _ (hyb k)

section Core

variable {r m : ℕ} {Y : Finset (IntPt (r + m))}

/-- Lemma 3.2 (common direction), without sequences: if every rank-one slice forces the
widths of the slices to concentrate near a line `ℝ (u_z, α_z)`, then some nonzero integral
`w` is orthogonal to all `u_z`. -/
theorem common_direction (hmin : HMin Y) (hΩ : (Omega Y).Infinite) {ι : Type*} (Z1 : Finset ι)
    (u : ι → IntPt r) (α C : ι → ℝ) (hC : ∀ z ∈ Z1, 0 ≤ C z)
    (hbound : ∀ z ∈ Z1, ∀ yb ∈ Omega Y, ∃ v : IntPt r, v ≠ 0 ∧ ∃ t : ℝ,
      (∀ k, |(v k : ℝ) - t * u z k| ≤ C z) ∧ |(dotI v yb : ℝ) - t * α z| ≤ C z) :
    ∃ w : IntPt r, w ≠ 0 ∧ ∀ z ∈ Z1, dotI (u z) w = 0 := by
  classical
  by_contra hno
  push Not at hno
  -- A rational left inverse of the matrix with rows `u z`.
  let A : Matrix Z1 (Fin r) ℚ := fun z k => (u z.1 k : ℚ)
  have hinj : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    by_contra hq0
    obtain ⟨D, w, hD, hw⟩ := exists_int_scale q
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hwne : w ≠ 0 := by
      intro hw0
      apply hq0
      funext k
      have := hw k
      rw [hw0] at this
      simp only [Pi.zero_apply, Int.cast_zero] at this
      simpa [hDq] using this.symm
    obtain ⟨z, hz, hzw⟩ := hno w hwne
    apply hzw
    have h0 : A.mulVec q ⟨z, hz⟩ = 0 := congrFun (LinearMap.mem_ker.mp hq) ⟨z, hz⟩
    have e : ((dotI (u z) w : ℤ) : ℚ) = D * A.mulVec q ⟨z, hz⟩ := by
      simp only [dotI, Matrix.mulVec, dotProduct, A, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hw k]
      ring
    rw [h0, mul_zero] at e
    exact_mod_cast e
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective hinj
  let L : Matrix (Fin r) Z1 ℚ := LinearMap.toMatrix' g
  have hLA : L * A = 1 := by
    have h1 := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at h1
    have hAQ : LinearMap.toMatrix' A.mulVecLin = A := by
      ext i j
      simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hAQ] at h1
    exact h1
  have hrecon : ∀ yb : IntPt r, ∀ k,
      (yb k : ℝ) = ∑ z : Z1, (L k z : ℝ) * (dotI (u z.1) yb : ℝ) := by
    intro yb k
    have e := congrFun (congrArg
      (fun M : Matrix (Fin r) (Fin r) ℚ => M.mulVec (fun k => (yb k : ℚ))) hLA) k
    simp only [Matrix.one_mulVec] at e
    rw [← Matrix.mulVec_mulVec] at e
    have e' : (yb k : ℚ) = ∑ z : Z1, L k z * (dotI (u z.1) yb : ℚ) := by
      rw [← e]
      simp only [Matrix.mulVec, dotProduct, A, dotI, Int.cast_sum, Int.cast_mul]
    have e'' : ((yb k : ℚ) : ℝ) = ((∑ z : Z1, L k z * (dotI (u z.1) yb : ℚ) : ℚ) : ℝ) := by
      rw [e']
    push_cast at e''
    exact e''
  -- Norm bounds.
  let Sg : IntPt r → ℝ := fun yb => ∑ k, |(yb k : ℝ)|
  have hSg0 : ∀ yb, 0 ≤ Sg yb := fun yb => Finset.sum_nonneg (fun k _ => abs_nonneg _)
  let G : ℝ := ∑ k, ∑ z : Z1, |(L k z : ℝ)|
  have hG0 : 0 ≤ G := Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun z _ => abs_nonneg _))
  have hSgle : ∀ yb, Sg yb ≤ G * ∑ z : Z1, |(dotI (u z.1) yb : ℝ)| := by
    intro yb
    set As := ∑ z : Z1, |(dotI (u z.1) yb : ℝ)| with hAs
    have hk : ∀ k, |(yb k : ℝ)| ≤ (∑ z : Z1, |(L k z : ℝ)|) * As := by
      intro k
      rw [hrecon yb k]
      calc |∑ z : Z1, (L k z : ℝ) * (dotI (u z.1) yb : ℝ)|
          ≤ ∑ z : Z1, |(L k z : ℝ) * (dotI (u z.1) yb : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ z : Z1, |(L k z : ℝ)| * |(dotI (u z.1) yb : ℝ)| := by simp [abs_mul]
        _ ≤ ∑ z : Z1, |(L k z : ℝ)| * As := by
          apply Finset.sum_le_sum
          intro z _
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact Finset.single_le_sum (f := fun z : Z1 => |(dotI (u z.1) yb : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ z)
        _ = (∑ z : Z1, |(L k z : ℝ)|) * As := (Finset.sum_mul _ _ _).symm
    calc Sg yb ≤ ∑ k, (∑ z : Z1, |(L k z : ℝ)|) * As := Finset.sum_le_sum (fun k _ => hk k)
      _ = G * As := (Finset.sum_mul _ _ _).symm
  -- Constants.
  let Cu : ℝ := ∑ z : Z1, C z.1
  have hCu0 : 0 ≤ Cu := Finset.sum_nonneg (fun z _ => hC z.1 z.2)
  have hCle : ∀ z ∈ Z1, C z ≤ Cu := by
    intro z hz
    exact Finset.single_le_sum (f := fun z : Z1 => C z.1) (fun z _ => hC z.1 z.2)
      (Finset.mem_univ (⟨z, hz⟩ : Z1))
  let Au : ℝ := ∑ z : Z1, |α z.1|
  let n1 : ℝ := ((Finset.univ : Finset Z1).card : ℝ)
  have hn10 : 0 ≤ n1 := Nat.cast_nonneg _
  let P : ℝ := G * n1 * Cu
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg hG0 hn10) hCu0
  let T0 : ℝ := 2 * P + 1
  have hT0 : 0 < T0 := by positivity
  -- Exceptional sets.
  let E : ι → Set (IntPt r) := fun z =>
    {yb | yb ∈ Omega Y ∧ C z + C z * Sg yb < T0 * |(dotI (u z) yb : ℝ) - α z|}
  have hEfin : ∀ z ∈ Z1, (E z).Finite := by
    intro z hz
    apply finite_of_bounded_rel hmin (E z) (C z + T0 * (∑ k, |(u z k : ℝ)| + |α z|))
    rintro yb ⟨hyb, hlt⟩
    obtain ⟨v, hv, t, hv1, hv2⟩ := hbound z hz yb hyb
    have hid : t * ((dotI (u z) yb : ℝ) - α z) =
        ((dotI v yb : ℝ) - t * α z) - ∑ k, ((v k : ℝ) - t * u z k) * (yb k : ℝ) := by
      simp only [dotI, Int.cast_sum, Int.cast_mul, sub_mul, Finset.sum_sub_distrib]
      have e : ∑ x, t * ↑(u z x) * (↑(yb x) : ℝ) = t * ∑ x, (u z x : ℝ) * (yb x : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [e]
      ring
    have hsumle : |∑ k, ((v k : ℝ) - t * u z k) * (yb k : ℝ)| ≤ C z * Sg yb := by
      calc |∑ k, ((v k : ℝ) - t * u z k) * (yb k : ℝ)|
          ≤ ∑ k, |((v k : ℝ) - t * u z k) * (yb k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k, |(v k : ℝ) - t * u z k| * |(yb k : ℝ)| := by simp [abs_mul]
        _ ≤ ∑ k, C z * |(yb k : ℝ)| :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hv1 k) (abs_nonneg _))
        _ = C z * Sg yb := (Finset.mul_sum _ _ _).symm
    have htT : |t| < T0 := by
      by_contra hge
      push Not at hge
      have h1 : T0 * |(dotI (u z) yb : ℝ) - α z| ≤ |t| * |(dotI (u z) yb : ℝ) - α z| :=
        mul_le_mul_of_nonneg_right hge (abs_nonneg _)
      have h2 : |t| * |(dotI (u z) yb : ℝ) - α z| ≤ C z + C z * Sg yb := by
        rw [← abs_mul, hid]
        exact (abs_sub _ _).trans (add_le_add hv2 hsumle)
      linarith
    have hUk : ∀ k, |(u z k : ℝ)| ≤ ∑ k, |(u z k : ℝ)| + |α z| := by
      intro k
      have := Finset.single_le_sum (f := fun k => |(u z k : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)
      linarith [abs_nonneg (α z)]
    have hαle : |α z| ≤ ∑ k, |(u z k : ℝ)| + |α z| := by
      linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg ((u z k : ℝ)))]
    refine ⟨hyb, v, hv, fun k => ?_, ?_⟩
    · calc |(v k : ℝ)| = |((v k : ℝ) - t * u z k) + t * u z k| := by ring_nf
        _ ≤ |(v k : ℝ) - t * u z k| + |t * u z k| := abs_add_le _ _
        _ ≤ C z + T0 * (∑ k, |(u z k : ℝ)| + |α z|) := by
          rw [abs_mul]
          have := mul_le_mul htT.le (hUk k) (abs_nonneg _) hT0.le
          linarith [hv1 k]
    · calc |(dotI v yb : ℝ)| = |((dotI v yb : ℝ) - t * α z) + t * α z| := by ring_nf
        _ ≤ |(dotI v yb : ℝ) - t * α z| + |t * α z| := abs_add_le _ _
        _ ≤ C z + T0 * (∑ k, |(u z k : ℝ)| + |α z|) := by
          rw [abs_mul]
          have := mul_le_mul htT.le hαle (abs_nonneg _) hT0.le
          linarith
  have hfinE : (⋃ z ∈ (Z1 : Set ι), E z).Finite :=
    Set.Finite.biUnion Z1.finite_toSet (fun z hz => hEfin z hz)
  let Bnd : ℝ := G * T0 * Au + P
  have hbig : Omega Y ⊆ (⋃ z ∈ (Z1 : Set ι), E z) ∪ {yb | ∀ k, |(yb k : ℝ)| ≤ Bnd} := by
    intro yb hyb
    by_cases hin : yb ∈ ⋃ z ∈ (Z1 : Set ι), E z
    · exact Or.inl hin
    · right
      have hle : ∀ z ∈ Z1, T0 * |(dotI (u z) yb : ℝ) - α z| ≤ C z + C z * Sg yb := by
        intro z hz
        by_contra hlt
        push Not at hlt
        exact hin (Set.mem_biUnion (Finset.mem_coe.mpr hz) ⟨hyb, hlt⟩)
      have hz' : ∀ z : Z1, T0 * |(dotI (u z.1) yb : ℝ)| ≤ T0 * |α z.1| + (Cu + Cu * Sg yb) := by
        intro z
        have h1 := hle z.1 z.2
        have h2 : |(dotI (u z.1) yb : ℝ)| ≤ |(dotI (u z.1) yb : ℝ) - α z.1| + |α z.1| := by
          calc |(dotI (u z.1) yb : ℝ)| = |((dotI (u z.1) yb : ℝ) - α z.1) + α z.1| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have h3 := hCle z.1 z.2
        have h4 : C z.1 * Sg yb ≤ Cu * Sg yb := mul_le_mul_of_nonneg_right h3 (hSg0 yb)
        have h5 := mul_le_mul_of_nonneg_left h2 hT0.le
        linarith
      have hsumA : T0 * ∑ z : Z1, |(dotI (u z.1) yb : ℝ)| ≤
          T0 * Au + n1 * (Cu + Cu * Sg yb) := by
        rw [Finset.mul_sum]
        calc ∑ z : Z1, T0 * |(dotI (u z.1) yb : ℝ)|
            ≤ ∑ z : Z1, (T0 * |α z.1| + (Cu + Cu * Sg yb)) := Finset.sum_le_sum (fun z _ => hz' z)
          _ = T0 * Au + n1 * (Cu + Cu * Sg yb) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have h1 : T0 * Sg yb ≤ G * (T0 * Au + n1 * (Cu + Cu * Sg yb)) := by
        calc T0 * Sg yb ≤ T0 * (G * ∑ z : Z1, |(dotI (u z.1) yb : ℝ)|) :=
              mul_le_mul_of_nonneg_left (hSgle yb) hT0.le
          _ = G * (T0 * ∑ z : Z1, |(dotI (u z.1) yb : ℝ)|) := by ring
          _ ≤ G * (T0 * Au + n1 * (Cu + Cu * Sg yb)) := mul_le_mul_of_nonneg_left hsumA hG0
      have e1 : G * (T0 * Au + n1 * (Cu + Cu * Sg yb)) = G * T0 * Au + P + P * Sg yb := by
        simp only [P]
        ring
      have e2 : T0 * Sg yb = 2 * (P * Sg yb) + Sg yb := by
        simp only [T0]
        ring
      have hPS : 0 ≤ P * Sg yb := mul_nonneg hP0 (hSg0 yb)
      have hSgB : Sg yb ≤ Bnd := by
        simp only [Bnd]
        linarith
      intro k
      have hk : |(yb k : ℝ)| ≤ Sg yb :=
        Finset.single_le_sum (f := fun k => |(yb k : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
      linarith
  exact hΩ ((hfinE.union (finite_box r Bnd)).subset hbig)

/-! ### Per-slice facts, stated without the vertex data -/

lemma slice_intRel (hr : 0 < r) {F : ℝ} (hF : KhinchinFlatness r F) (hmin : HMin Y)
    (hΩ : (Omega Y).Infinite) {z'' : IntPt m} (hfe : Feasible Y z'') (hnt : ¬Translate Y z'') :
    ∃ b : IntPt r, b ≠ 0 ∧ IntRel Y z'' b :=
  (exists_sliceVerts z'' hfe).elim fun V => V.exists_intRel hr hF hmin hΩ hnt

lemma slice_rank1_bound (hr : 0 < r) {F : ℝ} (hF : KhinchinFlatness r F) {z'' : IntPt m}
    (hfe : Feasible Y z'') (hnt : ¬Translate Y z'') (h1 : Rank1 Y z'') {u : IntPt r}
    (hu : u ≠ 0) {αu γu : ℝ} (hrelu : IsRelR Y z'' (coePt u) αu γu) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ yb ∈ Omega Y, ∃ v : IntPt r, v ≠ 0 ∧ ∃ t : ℝ,
      (∀ k, |(v k : ℝ) - t * u k| ≤ C) ∧ |(dotI v yb : ℝ) - t * αu| ≤ C := by
  obtain ⟨V⟩ := exists_sliceVerts z'' hfe
  obtain ⟨C, hC, hfl⟩ := V.flat hr hF
  refine ⟨C, hC, fun yb hyb => ?_⟩
  obtain ⟨v, hv, u', α', hV, h1', h2'⟩ := hfl yb hyb
  obtain ⟨t, ht1, ht2⟩ := V.rank1_line hnt h1 hu hrelu (V.isRelR_of_VRel hV)
  refine ⟨v, hv, t, fun k => ?_, ?_⟩
  · have := h1' k
    rwa [ht1 k] at this
  · rwa [ht2] at h2'

lemma slice_rat {z'' : IntPt m} (hfe : Feasible Y z'') (hnt : ¬Translate Y z'') {b : IntPt r}
    {α γ : ℝ} (h : IsRelR Y z'' (coePt b) α γ) : ∃ αq γq : ℚ, α = αq ∧ γ = γq :=
  (exists_sliceVerts z'' hfe).elim fun V => V.rat_of_isRelR hnt h

lemma slice_rat_translate {z'' : IntPt m} (hfe : Feasible Y z'') (ht : Translate Y z'') :
    ∃ l0 : ℚ, ∀ w0 wt, Feas Y z'' w0 wt → w0 = (l0 : ℝ) :=
  (exists_sliceVerts z'' hfe).elim fun V => V.rat_of_translate ht

lemma feas_mem_box {z'' : IntPt m} {w0 : ℝ} {wt : IntPt (r + m) → ℝ} (hf : Feas Y z'' w0 wt) :
    z'' ∈ Fintype.piFinset (fun _ : Fin m =>
      Finset.Icc (-(∑ x ∈ Y, ∑ j, |splitR x j|)) (∑ x ∈ Y, ∑ j, |splitR x j|)) := by
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  set Bd : ℤ := ∑ x ∈ Y, ∑ j, |splitR x j| with hBd
  have hreal : |(z'' j : ℝ)| ≤ (Bd : ℝ) := by
    rw [← hf.2.2.2 j]
    calc |∑ x ∈ Y, wt x * (splitR x j : ℝ)| ≤ ∑ x ∈ Y, |wt x * (splitR x j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ Y, ∑ j', |(splitR x j' : ℝ)| := by
        apply Finset.sum_le_sum
        intro x hx
        rw [abs_mul, abs_of_nonneg (hf.2.1 x hx)]
        calc wt x * |(splitR x j : ℝ)| ≤ 1 * |(splitR x j : ℝ)| :=
              mul_le_mul_of_nonneg_right (hf.wt_le_one x hx) (abs_nonneg _)
          _ = |(splitR x j : ℝ)| := one_mul _
          _ ≤ ∑ j', |(splitR x j' : ℝ)| :=
            Finset.single_le_sum (f := fun j' => |(splitR x j' : ℝ)|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
      _ = (Bd : ℝ) := by simp [hBd]
  have h1 := abs_le.mp hreal
  constructor
  · have : (-(Bd : ℝ)) ≤ (z'' j : ℝ) := h1.1
    exact_mod_cast this
  · exact_mod_cast h1.2

/-- The structural core: in the normal form `ℤ^r × {0}` with the minimality property,
an infinite observer set contains an arithmetic line. -/
theorem core_arith (hF : ∀ r, 0 < r → ∃ F, KhinchinFlatness r F) (r m : ℕ)
    (Y : Finset (IntPt (r + m))) (hr : 0 < r) (hΩ : (Omega Y).Infinite) (hmin : HMin Y) :
    HasArithLine (ObsSet Y) := by
  classical
  obtain ⟨F, hF'⟩ := hF r hr
  let Bd : ℤ := ∑ x ∈ Y, ∑ j, |splitR x j|
  let Zb : Finset (IntPt m) := Fintype.piFinset fun _ => Finset.Icc (-Bd) Bd
  have hcover : ∀ z'' w0 wt, Feas Y z'' w0 wt → z'' ∈ Zb := fun z'' w0 wt hf => feas_mem_box hf
  -- Rank-one slices and the common direction `w` (Lemma 3.2).
  let Z1 := Zb.filter (fun z => Feasible Y z ∧ ¬Translate Y z ∧ Rank1 Y z)
  have hdata : ∀ z ∈ Z1, ∃ u : IntPt r, u ≠ 0 ∧ ∃ αu γu : ℝ, IsRelR Y z (coePt u) αu γu ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ yb ∈ Omega Y, ∃ v : IntPt r, v ≠ 0 ∧ ∃ t : ℝ,
        (∀ k, |(v k : ℝ) - t * u k| ≤ C) ∧ |(dotI v yb : ℝ) - t * αu| ≤ C := by
    intro z hz
    obtain ⟨_, hfe, hnt, h1⟩ := Finset.mem_filter.mp hz
    obtain ⟨u, hu, α, γ, hrel⟩ := slice_intRel hr hF' hmin hΩ hfe hnt
    obtain ⟨C, hC, hb⟩ := slice_rank1_bound hr hF' hfe hnt h1 hu hrel
    exact ⟨u, hu, α, γ, hrel, C, hC, hb⟩
  choose! uZ huZ αZ γZ hrelZ CZ hCZ hbZ using hdata
  obtain ⟨w, hw, hwZ⟩ := common_direction hmin hΩ Z1 uZ αZ CZ hCZ hbZ
  -- Every non-translate slice has a nonzero integral relation direction orthogonal to `w`.
  have hperp : ∀ z ∈ Zb, Feasible Y z → ¬Translate Y z → ∃ b : IntPt r, b ≠ 0 ∧
      dotI b w = 0 ∧ ∃ α γ : ℝ, IsRelR Y z (coePt b) α γ := by
    intro z hz hfe hnt
    by_cases h1 : Rank1 Y z
    · have hz1 : z ∈ Z1 := Finset.mem_filter.mpr ⟨hz, hfe, hnt, h1⟩
      exact ⟨uZ z, huZ z hz1, hwZ z hz1, αZ z, γZ z, hrelZ z hz1⟩
    · simp only [Rank1, not_forall] at h1
      obtain ⟨b1, b2, hb1, hb2, hnp⟩ := h1
      by_cases hl : dotI b2 w • b1 + (-dotI b1 w) • b2 = 0
      · obtain ⟨α, γ, hr1⟩ := hb1
        exact ⟨b1, ne_zero_of_not_parallel_left hnp, combo_zero_imp hnp hl, α, γ, hr1⟩
      · obtain ⟨α, γ, hrl⟩ := intRel_lin hb1 hb2 (dotI b2 w) (-dotI b1 w)
        exact ⟨_, hl, dotI_combo b1 b2 w, α, γ, hrl⟩
  choose! bZ hbZne hbZw αB γB hrelB using hperp
  have hrat : ∀ z ∈ Zb, Feasible Y z → ¬Translate Y z →
      ∃ αq γq : ℚ, αB z = αq ∧ γB z = γq :=
    fun z hz hfe hnt => slice_rat hfe hnt (hrelB z hz hfe hnt)
  choose! αQ γQ hαQ hγQ using hrat
  -- The base observer `p̄₀` avoids finitely many hyperplanes.
  let NT := Zb.filter (fun z => Feasible Y z ∧ ¬Translate Y z)
  let Hset : Set (IntPt r) := ⋃ z ∈ (NT : Set (IntPt m)),
    {yb | yb ∈ Omega Y ∧ dotI (((αQ z).den : ℤ) • bZ z) yb = (αQ z).num}
  have hHfin : Hset.Finite := by
    refine Set.Finite.biUnion NT.finite_toSet (fun z hz => ?_)
    have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
    apply hmin
    intro h0
    apply hbZne z hz'.1 hz'.2.1 hz'.2.2
    funext k
    have := congrFun h0 k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast (αQ z).den_nz)
  obtain ⟨p0, hp0Ω, hp0H⟩ := (hΩ.sdiff hHfin).nonempty
  -- Certificates for all slices.
  have hcert : ∀ z'' : IntPt m, Nonempty (SliceLineCert Y p0 w z'') := by
    intro z''
    by_cases hfe : Feasible Y z''
    · have hz : z'' ∈ Zb := by
        obtain ⟨w0, wt, hf⟩ := hfe
        exact hcover _ _ _ hf
      by_cases ht : Translate Y z''
      · obtain ⟨l0, hl0⟩ := slice_rat_translate hfe ht
        exact ⟨mkPureTranslateCert Y p0 w z'' l0
          (fun w0 wt h1 h2 h3 h4 => hl0 w0 wt ⟨h1, h2, h3, h4⟩)⟩
      · have hb := hbZne z'' hz hfe ht
        have hbw := hbZw z'' hz hfe ht
        have hrel := hrelB z'' hz hfe ht
        have hα := hαQ z'' hz hfe ht
        have hγ := hγQ z'' hz hfe ht
        set b := bZ z''
        set αq := αQ z''
        set γq := γQ z''
        obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hb (funext hc)
        let a : RatPt r := fun i => if i = j then αq / (b j : ℚ) else 0
        have hba : ∑ i, (b i : ℝ) * (a i : ℝ) = (αq : ℝ) := by
          rw [Finset.sum_eq_single j]
          · have hbj : (b j : ℝ) ≠ 0 := by exact_mod_cast hj
            simp only [a, ite_true]
            push_cast
            field_simp
          · intro i _ hi
            simp [a, hi]
          · intro h
            exact absurd (Finset.mem_univ j) h
        have hDpos : 0 < αq.den * γq.den := Nat.mul_pos αq.den_pos γq.den_pos
        have hαnum : (αq : ℝ) * αq.den = αq.num := by exact_mod_cast Rat.mul_den_eq_num αq
        have hγnum : (γq : ℝ) * γq.den = γq.num := by exact_mod_cast Rat.mul_den_eq_num γq
        refine ⟨mkPerpSliceCert Y p0 w z'' b a γq (αq.den * γq.den) hDpos hbw ?_ ?_ ?_ ?_⟩
        · intro w0 wt h1 h2 h3 h4
          have e := hrel w0 wt ⟨h1, h2, h3, h4⟩
          simp only [dotR_coePt] at e
          rw [hba, ← hα, e, hγ]
        · refine ⟨(αq.den : ℤ) * γq.num, ?_⟩
          push_cast
          rw [← hγnum]
          ring
        · refine ⟨(γq.den : ℤ) * ((αq.den : ℤ) * dotI b p0 - αq.num), ?_, ?_⟩
          · intro h0
            rcases mul_eq_zero.mp h0 with h | h
            · exact γq.den_nz (by exact_mod_cast h)
            · apply hp0H
              refine Set.mem_biUnion (x := z'') ?_ ⟨hp0Ω, ?_⟩
              · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz, hfe, ht⟩)
              · have hdot : dotI (((αQ z'').den : ℤ) • bZ z'') p0 =
                    ((αQ z'').den : ℤ) * dotI (bZ z'') p0 := by
                  simp [dotI, Finset.mul_sum, mul_assoc]
                rw [hdot]
                linarith
          · have hsum : ∑ i, (b i : ℝ) * ((p0 i : ℝ) - (a i : ℝ)) = (dotI b p0 : ℝ) - αq := by
              rw [← hba]
              simp only [dotI, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib]
            rw [hsum]
            push_cast
            rw [← hαnum]
            ring
        · intro hz0
          have e := hrel 1 (fun _ => 0) (by rw [hz0]; exact feas_zero_one)
          simp only [zero_mul, Finset.sum_const_zero, one_mul, zero_add] at e
          rw [hba, ← hα, ← hγ, e]
    · exact ⟨mkPureTranslateCert Y p0 w z'' 0
        (fun w0 wt h1 h2 h3 h4 => absurd ⟨w0, wt, h1, h2, h3, h4⟩ hfe)⟩
  exact step7_arithmetic_line_closure Y p0 w hw hp0Ω Zb
    (fun z'' w0 wt h1 h2 h3 h4 => hcover z'' w0 wt ⟨h1, h2, h3, h4⟩)
    (fun z'' _ => Classical.choice (hcert z''))

end Core

/-- **Theorem 1.1, (i) ⇒ (ii)**, assuming only Khinchin's flatness theorem: if a finite set
`X ⊆ ℤ^d` has infinitely many observers, then `Obs(X)` contains an arithmetic line. -/
theorem arith_line_of_flatness (hF : ∀ r, 0 < r → ∃ F, KhinchinFlatness r F) {d : ℕ}
    (X : Finset (IntPt d)) (hinf : (ObsSet X).Infinite) : HasArithLine (ObsSet X) :=
  hasArithLine_of_core (fun r m Y hr hΩ hmin => core_arith hF r m Y hr hΩ hmin) X hinf

end AHSQ22

-- Source file Q22K_Mink.lean

/-!
# Minkowski's linear forms theorem

For an invertible real `d × d` matrix `A` and positive bounds `c` with `|det A| < ∏ cᵢ`,
some nonzero integer vector `u` satisfies `|(A u)ᵢ| ≤ cᵢ` for every `i`.
This is Minkowski's convex body theorem (Mathlib) applied to the preimage of a box.
-/

namespace AHSQ22

open MeasureTheory

theorem minkowski_linear_forms {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (c : Fin d → ℝ) (hc : ∀ i, 0 < c i) (h : |A.det| < ∏ i, c i) :
    ∃ u : Fin d → ℤ, u ≠ 0 ∧ ∀ i, |(A.mulVec (fun j => (u j : ℝ))) i| ≤ c i := by
  classical
  let b := Pi.basisFun ℝ (Fin d)
  have fund := ZSpan.isAddFundamentalDomain b (volume : Measure (Fin d → ℝ))
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' A
  let s : Set (Fin d → ℝ) := f ⁻¹' Set.Icc (-c) c
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [s, Set.mem_preimage, Set.mem_Icc, map_neg] at hx ⊢
    exact ⟨neg_le_neg hx.2, neg_le.2 hx.1⟩
  have hconv : Convex ℝ s := (convex_Icc (-c) c).linear_preimage f
  have hb1 : Matrix.of ⇑b = 1 := by
    ext i j
    simp [b, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hvolF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.volume_fundamentalDomain, hb1]
    simp
  have hdet : LinearMap.det f ≠ 0 := by
    simp only [f, LinearMap.det_toLin']
    exact hA
  have hpos : 0 < |A.det| := abs_pos.2 hA
  have hprod : 0 ≤ ∏ i, c i := Finset.prod_nonneg fun i _ => (hc i).le
  have hvol : volume s = ENNReal.ofReal (|A.det|⁻¹ * (2 ^ d * ∏ i, c i)) := by
    simp only [s]
    rw [Measure.addHaar_preimage_linearMap volume hdet, Real.volume_Icc_pi]
    simp only [f, LinearMap.det_toLin', Pi.neg_apply, sub_neg_eq_add]
    rw [ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg _))]
    congr 1
    · rw [abs_inv]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hc i])]
    congr 1
    rw [show (fun i => c i + c i) = fun i => 2 * c i from funext fun i => by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlt : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin d → ℝ) <
      volume s := by
    rw [hvolF, one_mul, Module.finrank_fin_fun, hvol,
      show (2 : ENNReal) ^ d = ENNReal.ofReal (2 ^ d) by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp]
    have hprodpos : 0 < ∏ i, c i := Finset.prod_pos fun i _ => hc i
    rw [ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (inv_pos.2 hpos) (mul_pos (by positivity) hprodpos))]
    rw [show |A.det|⁻¹ * (2 ^ d * ∏ i, c i) = 2 ^ d * ((∏ i, c i) / |A.det|) by
      field_simp]
    have : 1 < (∏ i, c i) / |A.det| := (one_lt_div hpos).2 h
    have h2 : (0 : ℝ) < 2 ^ d := by positivity
    nlinarith
  have : Countable ↥(Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    let g : (Fin d → ℤ) → ↥(Submodule.span ℤ (Set.range b)).toAddSubgroup := fun u =>
      ⟨∑ i, u i • b i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
    refine Function.Surjective.countable (f := g) ?_
    rintro ⟨x, hx⟩
    have hx' : x ∈ Submodule.span ℤ (Set.range b) := hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨u, hu⟩ := hx'
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := (Submodule.span ℤ (Set.range b)).toAddSubgroup) fund hsymm hconv hlt
  have hmem : (x : Fin d → ℝ) ∈ Submodule.span ℤ (Set.range b) := x.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hxu : (x : Fin d → ℝ) = fun j => (u j : ℝ) := by
    rw [← hu]
    ext j
    simp [b, Finset.sum_apply, Pi.single_apply]
  refine ⟨u, ?_, ?_⟩
  · rintro rfl
    apply hx0
    apply Subtype.ext
    rw [hxu]
    ext j
    simp
  · intro i
    have hx := hxs
    simp only [s, Set.mem_preimage, Set.mem_Icc, f, Matrix.toLin'_apply, hxu] at hx
    exact abs_le.2 ⟨by simpa using hx.1 i, hx.2 i⟩

end AHSQ22

-- Source file Q22K_Simplex.lean

/-!
# Maximal-determinant simplices of a finite point set

For `f : Fin (d+1) → ℝ^d`, `simpM f` is the matrix whose `j`-th column is `f (j+1) - f 0`.
Among the finitely many simplices with vertices in a finite set `S` we take one with the
largest `|det|`.  By Cramer's rule every point of `S` then has barycentric coordinates of
absolute value at most `1` with respect to it.  If all these determinants vanish, `S` lies
in an affine hyperplane.
-/

namespace AHSQ22

open scoped BigOperators

/-- The edge matrix of the simplex `f 0, …, f d`: column `j` is `f (j+1) - f 0`. -/
def simpM {d : ℕ} (f : Fin (d + 1) → RealPt d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => f j.succ i - f 0 i

lemma simpM_update {d : ℕ} (f : Fin (d + 1) → RealPt d) (j : Fin d) (x : RealPt d) :
    simpM (Function.update f j.succ x) = (simpM f).updateCol j (fun i => x i - f 0 i) := by
  ext i k
  by_cases hk : k = j
  · subst hk
    simp [simpM, Function.update_apply, (Fin.succ_ne_zero k).symm]
  · simp [simpM, Function.update_apply, hk, (Fin.succ_ne_zero j).symm]

/-- A simplex of maximal `|det|` with vertices in `S`. -/
theorem exists_max_simplex {d : ℕ} (S : Finset (RealPt d)) (hS : S.Nonempty) :
    ∃ f : Fin (d + 1) → RealPt d, (∀ i, f i ∈ S) ∧
      ∀ g : Fin (d + 1) → RealPt d, (∀ i, g i ∈ S) → |(simpM g).det| ≤ |(simpM f).det| := by
  classical
  have hne : (Fintype.piFinset fun _ : Fin (d + 1) => S).Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨fun _ => x, Fintype.mem_piFinset.2 fun _ => hx⟩
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image _ (fun g => |(simpM g).det|) hne
  exact ⟨f, Fintype.mem_piFinset.1 hf, fun g hg => hmax g (Fintype.mem_piFinset.2 hg)⟩

/-- Cramer's rule: barycentric coordinates with respect to a maximal simplex are at most `1`
in absolute value. -/
theorem bary_bound {d : ℕ} {S : Finset (RealPt d)} {f : Fin (d + 1) → RealPt d}
    (hf : ∀ i, f i ∈ S)
    (hmax : ∀ g : Fin (d + 1) → RealPt d, (∀ i, g i ∈ S) → |(simpM g).det| ≤ |(simpM f).det|)
    (hdet : (simpM f).det ≠ 0) {x : RealPt d} (hx : x ∈ S) :
    ∃ lam : Fin d → ℝ, (∀ j, |lam j| ≤ 1) ∧
      ∀ i, x i - f 0 i = (simpM f).mulVec lam i := by
  classical
  let b : Fin d → ℝ := fun i => x i - f 0 i
  refine ⟨((simpM f).det)⁻¹ • (simpM f).cramer b, ?_, ?_⟩
  · intro j
    have hg : ∀ i, Function.update f j.succ x i ∈ S := by
      intro i
      by_cases hi : i = j.succ
      · subst hi; simpa using hx
      · simpa [Function.update_apply, hi] using hf i
    have h1 := hmax _ hg
    rw [simpM_update] at h1
    have hpos : 0 < |(simpM f).det| := abs_pos.2 hdet
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, Matrix.cramer_apply]
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact h1
  · intro i
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- A point with nonnegative barycentric coordinates lies in the convex hull. -/
lemma mem_convexHull_of_bary {d : ℕ} (S : Finset (RealPt d)) (f : Fin (d + 1) → RealPt d)
    (hf : ∀ i, f i ∈ S) (lam : Fin d → ℝ) (h0 : ∀ j, 0 ≤ lam j) (h1 : ∑ j, lam j ≤ 1) :
    (fun i => f 0 i + (simpM f).mulVec lam i) ∈ convexHull ℝ (S : Set (RealPt d)) := by
  classical
  let w : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ j, lam j) lam
  have key : (fun i => f 0 i + (simpM f).mulVec lam i) = ∑ k, w k • f k := by
    ext i
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, simpM, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [show ∑ j, (f j.succ i - f 0 i) * lam j = ∑ j, lam j * f j.succ i - (∑ j, lam j) * f 0 i by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  rw [key]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ => ?_) ?_ (fun k _ => subset_convexHull ℝ _ (hf k))
  · refine Fin.cases ?_ (fun j => ?_) k
    · simp only [w, Fin.cons_zero]; linarith
    · simp only [w, Fin.cons_succ]; exact h0 j
  · rw [Fin.sum_univ_succ]
    simp only [w, Fin.cons_zero, Fin.cons_succ]
    ring

/-- If every simplex with vertices in `S` is degenerate, `S` lies in an affine hyperplane
through any of its points. -/
theorem exists_normal_of_det_zero {d : ℕ} (S : Finset (RealPt d)) {x0 : RealPt d}
    (hx0 : x0 ∈ S)
    (h : ∀ g : Fin (d + 1) → RealPt d, (∀ i, g i ∈ S) → (simpM g).det = 0) :
    ∃ a : RealPt d, a ≠ 0 ∧ ∀ x ∈ S, ∑ i, a i * (x i - x0 i) = 0 := by
  classical
  let T : Set (RealPt d) := (fun x => x - x0) '' (S : Set (RealPt d))
  by_cases hW : Submodule.span ℝ T = ⊤
  · exfalso
    obtain ⟨B, hBT, hspan, hli⟩ := exists_linearIndependent ℝ T
    have hBfin : B.Finite := (S.finite_toSet.image _).subset hBT
    let _ : Fintype B := hBfin.fintype
    have hspanB : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : B → RealPt d)) := by
      rw [Subtype.range_coe, hspan, hW]
    let bas := Module.Basis.mk hli hspanB
    have hcard : Fintype.card B = d := by
      have := Module.finrank_eq_card_basis bas
      rw [Module.finrank_fin_fun] at this
      exact this.symm
    let e : Fin d ≃ B := (Fintype.equivFinOfCardEq hcard).symm
    have hcol : ∀ j, ∃ x ∈ S, x - x0 = (e j : RealPt d) := fun j => by
      obtain ⟨x, hx, hxe⟩ := hBT (e j).2
      exact ⟨x, hx, hxe⟩
    choose xs hxs hxe using hcol
    let g : Fin (d + 1) → RealPt d := Fin.cons x0 xs
    have hg : ∀ i, g i ∈ S := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [g] using hx0
      · simpa [g] using hxs j
    have hcolg : (simpM g).col = fun j => (e j : RealPt d) := by
      funext j i
      have := congrFun (hxe j) i
      simp only [Pi.sub_apply] at this
      simp [Matrix.col, simpM, g, this]
    have hli' : LinearIndependent ℝ (simpM g).col := by
      rw [hcolg]
      exact hli.comp e e.injective
    have hunit := Matrix.linearIndependent_col_iff_isUnit.1 hli'
    have hdet : (simpM g).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
    exact hdet (h g hg)
  · obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hW)
    refine ⟨fun i => φ (fun j => if i = j then 1 else 0), ?_, ?_⟩
    · intro ha
      apply hφ0
      apply LinearMap.ext
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ φ v]
      simp only [LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun ha i
      simp only [Pi.zero_apply] at this
      rw [this, smul_zero]
    · intro x hx
      have hxT : x - x0 ∈ Submodule.span ℝ T := Submodule.subset_span ⟨x, hx, rfl⟩
      have h0 := hφ hxT
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ φ] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, smul_eq_mul]
      ring

end AHSQ22

-- Source file Q22K_Flat.lean

/-!
# Khinchin's flatness theorem (in the form `KhinchinFlatness`)

Induction on the dimension.  Let `S ⊆ ℝ^(n+1)` be finite with no integer point in the
interior of its convex hull, and let `f` be a simplex of maximal `|det|` with vertices in `S`.

* `det = 0`: `S` lies in a hyperplane `a·(x - x₀) = 0`; Minkowski's linear forms theorem gives
  an integer `u ≠ 0` close to the line `ℝ a`, and then the width of `S` along `u` is at most `2`.
* `0 < |det| ≤ N^(n+1)`: Minkowski applied to `Mᵀ` gives `u ≠ 0` with `‖Mᵀ u‖∞ ≤ N + 1`;
  since every point of `S` has barycentric coordinates in `[-1, 1]`, the width is bounded.
* `|det| > N^(n+1)`: Minkowski applied to `M⁻¹` gives a lattice vector `ℓ ≠ 0` that is short in
  barycentric coordinates.  A unimodular matrix `V` sends `ℓ` to `g e_last`.  Projecting a small
  cross-polytope around the barycentre along `ℓ` gives a lattice-free set in `ℝ^n` (a lattice
  point in the projection would lift, along `ℓ`, to an interior lattice point of `conv S`), and the
  induction hypothesis gives a direction `u' ⊥ ℓ`, which bounds `‖Mᵀ u‖∞` for `u = V u'`.

Here `N = (n+1)(n+2)`.
-/

namespace AHSQ22

open scoped BigOperators

/-! ### Widths -/

lemma polyWidth_le_of_near {d : ℕ} (S : Finset (RealPt d)) (hS : S.Nonempty) (u : IntPt d)
    (c B : ℝ) (h : ∀ x ∈ S, |dotIR u x - c| ≤ B) : polyWidth S hS u ≤ 2 * B := by
  unfold polyWidth
  have h1 : S.sup' hS (dotIR u) ≤ c + B :=
    Finset.sup'_le hS _ fun x hx => by linarith [(abs_le.1 (h x hx)).2]
  have h2 : c - B ≤ S.inf' hS (dotIR u) :=
    Finset.le_inf' hS _ fun x hx => by linarith [(abs_le.1 (h x hx)).1]
  linarith

lemma sub_le_polyWidth {d : ℕ} (S : Finset (RealPt d)) (hS : S.Nonempty) (u : IntPt d)
    {x y : RealPt d} (hx : x ∈ S) (hy : y ∈ S) : dotIR u x - dotIR u y ≤ polyWidth S hS u := by
  unfold polyWidth
  have h1 : dotIR u x ≤ S.sup' hS (dotIR u) := Finset.le_sup' (dotIR u) hx
  have h2 : S.inf' hS (dotIR u) ≤ dotIR u y := Finset.inf'_le (dotIR u) hy
  linarith

lemma dotIR_affine {d : ℕ} (u : IntPt d) (p : RealPt d) (M : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin d → ℝ) :
    dotIR u (fun i => p i + M.mulVec μ i) = dotIR u p + ∑ l, Matrix.vecMul (coePt u) M l * μ l := by
  simp only [dotIR, Matrix.mulVec, Matrix.vecMul, dotProduct, coePt, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-! ### Dimension `0` -/

lemma flat_zero : KhinchinFlatness 0 0 := by
  refine ⟨le_refl 0, fun S hS hfree => ?_⟩
  exfalso
  obtain ⟨x0, hx0⟩ := hS
  apply hfree 0
  refine ⟨1, one_pos, fun y _ => ?_⟩
  refine ⟨fun x => if x = x0 then 1 else 0, ?_, ?_, fun i => i.elim0⟩
  · intro x _
    show (0 : ℝ) ≤ if x = x0 then 1 else 0
    split_ifs <;> norm_num
  · simp [Finset.sum_ite_eq', hx0]

/-! ### The degenerate case -/

lemma det_updateCol_one {d : ℕ} (k : Fin d) (v : Fin d → ℝ) :
    ((1 : Matrix (Fin d) (Fin d) ℝ).updateCol k v).det = v k := by
  rw [← Matrix.cramer_apply, Matrix.cramer_one]
  simp

lemma updateCol_one_mulVec {d : ℕ} (k : Fin d) (v u : Fin d → ℝ) (i : Fin d) :
    ((1 : Matrix (Fin d) (Fin d) ℝ).updateCol k v).mulVec u i =
      (if i = k then 0 else u i) + v i * u k := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  by_cases hi : i = k
  · subst hi
    have hs : ∀ j, (if j = i then v i else (if i = j then (1 : ℝ) else 0)) * u j =
        (if j = i then v i * u j else 0) := by
      intro j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, Ne.symm hj]
    rw [Finset.sum_congr rfl fun j _ => hs j, Finset.sum_ite_eq']
    simp
  · have hs : ∀ j, (if j = k then v i else (if i = j then (1 : ℝ) else 0)) * u j =
        (if j = k then v i * u j else 0) + (if j = i then u j else 0) := by
      intro j
      by_cases hj : j = k
      · subst hj
        simp [Ne.symm hi]
      · by_cases hji : j = i
        · subst hji; simp [hj]
        · simp [hj, hji, Ne.symm hji]
    rw [Finset.sum_congr rfl fun j _ => hs j, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp [hi]
    ring

lemma degenerate_width {d : ℕ} (S : Finset (RealPt d)) (hS : S.Nonempty) {x0 a : RealPt d}
    (ha : a ≠ 0) (hplane : ∀ x ∈ S, ∑ i, a i * (x i - x0 i) = 0) :
    ∃ u : IntPt d, u ≠ 0 ∧ polyWidth S hS u ≤ 2 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  set D0 : ℝ := ∑ x ∈ S, ∑ i, |x i - x0 i| + 1 with hD0
  have hD0pos : 0 < D0 := by positivity
  set ε : ℝ := 1 / D0 with hε
  have hεpos : 0 < ε := by positivity
  let v : Fin d → ℝ := fun i => if i = k then 1 else -(a i / a k)
  let A := (1 : Matrix (Fin d) (Fin d) ℝ).updateCol k v
  have hA : A.det = 1 := by simp [A, det_updateCol_one, v]
  let c : Fin d → ℝ := fun i => ε * (if i = k then 2 / ε ^ d else 1)
  have hc : ∀ i, 0 < c i := fun i => by
    simp only [c]
    split_ifs <;> positivity
  have hprod : ∏ i, c i = 2 := by
    simp only [c, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    field_simp
  obtain ⟨u, hu0, hub⟩ :=
    minkowski_linear_forms A (by rw [hA]; norm_num) c hc (by rw [hA, hprod]; norm_num)
  refine ⟨u, hu0, ?_⟩
  have hw := polyWidth_le_of_near S hS u (dotIR u x0) 1 ?_
  · linarith
  intro x hx
  have he : ∀ i, i ≠ k → |(u i : ℝ) - a i / a k * u k| ≤ ε := by
    intro i hi
    have h1 := hub i
    simp only [A] at h1
    rw [updateCol_one_mulVec] at h1
    simp only [v, c, hi, ↓reduceIte, mul_one] at h1
    calc |(u i : ℝ) - a i / a k * u k| = |(u i : ℝ) + -(a i / a k) * u k| := by
          congr 1; ring
      _ ≤ ε := h1
  have hid : dotIR u x - dotIR u x0 = ∑ i, ((u i : ℝ) - a i / a k * u k) * (x i - x0 i) := by
    have hp := hplane x hx
    have h2 : ∑ i, ((u i : ℝ) - a i / a k * u k) * (x i - x0 i) =
        ∑ i, (u i : ℝ) * (x i - x0 i) - (u k / a k) * ∑ i, a i * (x i - x0 i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [h2, hp, mul_zero, sub_zero]
    unfold dotIR
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hid]
  have hxD : ∑ i, |x i - x0 i| ≤ D0 := by
    have := Finset.single_le_sum (f := fun x : RealPt d => ∑ i, |x i - x0 i|)
      (fun y _ => Finset.sum_nonneg fun i _ => abs_nonneg _) hx
    linarith
  calc |∑ i, ((u i : ℝ) - a i / a k * u k) * (x i - x0 i)|
      ≤ ∑ i, |((u i : ℝ) - a i / a k * u k) * (x i - x0 i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ε * |x i - x0 i| := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        by_cases hi : i = k
        · subst hi
          rw [div_self hk, one_mul, sub_self, abs_zero, zero_mul]
          positivity
        · exact mul_le_mul_of_nonneg_right (he i hi) (abs_nonneg _)
    _ = ε * ∑ i, |x i - x0 i| := by rw [Finset.mul_sum]
    _ ≤ ε * D0 := mul_le_mul_of_nonneg_left hxD hεpos.le
    _ = 1 := by rw [hε]; field_simp

/-! ### Projection along a unimodular matrix -/

section unimodProj

variable {n : ℕ} (V : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ)

/-- The first `n` coordinates of `x V`. -/
def piV (x : RealPt (n + 1)) : RealPt n :=
  fun j => ∑ i, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i j.castSucc : ℝ) * x i

/-- The last coordinate of `x V`. -/
def lastV (x : RealPt (n + 1)) : ℝ :=
  ∑ i, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i (Fin.last n) : ℝ) * x i

/-- `V (u', 0)`. -/
def liftV (u' : IntPt n) : IntPt (n + 1) :=
  fun i => ∑ j, (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i j.castSucc * u' j

/-- `piV` as a linear map. -/
def piVL : RealPt (n + 1) →ₗ[ℝ] RealPt n where
  toFun := piV V
  map_add' x y := by
    ext j
    simp [piV, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    ext j
    simp only [piV, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma lastV_add_smul (x w : RealPt (n + 1)) (t : ℝ) :
    lastV V (fun i => x i + t * w i) = lastV V x + t * lastV V w := by
  simp only [lastV, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dotIR_liftV (u' : IntPt n) (x : RealPt (n + 1)) :
    dotIR (liftV V u') x = dotIR u' (piV V x) := by
  simp only [dotIR, liftV, piV, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma liftV_ne_zero {u' : IntPt n} (hu : u' ≠ 0) : liftV V u' ≠ 0 := by
  intro h0
  apply hu
  let s : Fin (n + 1) → ℤ := Fin.snoc u' 0
  have hVs : (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).mulVec s = 0 := by
    ext i
    have := congrFun h0 i
    simp only [liftV, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, s, Fin.snoc_castSucc,
      Fin.snoc_last, mul_zero, add_zero, Pi.zero_apply]
    exact this
  have hs : s = 0 := by
    have := congrArg
      (fun w => ((V⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).mulVec w) hVs
    simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  ext j
  have := congrFun hs j.castSucc
  simpa [s] using this

lemma piV_of_vecMul {ℓ : IntPt (n + 1)} {g : ℤ}
    (hV : Matrix.vecMul ℓ (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) = Pi.single (Fin.last n) g) :
    piV V (coePt ℓ) = 0 ∧ lastV V (coePt ℓ) = g := by
  have key : ∀ j, ∑ i, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) i j : ℝ) * (ℓ i : ℝ) =
      ((Pi.single (Fin.last n) g : Fin (n + 1) → ℤ) j : ℝ) := by
    intro j
    rw [← hV]
    simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  constructor
  · ext j
    simp only [piV, coePt, Pi.zero_apply]
    rw [key j.castSucc]
    simp [(Fin.castSucc_lt_last j).ne]
  · simp only [lastV, coePt]
    rw [key]
    simp

lemma exists_int_of_piV {y : RealPt (n + 1)} {z : IntPt n} {k : ℤ}
    (hz : piV V y = coePt z) (hk : lastV V y = k) : ∃ zz : IntPt (n + 1), coePt zz = y := by
  classical
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    ((V⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
  let s : Fin (n + 1) → ℤ := Fin.snoc z k
  refine ⟨fun i => ∑ j, s j * W j i, ?_⟩
  have hs : ∀ j, ∑ l, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l j : ℝ) * y l = (s j : ℝ) := by
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [s, lastV] using hk
    · have := congrFun hz j'
      simpa [s, piV, coePt] using this
  have hVW : ∀ l i, ∑ j, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l j : ℝ) * (W j i : ℝ) =
      if l = i then 1 else 0 := by
    intro l i
    have := congrFun (congrFun (Units.mul_inv V) l) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    have h2 := congrArg (fun t : ℤ => (t : ℝ)) this
    simp only [Int.cast_sum, Int.cast_mul] at h2
    rw [h2]
    split_ifs <;> simp
  ext i
  simp only [coePt, Int.cast_sum, Int.cast_mul]
  calc ∑ j, (s j : ℝ) * (W j i : ℝ)
      = ∑ j, (∑ l, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l j : ℝ) * y l) * (W j i : ℝ) :=
        Finset.sum_congr rfl fun j _ => by rw [hs j]
    _ = ∑ l, y l * ∑ j, ((V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l j : ℝ) * (W j i : ℝ) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    _ = y i := by simp [hVW]

end unimodProj

/-! ### The case of a large maximal simplex -/

lemma large_case {n : ℕ} {F : ℝ} (hF : KhinchinFlatness n F) (S : Finset (RealPt (n + 1)))
    (hfree : ∀ z : IntPt (n + 1), ¬ InOpenConv S (coePt z))
    (f : Fin (n + 1 + 1) → RealPt (n + 1)) (hf : ∀ i, f i ∈ S) (hdet : (simpM f).det ≠ 0)
    (hbig : (((n : ℝ) + 1) * ((n : ℝ) + 2)) ^ (n + 1) < |(simpM f).det|) :
    ∃ u : IntPt (n + 1), u ≠ 0 ∧
      ∀ l, |Matrix.vecMul (coePt u) (simpM f) l| ≤ 2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) * F := by
  classical
  set Nr : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + 2) with hNr
  have hNrpos : 0 < Nr := by positivity
  set M := simpM f with hM
  set Minv := M⁻¹ with hMinv
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
  have hMinvM : Minv * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hMMinv : M * Minv = 1 := Matrix.mul_nonsing_inv M hunit
  have hdetinv : Minv.det = (M.det)⁻¹ := by
    rw [hMinv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  set β : ℝ := 1 / ((n : ℝ) + 2) with hβ
  set δ : ℝ := 1 / Nr with hδ
  set ρ : ℝ := δ / 4 with hρ
  have hρpos : 0 < ρ := by positivity
  -- Step 1: a lattice vector that is short in barycentric coordinates.
  obtain ⟨ℓ, hℓ0, hℓ⟩ := minkowski_linear_forms Minv (by rw [hdetinv]; exact inv_ne_zero hdet)
    (fun _ => 1 / Nr) (fun _ => by positivity) (by
      rw [hdetinv, Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_inv, one_div_pow,
        one_div]
      exact (inv_lt_inv₀ (abs_pos.2 hdet) (pow_pos hNrpos _)).2 hbig)
  -- Step 2: a unimodular `V` with `ℓ V = g e_last`.
  obtain ⟨V, g, hg, hV⟩ := exists_unit_vecMul_eq_single n _ ℓ rfl hℓ0
  obtain ⟨hπℓ, hlastℓ⟩ := piV_of_vecMul V hV
  -- Barycentric coordinates.
  let lamOf : RealPt (n + 1) → (Fin (n + 1) → ℝ) := fun x => Minv.mulVec (fun i => x i - f 0 i)
  let φ : (Fin (n + 1) → ℝ) → RealPt (n + 1) := fun μ i => f 0 i + M.mulVec μ i
  have hlamφ : ∀ μ, lamOf (φ μ) = μ := by
    intro μ
    simp only [lamOf, φ, add_sub_cancel_left]
    rw [show (fun i => M.mulVec μ i) = M.mulVec μ from rfl, Matrix.mulVec_mulVec, hMinvM,
      Matrix.one_mulVec]
  have hφlam : ∀ x, φ (lamOf x) = x := by
    intro x
    ext i
    simp only [φ, lamOf]
    rw [Matrix.mulVec_mulVec, hMMinv, Matrix.one_mulVec]
    ring
  -- Step 3: a small cross-polytope around the barycentre, and its projection.
  let μQ : Fin (n + 1) × Bool → Fin (n + 1) → ℝ :=
    fun p j => β + (if j = p.1 then (if p.2 then ρ else -ρ) else 0)
  let SQ : Finset (RealPt (n + 1)) := Finset.univ.image fun p => φ (μQ p)
  let S' : Finset (RealPt n) := SQ.image (piV V)
  have hS' : S'.Nonempty := (Finset.univ_nonempty.image _).image _
  -- Step 4: the projection is lattice-free.
  have hfree' : ∀ z : IntPt n, ¬ InOpenConv S' (coePt z) := by
    intro z hz
    have hz' := (inConvHull_iff_mem_convexHull _ _).1 (inConvHull_of_inOpenConv hz)
    rw [Finset.coe_image, show (piV V) = ⇑(piVL V) from rfl, ← LinearMap.image_convexHull] at hz'
    obtain ⟨x, hxQ, hxz⟩ := hz'
    have hsub : (SQ : Set (RealPt (n + 1))) ⊆ {x | ∀ j, |lamOf x j - β| ≤ ρ} := by
      intro x hx
      simp only [SQ, Finset.coe_image, Set.mem_image, Finset.coe_univ, Set.mem_univ,
        true_and] at hx
      obtain ⟨p, rfl⟩ := hx
      intro j
      rw [hlamφ]
      simp only [μQ, add_sub_cancel_left]
      split_ifs <;> simp [abs_of_pos hρpos, hρpos.le]
    have hconv : Convex ℝ {x : RealPt (n + 1) | ∀ j, |lamOf x j - β| ≤ ρ} := by
      intro x hx y hy a b ha hb hab j
      have hv : (fun i => (a • x + b • y) i - f 0 i) =
          a • (fun i => x i - f 0 i) + b • (fun i => y i - f 0 i) := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (f 0 i) * hab
      have hlin : lamOf (a • x + b • y) j - β = a * (lamOf x j - β) + b * (lamOf y j - β) := by
        simp only [lamOf]
        rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination β * hab
      rw [hlin]
      calc |a * (lamOf x j - β) + b * (lamOf y j - β)|
          ≤ |a * (lamOf x j - β)| + |b * (lamOf y j - β)| := abs_add_le _ _
        _ = a * |lamOf x j - β| + b * |lamOf y j - β| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * ρ + b * ρ := by gcongr; exacts [hx j, hy j]
        _ = ρ := by rw [← add_mul, hab, one_mul]
    have hxbox : ∀ j, |lamOf x j - β| ≤ ρ := convexHull_min hsub hconv hxQ
    -- Move along `ℓ` to a lattice point.
    set s := lastV V x with hs
    set kk : ℤ := round s with hkk
    set t : ℝ := ((kk : ℝ) - s) / g with ht
    have hgR : (1 : ℝ) ≤ |(g : ℝ)| := by exact_mod_cast Int.one_le_abs hg
    have hgR0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg
    have htb : |t| ≤ 1 / 2 := by
      have h1 : |(kk : ℝ) - s| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round s
      rw [ht, abs_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg ((kk : ℝ) - s)]
    let y : RealPt (n + 1) := fun i => x i + t * (ℓ i : ℝ)
    have hyv : y = x + t • coePt ℓ := by
      ext i
      simp [y, coePt]
    have hpy : piV V y = coePt z := by
      rw [hyv]
      change piVL V (x + t • coePt ℓ) = _
      rw [map_add, map_smul]
      change piV V x + t • piV V (coePt ℓ) = _
      rw [hπℓ, smul_zero, add_zero]
      exact hxz
    have hly : lastV V y = kk := by
      have h1 : lastV V y = lastV V x + t * lastV V (coePt ℓ) := lastV_add_smul V x (coePt ℓ) t
      rw [h1, hlastℓ, ht, div_mul_cancel₀ _ hgR0]
      ring
    obtain ⟨zz, hzz⟩ := exists_int_of_piV V hpy hly
    apply hfree zz
    rw [hzz]
    -- `y` is an interior point of the maximal simplex.
    have hly' : ∀ j, |lamOf y j - β| ≤ ρ + 1 / (2 * Nr) := by
      intro j
      have hlin : lamOf y = lamOf x + t • Minv.mulVec (coePt ℓ) := by
        simp only [lamOf, y]
        rw [show (fun i => x i + t * (ℓ i : ℝ) - f 0 i) = (fun i => x i - f 0 i) + t • coePt ℓ
          from by ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coePt]; ring]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [hlin]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hxbox j
      have h2 : |Minv.mulVec (coePt ℓ) j| ≤ 1 / Nr := hℓ j
      calc |lamOf x j + t * Minv.mulVec (coePt ℓ) j - β|
          = |(lamOf x j - β) + t * Minv.mulVec (coePt ℓ) j| := by congr 1; ring
        _ ≤ |lamOf x j - β| + |t| * |Minv.mulVec (coePt ℓ) j| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ ρ + (1 / 2) * (1 / Nr) := by gcongr
        _ = ρ + 1 / (2 * Nr) := by rw [one_div_mul_one_div]
    set Bm : ℝ := ∑ j, ∑ i, |Minv j i| with hBm
    have hBm0 : 0 ≤ Bm := by positivity
    refine ⟨ρ / (Bm + 1), by positivity, fun y' hy' => ?_⟩
    rw [inConvHull_iff_mem_convexHull]
    have hdiff : ∀ j, |lamOf y' j - lamOf y j| < ρ := by
      intro j
      have hexp : lamOf y' j - lamOf y j = ∑ i, Minv j i * (y' i - y i) := by
        simp only [lamOf, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hexp]
      have hrow : ∑ i, |Minv j i| ≤ Bm :=
        Finset.single_le_sum (f := fun j => ∑ i, |Minv j i|)
          (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ j)
      calc |∑ i, Minv j i * (y' i - y i)| ≤ ∑ i, |Minv j i * (y' i - y i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |Minv j i| * |y' i - y i| := by simp only [abs_mul]
        _ ≤ ∑ i, |Minv j i| * (ρ / (Bm + 1)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy' i).le (abs_nonneg _)
        _ = (∑ i, |Minv j i|) * (ρ / (Bm + 1)) := by rw [Finset.sum_mul]
        _ ≤ Bm * (ρ / (Bm + 1)) := by gcongr
        _ < ρ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    have hδeq : ρ + (ρ + 1 / (2 * Nr)) = δ := by
      rw [hρ, hδ]
      field_simp
      ring
    have hbd : ∀ j, |lamOf y' j - β| ≤ δ := by
      intro j
      have h1 := hdiff j
      have h2 := hly' j
      have h3 : |lamOf y' j - β| ≤ |lamOf y' j - lamOf y j| + |lamOf y j - β| := by
        rw [show lamOf y' j - β = (lamOf y' j - lamOf y j) + (lamOf y j - β) by ring]
        exact abs_add_le _ _
      linarith
    have hβδ : δ ≤ β := by
      rw [hδ, hβ, hNr, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h0 : ∀ j, 0 ≤ lamOf y' j := fun j => by linarith [(abs_le.1 (hbd j)).1]
    have h1 : ∑ j, lamOf y' j ≤ 1 := by
      calc ∑ j, lamOf y' j ≤ ∑ _j : Fin (n + 1), (β + δ) :=
            Finset.sum_le_sum fun j _ => by linarith [(abs_le.1 (hbd j)).2]
        _ = ((n : ℝ) + 1) * (β + δ) := by simp; ring
        _ = 1 := by
            rw [hβ, hδ, hNr]
            field_simp
            ring
    have hmem := mem_convexHull_of_bary S f hf (lamOf y') h0 h1
    convert hmem using 1
    exact (hφlam y').symm
  -- Step 5: the induction hypothesis in dimension `n`, lifted back.
  obtain ⟨u', hu'0, hu'w⟩ := hF.2 S' hS' hfree'
  refine ⟨liftV V u', liftV_ne_zero V hu'0, fun l => ?_⟩
  set u := liftV V u' with hu
  have hq : ∀ b : Bool, piV V (φ (μQ (l, b))) ∈ S' := fun b =>
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hw1 := sub_le_polyWidth S' hS' u' (hq true) (hq false)
  have hw2 := sub_le_polyWidth S' hS' u' (hq false) (hq true)
  rw [← dotIR_liftV, ← dotIR_liftV] at hw1 hw2
  simp only [φ] at hw1 hw2
  rw [dotIR_affine, dotIR_affine] at hw1 hw2
  have e1 : ∑ k, Matrix.vecMul (coePt u) M k * μQ (l, true) k -
        ∑ k, Matrix.vecMul (coePt u) M k * μQ (l, false) k =
      2 * ρ * Matrix.vecMul (coePt u) M l := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l]
    · simp [μQ]; ring
    · intro k _ hk
      simp [μQ, hk]
    · simp
  have e2 : ∑ k, Matrix.vecMul (coePt u) M k * μQ (l, false) k -
        ∑ k, Matrix.vecMul (coePt u) M k * μQ (l, true) k =
      -(2 * ρ) * Matrix.vecMul (coePt u) M l := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l]
    · simp [μQ]; ring
    · intro k _ hk
      simp [μQ, hk]
    · simp
  have hb1 : 2 * ρ * Matrix.vecMul (coePt u) M l ≤ F := by linarith
  have hb2 : -(2 * ρ) * Matrix.vecMul (coePt u) M l ≤ F := by linarith
  have hscale : 2 * ρ * (2 * Nr) = 1 := by
    rw [hρ, hδ]
    field_simp
    ring
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-! ### The induction step -/

theorem flat_succ {n : ℕ} {F : ℝ} (hF : KhinchinFlatness n F) :
    KhinchinFlatness (n + 1)
      (2 + 2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) * ((n : ℝ) + 2) + 1) +
        2 * ((n : ℝ) + 1) * (2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) * F)) := by
  classical
  have hF0 := hF.1
  set Nr : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + 2) with hNr
  have hNrpos : 0 < Nr := by positivity
  have hA : 0 ≤ 2 * ((n : ℝ) + 1) * (Nr + 1) := by positivity
  have hB : 0 ≤ 2 * ((n : ℝ) + 1) * (2 * Nr * F) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) hF0)
  refine ⟨by linarith, fun S hS hfree => ?_⟩
  obtain ⟨f, hf, hmax⟩ := exists_max_simplex S hS
  by_cases hdet : (simpM f).det = 0
  · have hall : ∀ g : Fin (n + 1 + 1) → RealPt (n + 1), (∀ i, g i ∈ S) → (simpM g).det = 0 := by
      intro g hg
      have := hmax g hg
      rw [hdet, abs_zero] at this
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    obtain ⟨a, ha, hplane⟩ := exists_normal_of_det_zero S (hf 0) hall
    obtain ⟨u, hu, hw⟩ := degenerate_width S hS ha hplane
    exact ⟨u, hu, by linarith⟩
  · have hgen : ∀ (u : IntPt (n + 1)) (W : ℝ),
        (∀ l, |Matrix.vecMul (coePt u) (simpM f) l| ≤ W) →
          polyWidth S hS u ≤ 2 * (((n : ℝ) + 1) * W) := by
      intro u W hW
      apply polyWidth_le_of_near S hS u (dotIR u (f 0))
      intro x hx
      obtain ⟨lam, hlam1, hlam⟩ := bary_bound hf hmax hdet hx
      have hx' : x = fun i => f 0 i + (simpM f).mulVec lam i := by
        ext i
        have := hlam i
        linarith
      rw [hx', dotIR_affine, add_sub_cancel_left]
      calc |∑ l, Matrix.vecMul (coePt u) (simpM f) l * lam l|
          ≤ ∑ l, |Matrix.vecMul (coePt u) (simpM f) l * lam l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin (n + 1), W := Finset.sum_le_sum fun l _ => by
            rw [abs_mul]
            calc |Matrix.vecMul (coePt u) (simpM f) l| * |lam l| ≤ W * 1 := by
                  gcongr
                  · exact (abs_nonneg _).trans (hW l)
                  · exact hW l
                  · exact hlam1 l
              _ = W := mul_one W
        _ = ((n : ℝ) + 1) * W := by simp
    by_cases hbig : Nr ^ (n + 1) < |(simpM f).det|
    · obtain ⟨u, hu, hw⟩ := large_case hF S hfree f hf hdet hbig
      refine ⟨u, hu, (hgen u _ hw).trans ?_⟩
      have : 2 * (((n : ℝ) + 1) * (2 * Nr * F)) = 2 * ((n : ℝ) + 1) * (2 * Nr * F) := by ring
      linarith
    · push Not at hbig
      obtain ⟨u, hu, hw⟩ := minkowski_linear_forms (simpM f).transpose
        (by rwa [Matrix.det_transpose]) (fun _ => Nr + 1) (fun _ => by positivity) (by
          rw [Matrix.det_transpose, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact lt_of_le_of_lt hbig
            (pow_lt_pow_left₀ (lt_add_one _) hNrpos.le (Nat.succ_ne_zero n)))
      have hw' : ∀ l, |Matrix.vecMul (coePt u) (simpM f) l| ≤ Nr + 1 := by
        intro l
        rw [← Matrix.mulVec_transpose]
        exact hw l
      refine ⟨u, hu, (hgen u _ hw').trans ?_⟩
      have : 2 * (((n : ℝ) + 1) * (Nr + 1)) = 2 * ((n : ℝ) + 1) * (Nr + 1) := by ring
      linarith

/-- **Khinchin's flatness theorem**, in every dimension. -/
theorem khinchin_flatness_all : ∀ n : ℕ, ∃ F, KhinchinFlatness n F := by
  intro n
  induction n with
  | zero => exact ⟨0, flat_zero⟩
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih
    exact ⟨_, flat_succ hF⟩

theorem khinchin_flatness : ∀ r : ℕ, 0 < r → ∃ F, KhinchinFlatness r F :=
  fun r _ => khinchin_flatness_all r

end AHSQ22

-- Source file Q22K_Final.lean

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

-- Source file Q22H_Cert.lean

/-!
# Theorem 1.1 without hypotheses, and finite certificates for both answers of Question 22

* `ahs_q22_theorem_1_1`: `Obs(X)` is infinite iff it contains an arithmetic line iff it contains
  an arithmetic ray (no hypotheses; Khinchin's flatness theorem is proved in `Q22K_Flat`).
* `obs_finite_iff_cert`: for lattice-convex `X`, `Obs(X)` is finite iff there is a finite set
  `O` of observers whose cones `C_q = q + cone(q - X)` cover `ℤ^d \ X`.  This is the invariant
  behind the observer enumeration of Averkov and Schymura: a point of `C_q \ {q}` is never an
  observer, and every non-observer outside `X` lies in the cone of some observer.
-/

namespace AHSQ22

open scoped BigOperators

/-- **Theorem 1.1** (all dimensions, no hypotheses). -/
theorem ahs_q22_theorem_1_1 {d : ℕ} (X : Finset (IntPt d)) :
    ((ObsSet X).Infinite ↔ HasArithLine (ObsSet X)) ∧
    ((ObsSet X).Infinite ↔ HasArithRay (ObsSet X)) :=
  ⟨⟨arith_line_of_infinite_obs X,
      fun h => hasArithRay_imp_infinite (hasArithLine_imp_hasArithRay h)⟩,
    ⟨fun h => hasArithLine_imp_hasArithRay (arith_line_of_infinite_obs X h),
      hasArithRay_imp_infinite⟩⟩

variable {d : ℕ}

/-- `y ∈ C_q = q + cone(q - X)`. -/
def InObsCone (X : Finset (IntPt d)) (q y : IntPt d) : Prop :=
  ∃ μ : IntPt d → ℝ, (∀ x ∈ X, 0 ≤ μ x) ∧
    ∀ i, (y i : ℝ) - q i = ∑ x ∈ X, μ x * ((q i : ℝ) - x i)

lemma inObsCone_self (X : Finset (IntPt d)) (q : IntPt d) : InObsCone X q q :=
  ⟨0, fun _ _ => le_refl 0, fun i => by simp⟩

lemma inObsCone_trans {X : Finset (IntPt d)} {q z y : IntPt d} (h1 : InObsCone X z y)
    (h2 : InObsCone X q z) : InObsCone X q y := by
  obtain ⟨μ, hμ0, hμ⟩ := h1
  obtain ⟨ν, hν0, hν⟩ := h2
  refine ⟨fun x => (∑ x' ∈ X, μ x') * ν x + μ x + ν x, fun x hx =>
    add_nonneg (add_nonneg (mul_nonneg (Finset.sum_nonneg hμ0) (hν0 x hx)) (hμ0 x hx)) (hν0 x hx),
    fun i => ?_⟩
  have e1 := hμ i
  have e2 := hν i
  have e3 : ∑ x ∈ X, μ x * ((z i : ℝ) - x i) =
      (∑ x ∈ X, μ x) * ((z i : ℝ) - q i) + ∑ x ∈ X, μ x * ((q i : ℝ) - x i) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e4 : ∑ x ∈ X, ((∑ x' ∈ X, μ x') * ν x + μ x + ν x) * ((q i : ℝ) - x i) =
      (∑ x' ∈ X, μ x') * ∑ x ∈ X, ν x * ((q i : ℝ) - x i) +
        ∑ x ∈ X, μ x * ((q i : ℝ) - x i) + ∑ x ∈ X, ν x * ((q i : ℝ) - x i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e4, ← e2]
  linarith

/-- A point of `C_q \ {q}` is not an observer (if `q ∉ X`). -/
lemma not_isObserver_of_inObsCone {X : Finset (IntPt d)} {q y : IntPt d} (hqX : q ∉ X)
    (hqy : q ≠ y) (h : InObsCone X q y) : ¬ IsObserver X y := by
  rintro ⟨hyX, hy⟩
  obtain ⟨μ, hμ0, hμ⟩ := h
  set S := ∑ x ∈ X, μ x with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg hμ0
  have hpos : (0 : ℝ) < 1 + S := by linarith
  have hq_in : InConvHull ((insert y X).image coePt) (coePt q) := by
    rw [inConvHull_insert_iff X y hyX]
    refine ⟨1 / (1 + S), fun x => μ x / (1 + S), by positivity,
      fun x hx => div_nonneg (hμ0 x hx) hpos.le, ?_, fun i => ?_⟩
    · rw [← Finset.sum_div, ← add_div, ← hS, div_self hpos.ne']
    · have h2 : ∑ x ∈ X, μ x * ((q i : ℝ) - x i) = S * q i - ∑ x ∈ X, μ x * x i := by
        rw [hS, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      have h3 : ∑ x ∈ X, μ x / (1 + S) * (x i : ℝ) = (∑ x ∈ X, μ x * x i) / (1 + S) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [h3, div_mul_eq_mul_div, one_mul, ← add_div, div_eq_iff hpos.ne']
      simp only [coePt]
      linear_combination hμ i + h2
  have := hy q hq_in
  rcases Finset.mem_insert.1 this with h | h
  · exact hqy h
  · exact hqX h

/-- Integer points of `conv(S)`. -/
def latPts (S : Finset (IntPt d)) : Set (IntPt d) :=
  {u | coePt u ∈ convexHull ℝ (↑(S.image coePt) : Set (RealPt d))}

lemma mem_hull_of_weights (X : Finset (IntPt d)) (c : IntPt d → ℝ) (hc0 : ∀ x ∈ X, 0 ≤ c x)
    (hc1 : ∑ x ∈ X, c x = 1) (z : RealPt d) (hz : ∀ i, ∑ x ∈ X, c x * (x i : ℝ) = z i) :
    z ∈ convexHull ℝ (↑(X.image coePt) : Set (RealPt d)) := by
  have hzeq : z = ∑ x ∈ X, c x • coePt x := by
    ext i
    rw [Finset.sum_apply, ← hz i]
    simp [coePt]
  rw [hzeq]
  exact (convex_convexHull ℝ _).sum_mem hc0 hc1 fun x hx =>
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem coePt hx))

lemma latPts_finite (S : Finset (IntPt d)) : (latPts S).Finite := by
  classical
  let B : ℝ := ∑ p ∈ S.image coePt, ∑ j, |p j|
  refine (finite_box d B).subset fun u hu => ?_
  have hu' := (inConvHull_iff_mem_convexHull _ _).2 hu
  obtain ⟨w, hw0, hw1, hwz⟩ := hu'
  intro k
  have hk := hwz k
  simp only [coePt] at hk
  rw [← hk]
  calc |∑ p ∈ S.image coePt, w p * p k| ≤ ∑ p ∈ S.image coePt, |w p * p k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S.image coePt, |p k| := Finset.sum_le_sum fun p hp => by
        rw [abs_mul, abs_of_nonneg (hw0 p hp)]
        have hle : w p ≤ 1 := (Finset.single_le_sum hw0 hp).trans hw1.le
        nlinarith [abs_nonneg (p k)]
    _ ≤ B := Finset.sum_le_sum fun p _ =>
        Finset.single_le_sum (f := fun j => |p j|) (fun j _ => abs_nonneg (p j)) (Finset.mem_univ k)

/-- Every non-observer outside a lattice-convex `X` lies in the cone `C_q` of an observer
`q ≠ y`.  Descent on the number of integer points of `conv(X ∪ {y})`. -/
theorem exists_observer_cone {X : Finset (IntPt d)} (hX : IsLatticeConvex X) :
    ∀ y : IntPt d, y ∉ X → ¬ IsObserver X y →
      ∃ q, IsObserver X q ∧ q ≠ y ∧ InObsCone X q y := by
  classical
  suffices H : ∀ n : ℕ, ∀ y : IntPt d, (latPts (insert y X)).ncard = n → y ∉ X →
      ¬ IsObserver X y → ∃ q, IsObserver X q ∧ q ≠ y ∧ InObsCone X q y from
    fun y => H _ y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hn hyX hnobs
  obtain ⟨z, hz, hzn⟩ : ∃ z, InConvHull ((insert y X).image coePt) (coePt z) ∧
      z ∉ insert y X := by
    by_contra hcon
    push Not at hcon
    exact hnobs ⟨hyX, fun z hz => hcon z hz⟩
  have hzy : z ≠ y := fun h => hzn (h ▸ Finset.mem_insert_self _ _)
  have hzX : z ∉ X := fun h => hzn (Finset.mem_insert_of_mem h)
  have hzhull := (inConvHull_iff_mem_convexHull _ _).1 hz
  rw [inConvHull_insert_iff X y hyX] at hz
  obtain ⟨w0, w, hw0, hw, hw1, hwz⟩ := hz
  have hsumw : ∑ x ∈ X, w x = 1 - w0 := by linarith
  have hw0pos : 0 < w0 := by
    rcases hw0.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hzX
      apply hX z
      rw [inConvHull_iff_mem_convexHull]
      refine mem_hull_of_weights X w hw (by rw [hsumw, ← h, sub_zero]) _ fun i => ?_
      have := hwz i
      rw [← h, zero_mul, zero_add] at this
      exact this
  have hw0lt : w0 < 1 := by
    by_contra hge
    push Not at hge
    have hzero : ∀ x ∈ X, w x = 0 := by
      have hs0 : ∑ x ∈ X, w x = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg hw)
      exact (Finset.sum_eq_zero_iff_of_nonneg hw).1 hs0
    have hw01 : w0 = 1 := by
      have : ∑ x ∈ X, w x = 0 := Finset.sum_eq_zero hzero
      linarith
    apply hzy
    apply coePt_injective
    ext i
    have := hwz i
    rw [Finset.sum_eq_zero (fun x hx => by rw [hzero x hx, zero_mul]), hw01, one_mul,
      add_zero] at this
    simp only [coePt]
    exact this.symm
  have hcone_yz : InObsCone X z y := by
    refine ⟨fun x => w x / w0, fun x hx => div_nonneg (hw x hx) hw0pos.le, fun i => ?_⟩
    have h1 := hwz i
    have h2 : ∑ x ∈ X, w x / w0 * ((z i : ℝ) - x i) =
        ((∑ x ∈ X, w x) * z i - ∑ x ∈ X, w x * x i) / w0 := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by field_simp
    rw [h2, hsumw, eq_div_iff hw0pos.ne']
    simp only [coePt] at h1
    linear_combination h1
  by_cases hzobs : IsObserver X z
  · exact ⟨z, hzobs, hzy, hcone_yz⟩
  · have hsub : latPts (insert z X) ⊆ latPts (insert y X) := by
      intro u hu
      have hsub' : (↑((insert z X).image coePt) : Set (RealPt d)) ⊆
          convexHull ℝ (↑((insert y X).image coePt) : Set (RealPt d)) := by
        intro p hp
        simp only [Finset.coe_image, Finset.coe_insert, Set.image_insert_eq,
          Set.mem_insert_iff] at hp
        rcases hp with rfl | hp
        · exact hzhull
        · exact subset_convexHull ℝ _ (by
            simp only [Finset.coe_image, Finset.coe_insert, Set.image_insert_eq]
            exact Set.mem_insert_of_mem _ hp)
      exact convexHull_min hsub' (convex_convexHull ℝ _) hu
    have hyn : y ∉ latPts (insert z X) := by
      intro hy
      have hy' := (inConvHull_iff_mem_convexHull _ _).2 hy
      rw [inConvHull_insert_iff X z hzX] at hy'
      obtain ⟨t, v, ht0, hv0, hv1, hvy⟩ := hy'
      have hsumv : ∑ x ∈ X, v x = 1 - t := by linarith
      have ht1 : t ≤ 1 := by linarith [Finset.sum_nonneg hv0]
      have hden : 0 < 1 - w0 * t := by nlinarith
      apply hzX
      apply hX z
      rw [inConvHull_iff_mem_convexHull]
      refine mem_hull_of_weights X (fun x => (w0 * v x + w x) / (1 - w0 * t))
        (fun x hx => div_nonneg (add_nonneg (mul_nonneg hw0 (hv0 x hx)) (hw x hx)) hden.le)
        ?_ _ fun i => ?_
      · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsumv, hsumw,
          div_eq_one_iff_eq hden.ne']
        ring
      · have hz1 := hwz i
        have hy1 := hvy i
        simp only [coePt] at hz1 hy1 ⊢
        have h3 : ∑ x ∈ X, (w0 * v x + w x) / (1 - w0 * t) * (x i : ℝ) =
            (w0 * ∑ x ∈ X, v x * x i + ∑ x ∈ X, w x * x i) / (1 - w0 * t) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [h3, div_eq_iff hden.ne']
        linear_combination hz1 + w0 * hy1
    have hyin : y ∈ latPts (insert y X) :=
      subset_convexHull ℝ _ (by
        simp only [Finset.coe_image, Finset.coe_insert, Set.image_insert_eq]
        exact Set.mem_insert _ _)
    have hlt : (latPts (insert z X)).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsub).2 ⟨y, hyin, hyn⟩)
        (latPts_finite _)
    obtain ⟨q, hq, _, hqcone⟩ := ih _ hlt z rfl hzX hzobs
    refine ⟨q, hq, ?_, inObsCone_trans hcone_yz hqcone⟩
    rintro rfl
    exact hnobs hq

/-- **Certificate for finiteness.**  For lattice-convex `X`, `Obs(X)` is finite iff some finite
set of observers has cones covering `ℤ^d \ X`. -/
theorem obs_finite_iff_cert (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    (ObsSet X).Finite ↔ ∃ O : Finset (IntPt d), (∀ q ∈ O, IsObserver X q) ∧
      ∀ y : IntPt d, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y := by
  classical
  constructor
  · intro hfin
    refine ⟨hfin.toFinset, fun q hq => hfin.mem_toFinset.1 hq, fun y => ?_⟩
    by_cases hyX : y ∈ X
    · exact Or.inl hyX
    right
    by_cases hy : IsObserver X y
    · exact ⟨y, hfin.mem_toFinset.2 hy, inObsCone_self X y⟩
    · obtain ⟨q, hq, _, hc⟩ := exists_observer_cone hX y hyX hy
      exact ⟨q, hfin.mem_toFinset.2 hq, hc⟩
  · rintro ⟨O, hO, hcov⟩
    refine O.finite_toSet.subset fun y hy => ?_
    have hy' : IsObserver X y := hy
    rcases hcov y with hyX | ⟨q, hqO, hc⟩
    · exact absurd hyX hy'.1
    · by_cases hqy : q = y
      · subst hqy
        exact hqO
      · exact absurd hy' (not_isObserver_of_inObsCone (hO q hqO).1 hqy hc)

/-- **Both answers of Question 22 have finite certificates.**  For lattice-convex `X`:
`Obs(X)` is finite iff a finite set of observers has cones covering `ℤ^d \ X`, and infinite iff
it contains an arithmetic ray.  Exactly one of the two certificates exists. -/
theorem ahs_q22_certificates (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    ((ObsSet X).Finite ↔ ∃ O : Finset (IntPt d), (∀ q ∈ O, IsObserver X q) ∧
      ∀ y : IntPt d, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y) ∧
    ((ObsSet X).Infinite ↔ ∃ p0 v : IntPt d, v ≠ 0 ∧ ∀ k : ℕ, IsObserver X (linePt p0 v k)) :=
  ⟨obs_finite_iff_cert X hX, (ahs_q22_theorem_1_1 X).2⟩

end AHSQ22

-- Source file Q22H_Ray.lean

/-!
# The ray test without hypotheses (Theorem 1.2, normalized ray `p₀ + k M e₁`)

The original module `AHS_Q22_RayDecide` proves the correctness of Algorithm 4.1 given the
outputs of its linear programs (`ConstantFiberSpec`) and a finite set `Z` covering the
feasible projections.  Here these outputs are shown to exist: the weight polytopes `Λ(z'')`
are convex hulls of finitely many rational points (module `Q22F_Poly`), so in the
constant-slope case `λ₀`, `L`, `U` are rational and attained, and `Z` can be taken inside a box.
The result is an unconditional equivalence between `p₀ + ℤ_{≥0} M e₁ ⊆ Obs(X)` and the checks
of Algorithm 4.1.
-/

namespace AHSQ22

open scoped BigOperators

variable {m : ℕ} (X : Finset (IntPt (1 + m))) (c : IntPt m)

/-- Finitely many rational weight vectors whose convex hull is `Λ(z'')`. -/
structure RayVerts (z'' : IntPt m) where
  s : ℕ
  hs : 0 < s
  lam : Fin s → ℚ
  cw : Fin s → IntPt (1 + m) → ℚ
  feas : ∀ i, InWeightPoly X c z'' (lam i : ℝ) (fun x => (cw i x : ℝ))
  decomp : ∀ w0 wt, InWeightPoly X c z'' w0 wt → ∃ μ : Fin s → ℝ, (∀ i, 0 ≤ μ i) ∧
    ∑ i, μ i = 1 ∧ w0 = ∑ i, μ i * (lam i : ℝ) ∧ ∀ x ∈ X, wt x = ∑ i, μ i * (cw i x : ℝ)

theorem exists_rayVerts (z'' : IntPt m) (hfe : ∃ w0 wt, InWeightPoly X c z'' w0 wt) :
    Nonempty (RayVerts X c z'') := by
  classical
  let A : Option (Fin m) → Option {x // x ∈ X} → ℚ := fun k i =>
    Option.elim k 1 (fun j => Option.elim i (c j : ℚ) (fun x => (tailI x.1 j : ℚ)))
  let b : Option (Fin m) → ℚ := fun k => Option.elim k 1 (fun j => (z'' j : ℚ))
  let toω : ℝ → (IntPt (1 + m) → ℝ) → Option {x // x ∈ X} → ℝ := fun w0 wt i =>
    Option.elim i w0 (fun x => wt x.1)
  have hto : ∀ w0 wt, InWeightPoly X c z'' w0 wt → toω w0 wt ∈ polyR A b := by
    intro w0 wt hf
    refine ⟨fun i => ?_, fun k => ?_⟩
    · rcases i with _ | x
      · exact hf.1
      · exact hf.2.1 x.1 x.2
    · rcases k with _ | j
      · rw [Fintype.sum_option]
        simp only [A, b, toω, Option.elim, Rat.cast_one, one_mul]
        rw [Finset.sum_coe_sort X (fun x => wt x)]
        exact hf.2.2.1
      · rw [Fintype.sum_option]
        simp only [A, b, toω, Option.elim, Rat.cast_intCast]
        rw [Finset.sum_coe_sort X (fun x => (tailI x j : ℝ) * wt x)]
        rw [← hf.2.2.2 j]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro x _
          ring
  have hof : ∀ ω ∈ polyR A b,
      InWeightPoly X c z'' (ω none) (fun x => if h : x ∈ X then ω (some ⟨x, h⟩) else 0) := by
    intro ω hω
    have hrow : ∀ k, ∑ i, (A k i : ℝ) * ω i = b k := hω.2
    have hsumX : ∀ g : IntPt (1 + m) → ℝ,
        ∑ x ∈ X, (if h : x ∈ X then ω (some ⟨x, h⟩) else 0) * g x =
          ∑ x : {x // x ∈ X}, ω (some x) * g x.1 := by
      intro g
      rw [← Finset.sum_coe_sort X]
      apply Finset.sum_congr rfl
      intro x _
      simp [x.2]
    refine ⟨hω.1 none, fun x hx => ?_, ?_, fun j => ?_⟩
    · simp only [hx, dite_true]
      exact hω.1 _
    · have h0 := hrow none
      rw [Fintype.sum_option] at h0
      simp only [A, b, Option.elim, Rat.cast_one, one_mul] at h0
      have e := hsumX (fun _ => 1)
      simp only [mul_one] at e
      rw [e]
      exact h0
    · have hj := hrow (some j)
      rw [Fintype.sum_option] at hj
      simp only [A, b, Option.elim, Rat.cast_intCast] at hj
      rw [hsumX (fun x => (tailI x j : ℝ)), ← hj]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro x _
        ring
  have hbdd : ∀ ω ∈ polyR A b, ∀ i, ω i ≤ 1 := by
    intro ω hω i
    have h0 := hω.2 none
    simp only [A, b, Option.elim, Rat.cast_one, one_mul] at h0
    have h1 : ω i ≤ ∑ j, ω j := Finset.single_le_sum (fun j _ => hω.1 j) (Finset.mem_univ i)
    linarith
  obtain ⟨E, hE, hsub⟩ := polyR_subset_convexHull_rat A b hbdd
  obtain ⟨w00, wt0, hf0⟩ := hfe
  have hEne : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with h | h
    · exfalso
      have := hsub (hto w00 wt0 hf0)
      rw [h, Finset.coe_empty, Set.image_empty, convexHull_empty] at this
      exact this
    · exact h
  let s := E.card
  have hs : 0 < s := Finset.card_pos.mpr hEne
  let ev : Fin s → Option {x // x ∈ X} → ℚ := fun i => (E.equivFin.symm i).1
  have hev : ∀ i, ev i ∈ E := fun i => (E.equivFin.symm i).2
  let lam : Fin s → ℚ := fun i => ev i none
  let cw : Fin s → IntPt (1 + m) → ℚ := fun i x => if h : x ∈ X then ev i (some ⟨x, h⟩) else 0
  have hcw : ∀ i, (fun x => (cw i x : ℝ)) =
      (fun x => if h : x ∈ X then castQ (ev i) (some ⟨x, h⟩) else 0) := by
    intro i
    funext x
    by_cases h : x ∈ X <;> simp [cw, h, castQ]
  have hsumE : ∀ g : (Option {x // x ∈ X} → ℝ) → ℝ,
      ∑ y ∈ E.image castQ, g y = ∑ i : Fin s, g (castQ (ev i)) := by
    intro g
    rw [Finset.sum_image (fun a _ b _ h => castQ_injective h)]
    rw [← Finset.sum_coe_sort E]
    exact (Equiv.sum_comp E.equivFin.symm (fun e => g (castQ e.1))).symm
  refine ⟨⟨s, hs, lam, cw, fun i => ?_, fun w0 wt hf => ?_⟩⟩
  · rw [hcw i]
    exact hof _ (hE _ (hev i))
  · have hmem := hsub (hto w0 wt hf)
    rw [← Finset.coe_image, Finset.mem_convexHull] at hmem
    obtain ⟨ν, hν0, hν1, hνc⟩ := hmem
    rw [Finset.centerMass_eq_of_sum_1 _ _ hν1] at hνc
    have hcoord : ∀ k, toω w0 wt k = ∑ i : Fin s, ν (castQ (ev i)) * castQ (ev i) k := by
      intro k
      rw [← hνc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id]
      exact hsumE (fun y => ν y * y k)
    refine ⟨fun i => ν (castQ (ev i)), fun i => hν0 _ (Finset.mem_image_of_mem _ (hev i)),
      ?_, ?_, fun x hx => ?_⟩
    · rw [← hν1]
      exact (hsumE ν).symm
    · have := hcoord none
      simpa [toω, castQ, lam] using this
    · have := hcoord (some ⟨x, hx⟩)
      simpa [toω, castQ, cw, hx] using this

/-- In the constant-slope case the linear programs of Algorithm 4.1 have rational optimal
values, attained at feasible points. -/
theorem exists_constantFiberSpec (z'' : IntPt m) (hfe : ∃ w0 wt, InWeightPoly X c z'' w0 wt)
    (hconst : ∀ w1 w2 wt1 wt2, InWeightPoly X c z'' w1 wt1 → InWeightPoly X c z'' w2 wt2 →
      w1 = w2) :
    Nonempty (ConstantFiberSpec X c z'') := by
  classical
  obtain ⟨V⟩ := exists_rayVerts X c z'' hfe
  have hne : (Finset.univ : Finset (Fin V.s)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, V.hs⟩⟩
  let f : Fin V.s → ℚ := fun i => ∑ x ∈ X, V.cw i x * (headI x : ℚ)
  have hf : ∀ i, ((f i : ℚ) : ℝ) = ∑ x ∈ X, (V.cw i x : ℝ) * (headI x : ℝ) := by
    intro i
    simp [f]
  let i0 : Fin V.s := ⟨0, V.hs⟩
  obtain ⟨iL, -, hiL⟩ := Finset.exists_min_image Finset.univ f hne
  obtain ⟨iU, -, hiU⟩ := Finset.exists_max_image Finset.univ f hne
  have hlamc : ∀ i, (V.lam i : ℝ) = V.lam i0 := fun i => hconst _ _ _ _ (V.feas i) (V.feas i0)
  have hval : ∀ w0 wt, InWeightPoly X c z'' w0 wt →
      ∃ μ : Fin V.s → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧
        ∑ x ∈ X, wt x * (headI x : ℝ) = ∑ i, μ i * (f i : ℝ) := by
    intro w0 wt hw
    obtain ⟨μ, hμ0, hμ1, -, hwt⟩ := V.decomp w0 wt hw
    refine ⟨μ, hμ0, hμ1, ?_⟩
    calc ∑ x ∈ X, wt x * (headI x : ℝ)
        = ∑ x ∈ X, (∑ i, μ i * (V.cw i x : ℝ)) * (headI x : ℝ) :=
          Finset.sum_congr rfl fun x hx => by rw [hwt x hx]
      _ = ∑ i, μ i * (f i : ℝ) := by
          simp only [hf, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  refine ⟨⟨V.lam i0, f iL, f iU, fun w0 wt hw => ?_, fun w0 wt hw => ?_, ?_, ?_⟩⟩
  · exact hconst _ _ _ _ hw (V.feas i0)
  · obtain ⟨μ, hμ0, hμ1, he⟩ := hval w0 wt hw
    rw [he]
    constructor
    · calc ((f iL : ℚ) : ℝ) = ∑ i, μ i * (f iL : ℝ) := by rw [← Finset.sum_mul, hμ1, one_mul]
        _ ≤ ∑ i, μ i * (f i : ℝ) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast hiL i (Finset.mem_univ i)) (hμ0 i)
    · calc ∑ i, μ i * (f i : ℝ) ≤ ∑ i, μ i * (f iU : ℝ) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast hiU i (Finset.mem_univ i)) (hμ0 i)
        _ = ((f iU : ℚ) : ℝ) := by rw [← Finset.sum_mul, hμ1, one_mul]
  · refine ⟨fun x => (V.cw iL x : ℝ), ?_, (hf iL).symm⟩
    have := V.feas iL
    rwa [hlamc iL] at this
  · refine ⟨fun x => (V.cw iU x : ℝ), ?_, (hf iU).symm⟩
    have := V.feas iU
    rwa [hlamc iU] at this

/-- Over `c` itself the only weight is the apex, so `λ₀(c) = 1` forces `L = U = 0`. -/
lemma constantFiberSpec_c_clean (sp : ConstantFiberSpec X c c) (h1 : sp.lam0 = 1) :
    sp.L = 0 ∧ sp.U = 0 := by
  have key : ∀ wt : IntPt (1 + m) → ℝ, InWeightPoly X c c (sp.lam0 : ℝ) wt →
      ∑ x ∈ X, wt x * (headI x : ℝ) = 0 := by
    intro wt hw
    obtain ⟨-, hw0, hw1, -⟩ := hw
    rw [h1, Rat.cast_one] at hw1
    have hs : ∑ x ∈ X, wt x = 0 := by linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hw0).1 hs
    exact Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]
  obtain ⟨wL, hwL, hL⟩ := sp.hL_attained
  obtain ⟨wU, hwU, hU⟩ := sp.hU_attained
  constructor
  · have := (key wL hwL).symm.trans hL
    exact_mod_cast this.symm
  · have := (key wU hwU).symm.trans hU
    exact_mod_cast this.symm

/-- The feasible projections lie in a box. -/
lemma inWeightPoly_bound {z'' : IntPt m} {w0 : ℝ} {wt : IntPt (1 + m) → ℝ}
    (hw : InWeightPoly X c z'' w0 wt) (j : Fin m) :
    |(z'' j : ℝ)| ≤ |(c j : ℝ)| + ∑ x ∈ X, |(tailI x j : ℝ)| := by
  obtain ⟨hw0, hwx, hw1, hwz⟩ := hw
  rw [← hwz j]
  have hw0le : w0 ≤ 1 := by linarith [Finset.sum_nonneg hwx]
  calc |w0 * (c j : ℝ) + ∑ x ∈ X, wt x * (tailI x j : ℝ)|
      ≤ |w0 * (c j : ℝ)| + |∑ x ∈ X, wt x * (tailI x j : ℝ)| := abs_add_le _ _
    _ ≤ |(c j : ℝ)| + ∑ x ∈ X, |(tailI x j : ℝ)| := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_of_nonneg hw0]
          nlinarith [abs_nonneg (c j : ℝ)]
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
          rw [abs_mul, abs_of_nonneg (hwx x hx)]
          have hle : wt x ≤ 1 := by
            have := Finset.single_le_sum hwx hx
            linarith
          nlinarith [abs_nonneg (tailI x j : ℝ)]

/-- **Theorem 1.2 (normalized ray), unconditional.**  For a ray `p₀ + k M e₁` (`M > 0`) that
avoids `X`, the ray lies in `Obs(X)` iff `w₀` is constant on every weight polytope `Λ(z'')`
and, for the resulting rational data `λ₀(z'')`, `L(z'')`, `U(z'')` on a finite set `Z` of
feasible projections, the finite checks of Algorithm 4.1 succeed. -/
theorem ray_test_iff (a0 : ℤ) (M : ℕ) (hM : 0 < M)
    (hray_not_X : ∀ k : ℕ, rayPt a0 M c k ∉ X) :
    (∀ k : ℕ, IsObserver X (rayPt a0 M c k)) ↔
      (∀ z'' w1 w2 wt1 wt2, InWeightPoly X c z'' w1 wt1 → InWeightPoly X c z'' w2 wt2 →
        w1 = w2) ∧
      ∃ (Z : Finset (IntPt m)) (_ : ∀ z'' w0 wt, InWeightPoly X c z'' w0 wt → z'' ∈ Z)
        (specs : ∀ z'' ∈ Z, ConstantFiberSpec X c z''),
        ∀ z'' (hz : z'' ∈ Z),
          if (specs z'' hz).lam0 = 0 then
            FixedFiberClean X z'' (specs z'' hz).L (specs z'' hz).U
          else if z'' = c then
            (specs z'' hz).lam0 = 1
          else
            MovingFiberClean a0 M (specs z'' hz).lam0 (specs z'' hz).L (specs z'' hz).U := by
  classical
  constructor
  · intro hall
    have hconst : ∀ z'' w1 w2 wt1 wt2, InWeightPoly X c z'' w1 wt1 →
        InWeightPoly X c z'' w2 wt2 → w1 = w2 := by
      intro z'' w1 w2 wt1 wt2 h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact growing_fiber_breaks_ray X a0 M hM c z'' w1 w2 wt1 wt2 h1 h2 hlt hall
      · exact growing_fiber_breaks_ray X a0 M hM c z'' w2 w1 wt2 wt1 h2 h1 hlt hall
    refine ⟨hconst, ?_⟩
    let B : Fin m → ℤ := fun j => ⌈|(c j : ℝ)| + ∑ x ∈ X, |(tailI x j : ℝ)|⌉
    let Z : Finset (IntPt m) := (Fintype.piFinset fun j => Finset.Icc (-B j) (B j)).filter
      fun z'' => ∃ w0 wt, InWeightPoly X c z'' w0 wt
    have hZ : ∀ z'' w0 wt, InWeightPoly X c z'' w0 wt → z'' ∈ Z := by
      intro z'' w0 wt hw
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, w0, wt, hw⟩
      have := int_bound_of_abs_le (z'' j) _ (inWeightPoly_bound X c hw j)
      exact Finset.mem_Icc.2 this
    have hfeas : ∀ z'' ∈ Z, ∃ w0 wt, InWeightPoly X c z'' w0 wt :=
      fun z'' hz => (Finset.mem_filter.1 hz).2
    let specs : ∀ z'' ∈ Z, ConstantFiberSpec X c z'' := fun z'' hz =>
      Classical.choice (exists_constantFiberSpec X c z'' (hfeas z'' hz) (hconst z''))
    refine ⟨Z, hZ, specs, ?_⟩
    exact (constant_slope_ray_iff X a0 M c hray_not_X Z hZ specs
      (fun hc h1 => constantFiberSpec_c_clean X c _ h1)).1 hall
  · rintro ⟨-, Z, hZ, specs, hcond⟩
    exact (constant_slope_ray_iff X a0 M c hray_not_X Z hZ specs
      (fun hc h1 => constantFiberSpec_c_clean X c _ h1)).2 hcond

end AHSQ22

-- Source file Q22H_Main.lean

/-!
# Theorems 1.1–1.3 of the paper: the formalized statements

* `ahs_q22_theorem_1_1` (in `Q22H_Cert`): infinite ↔ arithmetic line ↔ arithmetic ray.
* `ahs_q22_ray_test`: for an arbitrary ray `p₀ + ℤ_{≥0} v` (`v ≠ 0`) there is a unimodular map
  normalizing it to `p₀' + k M e₁`, and the ray lies in `Obs(X)` iff the checks of
  Algorithm 4.1 (step 1, step 3, step 4) succeed for the normalized data.
* `ahs_q22_dovetail`: the two certificates searched by the two procedures in the proof of
  Theorem 1.3 — a finite set of observers whose cones cover `ℤ^d \ X`, and an arithmetic ray of
  observers — exist in complementary cases; a covering set of observers equals `Obs(X)`; and
  observers not yet found are never covered (`obs_outside_cones`).
-/

namespace AHSQ22

open scoped BigOperators

/-- Every nonzero integer vector is carried by a unimodular matrix to `M e_{i₀}` with `M > 0`. -/
lemma exists_unimod_mulVec_single {d : ℕ} (v : IntPt d) (hv : v ≠ 0) (i0 : Fin d) :
    ∃ (U Uinv : Matrix (Fin d) (Fin d) ℤ) (M : ℕ), 0 < M ∧ U * Uinv = 1 ∧ Uinv * U = 1 ∧
      U.mulVec v = Pi.single i0 (M : ℤ) := by
  cases d with
  | zero => exact i0.elim0
  | succ n =>
  obtain ⟨V, g, hg, hV⟩ := exists_unit_vecMul_eq_single n _ v rfl hv
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).transpose
  let Ai : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    ((V⁻¹ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).transpose
  have h1 : A * Ai = 1 := by
    simp only [A, Ai]
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  have h2 : Ai * A = 1 := by
    simp only [A, Ai]
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hAv : A.mulVec v = Pi.single (Fin.last n) g := by
    simp only [A]
    rw [Matrix.mulVec_transpose, hV]
  let σ := Equiv.swap i0 (Fin.last n)
  let B := A.submatrix σ id
  let Bi := Ai.submatrix id σ
  have hB1 : B * Bi = 1 := by
    have e := Matrix.submatrix_mul A Ai σ id σ Function.bijective_id
    rw [h1, Matrix.submatrix_one_equiv] at e
    exact e.symm
  have hB2 : Bi * B = 1 := by
    have e := Matrix.submatrix_mul Ai A id σ id σ.bijective
    rw [h2, Matrix.submatrix_id_id] at e
    exact e.symm
  have hBv : B.mulVec v = Pi.single i0 g := by
    funext i
    have e := congrFun hAv (σ i)
    simp only [Matrix.mulVec, dotProduct] at e
    simp only [B, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
    rw [e]
    by_cases hi : i = i0
    · subst hi
      simp [σ, Equiv.swap_apply_left]
    · have hσ : σ i ≠ Fin.last n := by
        intro h
        apply hi
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
        exact h
      rw [Pi.single_eq_of_ne hσ, Pi.single_eq_of_ne hi]
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · refine ⟨-B, -Bi, (-g).toNat, by omega, by rw [neg_mul_neg, hB1], by rw [neg_mul_neg, hB2], ?_⟩
    rw [Matrix.neg_mulVec, hBv, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -g), Pi.single_neg]
  · exact ⟨B, Bi, g.toNat, by omega, hB1, hB2, by rw [hBv, Int.toNat_of_nonneg hpos.le]⟩

lemma natAdd_ne_head {m : ℕ} (j : Fin m) :
    Fin.natAdd 1 j ≠ Fin.castAdd m (⟨0, Nat.zero_lt_one⟩ : Fin 1) := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

/-- Normalization of a ray: a unimodular map carries `p₀ + k v` to `p₀' + k M e₁`. -/
theorem ray_normalize {m : ℕ} (p0 v : IntPt (1 + m)) (hv : v ≠ 0) :
    ∃ (T : UnimodularAffine (1 + m)) (M : ℕ), 0 < M ∧ ∀ k : ℕ,
      T.applyI (linePt p0 v k) = rayPt (headI (T.applyI p0)) M (tailI (T.applyI p0)) k := by
  obtain ⟨U, Ui, M, hM, h1, h2, hU⟩ :=
    exists_unimod_mulVec_single v hv (Fin.castAdd m (⟨0, Nat.zero_lt_one⟩ : Fin 1))
  let T : UnimodularAffine (1 + m) := ⟨U, Ui, 0, h1, h2⟩
  refine ⟨T, M, hM, fun k => ?_⟩
  have hlin : ∀ i, T.applyI (linePt p0 v k) i =
      T.applyI p0 i + (k : ℤ) *
        (Pi.single (Fin.castAdd m (⟨0, Nat.zero_lt_one⟩ : Fin 1)) (M : ℤ) : IntPt (1 + m)) i := by
    intro i
    have e := congrFun hU i
    simp only [Matrix.mulVec, dotProduct] at e
    simp only [UnimodularAffine.applyI, linePt, T, Pi.zero_apply, add_zero]
    rw [← e, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [← consI_head_tail (T.applyI (linePt p0 v k))]
  unfold rayPt
  congr 1
  · unfold headI
    rw [hlin, Pi.single_eq_same]
  · funext j
    unfold tailI
    rw [hlin, Pi.single_eq_of_ne (natAdd_ne_head j), mul_zero, add_zero]

lemma rayPt_eq_iff {m : ℕ} (a0 : ℤ) (M : ℕ) (c : IntPt m) (k : ℕ) (x : IntPt (1 + m)) :
    rayPt a0 M c k = x ↔ headI x = a0 + k * M ∧ tailI x = c := by
  constructor
  · rintro rfl
    exact ⟨headI_consI _ _, tailI_consI _ _⟩
  · rintro ⟨h1, h2⟩
    rw [← consI_head_tail x, h1, h2]
    rfl

/-- Step 1 of Algorithm 4.1: the ray avoids `X` iff no point of `X` lies on it. -/
lemma ray_avoids_iff {m : ℕ} (X : Finset (IntPt (1 + m))) (a0 : ℤ) (M : ℕ) (c : IntPt m)
    (hM : 0 < M) :
    (∀ k : ℕ, rayPt a0 M c k ∉ X) ↔
      ∀ x ∈ X, ¬ (tailI x = c ∧ a0 ≤ headI x ∧ (M : ℤ) ∣ headI x - a0) := by
  constructor
  · rintro h x hx ⟨hc, hle, t, ht⟩
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    have ht0 : 0 ≤ t := by
      by_contra hneg
      push Not at hneg
      nlinarith
    apply h t.toNat
    have hx' : rayPt a0 M c t.toNat = x := by
      rw [rayPt_eq_iff]
      refine ⟨?_, hc⟩
      rw [Int.toNat_of_nonneg ht0]
      linarith
    rw [hx']
    exact hx
  · rintro h k hk
    obtain ⟨h1, h2⟩ := (rayPt_eq_iff a0 M c k _).1 rfl
    refine h _ hk ⟨h2, ?_, ⟨k, ?_⟩⟩
    · rw [h1]
      have : (0 : ℤ) ≤ (k : ℤ) * M := by positivity
      linarith
    · rw [h1]
      ring

/-- The checks of Algorithm 4.1 for normalized data `p₀ = (a₀, c)`, `v = M e₁`:
step 1 (the ray avoids `X`), step 3 (`w₀` constant on every `Λ(z'')`), and step 4 (the fixed
and moving fiber checks for the rational optima `λ₀`, `L`, `U` on a finite set `Z`). -/
def RayChecks {m : ℕ} (X : Finset (IntPt (1 + m))) (a0 : ℤ) (M : ℕ) (c : IntPt m) : Prop :=
  (∀ x ∈ X, ¬ (tailI x = c ∧ a0 ≤ headI x ∧ (M : ℤ) ∣ headI x - a0)) ∧
  (∀ z'' w1 w2 wt1 wt2, InWeightPoly X c z'' w1 wt1 → InWeightPoly X c z'' w2 wt2 → w1 = w2) ∧
  ∃ (Z : Finset (IntPt m)) (_ : ∀ z'' w0 wt, InWeightPoly X c z'' w0 wt → z'' ∈ Z)
    (specs : ∀ z'' ∈ Z, ConstantFiberSpec X c z''),
    ∀ z'' (hz : z'' ∈ Z),
      if (specs z'' hz).lam0 = 0 then
        FixedFiberClean X z'' (specs z'' hz).L (specs z'' hz).U
      else if z'' = c then
        (specs z'' hz).lam0 = 1
      else
        MovingFiberClean a0 M (specs z'' hz).lam0 (specs z'' hz).L (specs z'' hz).U

theorem normalized_ray_iff {m : ℕ} (X : Finset (IntPt (1 + m))) (a0 : ℤ) (M : ℕ) (c : IntPt m)
    (hM : 0 < M) :
    (∀ k : ℕ, IsObserver X (rayPt a0 M c k)) ↔ RayChecks X a0 M c := by
  constructor
  · intro hall
    have hnot : ∀ k, rayPt a0 M c k ∉ X := fun k => (hall k).1
    exact ⟨(ray_avoids_iff X a0 M c hM).1 hnot, (ray_test_iff X c a0 M hM hnot).1 hall⟩
  · rintro ⟨h1, h2⟩
    exact (ray_test_iff X c a0 M hM ((ray_avoids_iff X a0 M c hM).2 h1)).2 h2

/-- **Theorem 1.2** (all dimensions, arbitrary ray, no hypotheses). -/
theorem ahs_q22_ray_test {m : ℕ} (X : Finset (IntPt (1 + m))) (p0 v : IntPt (1 + m))
    (hv : v ≠ 0) :
    ∃ (T : UnimodularAffine (1 + m)) (M : ℕ), 0 < M ∧
      ((∀ k : ℕ, IsObserver X (linePt p0 v k)) ↔
        RayChecks (X.image T.applyI) (headI (T.applyI p0)) M (tailI (T.applyI p0))) := by
  obtain ⟨T, M, hM, hT⟩ := ray_normalize p0 v hv
  refine ⟨T, M, hM, ?_⟩
  rw [← normalized_ray_iff _ _ _ _ hM]
  exact forall_congr' fun k => by rw [T.isObserver_iff_map X, hT k]

variable {d : ℕ}

/-- Invariant of Procedure 1: an observer not yet listed is not covered by the cones of the
listed observers, so `ℤ^d \ S` stays nonempty while observers remain. -/
lemma obs_outside_cones (X : Finset (IntPt d)) (O : Finset (IntPt d))
    (hO : ∀ q ∈ O, IsObserver X q) (y : IntPt d) (hy : IsObserver X y) (hyO : y ∉ O) :
    y ∉ X ∧ ∀ q ∈ O, ¬ InObsCone X q y :=
  ⟨hy.1, fun q hq hc => not_isObserver_of_inObsCone (hO q hq).1
    (fun h : q = y => hyO (h ▸ hq)) hc hy⟩

/-- A covering set of observers is the whole observer set. -/
lemma obs_eq_of_cover (X : Finset (IntPt d)) (O : Finset (IntPt d))
    (hO : ∀ q ∈ O, IsObserver X q) (hcov : ∀ y : IntPt d, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y) :
    ObsSet X = ↑O := by
  ext y
  constructor
  · intro hy
    have hy' : IsObserver X y := hy
    by_contra hyO
    rcases hcov y with hyX | ⟨q, hq, hc⟩
    · exact hy'.1 hyX
    · exact (obs_outside_cones X O hO y hy' hyO).2 q hq hc
  · intro hy
    exact hO y hy

/-- **Theorem 1.3, mathematical content.**  For lattice-convex `X`, exactly one of the two
certificates searched in the proof of Theorem 1.3 exists: a finite set of observers whose
cones cover `ℤ^d \ X` (and then it equals `Obs(X)`), or an arithmetic ray of observers
(and then `Obs(X)` is infinite). -/
theorem ahs_q22_dovetail (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    ((∃ O : Finset (IntPt d), (∀ q ∈ O, IsObserver X q) ∧
        ∀ y : IntPt d, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y) ↔
      ¬ ∃ p0 v : IntPt d, v ≠ 0 ∧ ∀ k : ℕ, IsObserver X (linePt p0 v k)) ∧
    (∀ O : Finset (IntPt d), (∀ q ∈ O, IsObserver X q) →
        (∀ y : IntPt d, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y) → ObsSet X = ↑O) ∧
    ((∃ p0 v : IntPt d, v ≠ 0 ∧ ∀ k : ℕ, IsObserver X (linePt p0 v k)) ↔ (ObsSet X).Infinite) := by
  obtain ⟨hfin, hinf⟩ := ahs_q22_certificates X hX
  refine ⟨?_, fun O hO hcov => obs_eq_of_cover X O hO hcov, hinf.symm⟩
  rw [← hfin, ← hinf, Set.not_infinite]

end AHSQ22

-- Source file AHS_Q22_All.lean

/-!
# Entry point: all modules of the formalization

Main statements (namespace `AHSQ22`): `ahs_q22_theorem_1_1` (Theorem 1.1),
`ahs_q22_ray_test` (Theorem 1.2), `ahs_q22_dovetail` (Theorem 1.3, mathematical content),
`khinchin_flatness` (flatness theorem), `ahs_q22_width2_4d_witness` (Proposition 5.1).
-/

-- Source file AHS_Q22_Effective.lean

/-!
# AHS Question 22 in all dimensions. Executable decision with witnesses

The main interface is `AHSQ22.Effective.run`. It checks the lattice-convexity
promise and returns either the full observer set or an infinite arithmetic
ray. See `run_spec` and `ahs_q22_all_dims`. The ray decision procedure
`rayDecision` is executable on its own. The last section also verifies
the lattice width of the 15-point example.
-/

/-! ## 1. Deciding Boolean combinations of integral linear tests -/

/-!
A decision procedure for universal Boolean combinations of integral affine signs.
Read all coordinates simultaneously, least significant signed digit first. A state
is the vector of carries. Each reachable state is realized by an integer point;
bounded carries make the saturation a terminating computation.
-/
namespace AHSQ22.Effective
namespace Digits
variable {ι α : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

def digits (α : Type) [Fintype α] [DecidableEq α] : Finset (α → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-1) 1

def step (A : ι → α → ℤ) (b : ι → ℤ) (z : α → ℤ) : ι → ℤ :=
  fun i => (b i + ∑ j, A i j * z j) / 2

def marks (A : ι → α → ℤ) (b : ι → ℤ) (x : α → ℤ) : ι → Bool :=
  fun i => decide (0 ≤ b i + ∑ j, A i j * x j)

variable (A : ι → α → ℤ)

omit [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem shift (b : ι → ℤ) (z x : α → ℤ) :
    marks A (step A b z) x = marks A b (fun j => z j + 2 * x j) := by
  funext i
  have h : ∑ j, A i j * (z j + 2 * x j) =
      ∑ j, A i j * z j + 2 * ∑ j, A i j * x j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [marks, step, h]
  congr 1
  apply propext
  omega

def grow (S : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  S ∪ S.biUnion fun c => (digits α).image (step A c)

def layers (b : ι → ℤ) : ℕ → Finset (ι → ℤ)
  | 0 => {b}
  | n + 1 => grow A (layers b n)

omit [DecidableEq ι] in
theorem mem_grow (S : Finset (ι → ℤ)) (c : ι → ℤ) :
    c ∈ grow A S ↔ c ∈ S ∨ ∃ a ∈ S, ∃ z ∈ digits α, step A a z = c := by
  simp [grow]

theorem stable (b : ι → ℤ) : ∃ n, layers A b (n+1) = layers A b n := by
  let B : ι → ℤ := fun i => |b i| + ∑ j, |A i j|
  let box := Fintype.piFinset fun i => Finset.Icc (-B i) (B i)
  have hb : ∀ n, layers A b n ⊆ box := by
    intro n
    induction n with
    | zero =>
      intro c hc
      simp only [layers, Finset.mem_singleton] at hc
      subst c
      apply Fintype.mem_piFinset.mpr
      intro i
      have hp : |b i| ≤ B i := le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ => abs_nonneg (A i j))
      exact Finset.mem_Icc.mpr (abs_le.mp hp)
    | succ n ih =>
      intro c hc
      rw [layers, mem_grow] at hc
      rcases hc with hc | ⟨a,ha,z,hz,rfl⟩
      · exact ih hc
      apply Fintype.mem_piFinset.mpr
      intro i
      have hab := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (ih ha) i)
      have hs : |∑ j, A i j * z j| ≤ B i := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          (le_trans ?_ (le_add_of_nonneg_left (abs_nonneg (b i))))
        apply Finset.sum_le_sum
        intro j _
        have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz j)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr h)
      have := abs_le.mp hs
      rw [Finset.mem_Icc, step]
      omega
  by_contra! h
  have hn : ∀ n, n ≤ (layers A b n).card := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have sub : layers A b n ⊂ layers A b (n+1) := by
        apply Finset.ssubset_iff_of_subset (show layers A b n ⊆ layers A b (n+1) from
          fun _ hq => (mem_grow A _ _).mpr (Or.inl hq)) |>.mpr
        by_contra! no
        exact h n (Finset.Subset.antisymm (fun _ hc => no _ hc)
          (fun _ hq => (mem_grow A _ _).mpr (Or.inl hq)))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Finset.card_lt_card sub))
  have := (hn (box.card+1)).trans (Finset.card_le_card (hb _))
  omega

def closure (b : ι → ℤ) := layers A b (Nat.find (stable A b))

theorem closed (b : ι → ℤ) : grow A (closure A b) = closure A b :=
  Nat.find_spec (stable A b)

theorem start (b : ι → ℤ) : b ∈ closure A b := by
  suffices h : ∀ n, b ∈ layers A b n from h _
  intro n
  induction n with
  | zero => simp [layers]
  | succ _ ih => exact (mem_grow A _ _).mpr (Or.inl ih)

omit [DecidableEq ι] in
theorem realizable (b : ι → ℤ) (n : ℕ) (c : ι → ℤ) (hc : c ∈ layers A b n) (x : α → ℤ) :
    ∃ y, marks A c x = marks A b y := by
  induction n generalizing c x with
  | zero =>
    simp only [layers, Finset.mem_singleton] at hc
    exact ⟨x, by rw [hc]⟩
  | succ n ih =>
    rw [layers, mem_grow] at hc
    rcases hc with h | ⟨a,ha,z,_,rfl⟩
    · exact ih _ h x
    rw [shift]
    exact ih _ ha _

def test (b : ι → ℤ) (f : (ι → Bool) → Bool) : Bool :=
  decide (∀ c ∈ closure A b, f (marks A c 0) = true)

theorem test_iff (b : ι → ℤ) (f : (ι → Bool) → Bool) :
    test A b f = true ↔ ∀ x, f (marks A b x) = true := by
  rw [test, decide_eq_true_eq]
  constructor
  · intro ok
    have base : ∀ (n : ℕ) c, c ∈ closure A b → ∀ x : α → ℤ,
        (∀ j, -(n : ℤ) ≤ x j ∧ x j ≤ n) → f (marks A c x) = true := by
      intro n
      induction n with
      | zero =>
        intro c hc x hx
        have he : x = 0 := funext fun j => by
          have := hx j
          change x j = 0
          omega
        rw [he]
        exact ok c hc
      | succ n ih =>
        intro c hc x hx
        let y : α → ℤ := fun j => if x j < 0 then -((-x j) / 2) else x j / 2
        let z := fun j => x j - 2 * y j
        have hz : z ∈ digits α := by
          apply Fintype.mem_piFinset.mpr
          intro j
          rw [Finset.mem_Icc]
          dsimp [z,y]
          split <;> omega
        have hc' : step A c z ∈ closure A b := by
          rw [← closed A b]
          exact (mem_grow A _ _).mpr (.inr ⟨c,hc,z,hz,rfl⟩)
        have hy : ∀ j, -(n : ℤ) ≤ y j ∧ y j ≤ n := by
          intro j
          have := hx j
          dsimp [y]
          split <;> omega
        have hh := ih _ hc' y hy
        rw [shift, show (fun j => z j + 2 * y j) = x by funext j; dsimp [z]; ring] at hh
        exact hh
    intro x
    apply base (∑ j, (x j).natAbs) _ (start A b)
    intro j
    have := Finset.single_le_sum (f := fun i => (x i).natAbs)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · intro h c hc
    obtain ⟨y, he⟩ := realizable A b _ c hc 0
    rw [he]
    exact h y

end Digits
end AHSQ22.Effective

/-! ## 2. Real elimination with strict and weak inequalities -/

/-!
Integral Fourier-Motzkin projection, including strict inequalities. All
computations are over integers. The witness variables range over the reals.
-/
namespace AHSQ22.Effective
open Finset
abbrev Form (α : Type) := (α → ℤ) × ℤ
abbrev Row (α β : Type) := Bool × (β → ℤ) × Form α

def sign (strict : Bool) (x : ℝ) : Prop := 0 ≤ x ∧ (strict = true → 0 < x)

lemma sign_pos {x : ℝ} (s : Bool) (h : 0 < x) : sign s x := ⟨h.le, fun _ => h⟩

lemma sign_scale {x a : ℝ} {s : Bool} (ha : 0 < a) :
    sign s (a * x) ↔ sign s x := by
  unfold sign
  rw [mul_nonneg_iff_of_pos_left ha, mul_pos_iff_of_pos_left ha]

lemma sign_mono {x y : ℝ} {s : Bool} (h : sign s x) (e : x ≤ y) : sign s y :=
  ⟨h.1.trans e, fun hs => (h.2 hs).trans_le e⟩

lemma sign_add {s t : Bool} {x y : ℝ} (h : sign s x) (g : sign t y) :
    sign (s || t) (x+y) := by
  refine ⟨add_nonneg h.1 g.1, fun q => ?_⟩
  rcases Bool.or_eq_true_iff.mp q with a|a
  · exact add_pos_of_pos_of_nonneg (h.2 a) g.1
  · exact add_pos_of_nonneg_of_pos h.1 (g.2 a)

lemma between {γ : Type} (L U : Finset γ) (f : γ → ℝ) (s : γ → Bool)
    (h : ∀ i ∈ L, ∀ j ∈ U, sign (s i || s j) (f j - f i)) :
    ∃ t : ℝ, (∀ i ∈ L, sign (s i) (t - f i)) ∧
      (∀ j ∈ U, sign (s j) (f j - t)) := by
  rcases L.eq_empty_or_nonempty with hL | hL
  · subst L
    rcases U.eq_empty_or_nonempty with hU | hU
    · exact ⟨0, by simp, by simp [hU]⟩
    obtain ⟨j,_,hj⟩ := U.exists_min_image f hU
    exact ⟨f j - 1, by simp, fun k hk => sign_pos _ (by linarith [hj k hk])⟩
  obtain ⟨i,hi,him⟩ := L.exists_max_image f hL
  rcases U.eq_empty_or_nonempty with hU | hU
  · exact ⟨f i + 1, fun k hk => sign_pos _ (by linarith [him k hk]), by simp [hU]⟩
  obtain ⟨j,hj,hjm⟩ := U.exists_min_image f hU
  rcases (sub_nonneg.mp (h i hi j hj).1).lt_or_eq with lt | eq
  · exact ⟨(f i + f j) / 2, fun k hk => sign_pos _ (by linarith [him k hk]),
      fun k hk => sign_pos _ (by linarith [hjm k hk])⟩
  refine ⟨f i, fun k hk => ?_, fun k hk => ?_⟩
  · rw [eq]
    exact ⟨(h k hk j hj).1, fun g => (h k hk j hj).2 (by simp [g])⟩
  · exact ⟨(h i hi k hk).1, fun g => (h i hi k hk).2 (by simp [g])⟩

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

def valZ (r : Form α) (y : α → ℤ) : ℤ := r.2 + ∑ j, r.1 j * y j

def val (r : Row α β) (y : α → ℤ) (w : β → ℝ) : ℝ :=
  (valZ r.2.2 y : ℝ) + ∑ j, (r.2.1 j : ℝ) * w j

def sat (S : Finset (Row α β)) (y : α → ℤ) (w : β → ℝ) : Prop :=
  ∀ r ∈ S, sign r.1 (val r y w)

def mix (i : β) (l u : Row α β) : Row α β :=
  let a := l.2.1 i
  let b := -u.2.1 i
  (l.1 || u.1, fun j => a * u.2.1 j + b * l.2.1 j,
    fun j => a * u.2.2.1 j + b * l.2.2.1 j, a * u.2.2.2 + b * l.2.2.2)

def lower (S : Finset (Row α β)) (i : β) := S.filter (fun r => 0 < r.2.1 i)
def upper (S : Finset (Row α β)) (i : β) := S.filter (fun r => r.2.1 i < 0)

def cut (S : Finset (Row α β)) (i : β) : Finset (Row α β) :=
  S.filter (fun r => r.2.1 i = 0) ∪
    (lower S i).biUnion (fun l => (upper S i).image (mix i l))

omit [DecidableEq β] in
lemma val_mix (i : β) (l u : Row α β) (y : α → ℤ) (w : β → ℝ) :
    val (mix i l u) y w =
    (l.2.1 i : ℝ) * val u y w + (-(u.2.1 i : ℝ)) * val l y w := by
  simp only [val, valZ, mix, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_sum,
    add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

lemma val_update (i : β) (r : Row α β) (y : α → ℤ) (w : β → ℝ) (t : ℝ) :
    val r y (Function.update w i (w i + t)) =
    val r y w + (r.2.1 i : ℝ) * t := by
  unfold val
  have h : ∀ j, (r.2.1 j : ℝ) * Function.update w i (w i + t) j =
      (r.2.1 j : ℝ) * w j + if i = j then (r.2.1 i : ℝ) * t else 0 := by
    intro j
    by_cases e : i = j
    · subst j; simp [mul_add]
    · simp [e, Ne.symm e]
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, add_assoc]

lemma sat_cut (S : Finset (Row α β)) (i : β) (y : α → ℤ) (w : β → ℝ) :
    sat (cut S i) y w ↔ ∃ t : ℝ, sat S y (Function.update w i (w i + t)) := by
  constructor
  · intro hh
    let f : Row α β → ℝ := fun r => -val r y w / (r.2.1 i : ℝ)
    have hpair : ∀ l ∈ lower S i, ∀ u ∈ upper S i,
        sign (l.1 || u.1) (f u - f l) := by
      intro l hl u hu
      have hp : 0 < (l.2.1 i : ℝ) := by exact_mod_cast (mem_filter.mp hl).2
      have hn : (u.2.1 i : ℝ) < 0 := by exact_mod_cast (mem_filter.mp hu).2
      have h := hh (mix i l u)
        (mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_image_of_mem _ hu⟩))
      rw [val_mix] at h
      rw [← sign_scale (mul_pos hp (neg_pos.mpr hn))]
      have he : (l.2.1 i : ℝ) * -(u.2.1 i : ℝ) * (f u - f l) =
          (l.2.1 i : ℝ) * val u y w + (-(u.2.1 i : ℝ)) * val l y w := by
        dsimp [f]
        have hl0 := hp.ne'
        have hu0 := hn.ne
        field_simp
        ring
      rw [he]
      exact h
    obtain ⟨t, hL,hU⟩ := between _ _ f Prod.fst hpair
    refine ⟨t, fun r hr => ?_⟩
    rw [val_update]
    rcases lt_trichotomy (r.2.1 i) 0 with h|h|h
    · have hn : (r.2.1 i : ℝ) < 0 := by exact_mod_cast h
      have e := (sign_scale (s:=r.1) (neg_pos.mpr hn)).mpr (hU r (mem_filter.mpr ⟨hr,h⟩))
      convert e using 1
      dsimp [f]
      have := hn.ne
      field_simp
      ring
    · simp only [h, Int.cast_zero, zero_mul, add_zero]
      exact hh r (mem_union_left _ (mem_filter.mpr ⟨hr,h⟩))
    · have hp : 0 < (r.2.1 i : ℝ) := by exact_mod_cast h
      have e := (sign_scale (s:=r.1) hp).mpr (hL r (mem_filter.mpr ⟨hr,h⟩))
      convert e using 1
      dsimp [f]
      have := hp.ne'
      field_simp
      ring
  · rintro ⟨t,ht⟩ r hr
    have h : ∀ a ∈ S, sign a.1 (val a y w + (a.2.1 i : ℝ) * t) := by
      intro a ha
      rw [← val_update]
      exact ht a ha
    rcases mem_union.mp hr with hz|hp
    · obtain ⟨hr0,he⟩ := mem_filter.mp hz
      simpa only [he,Int.cast_zero,zero_mul,add_zero] using h r hr0
    obtain ⟨l,hl,hu'⟩ := mem_biUnion.mp hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hu'
    have hl' : 0 < (l.2.1 i : ℝ) := by exact_mod_cast (mem_filter.mp hl).2
    have hu' : (u.2.1 i : ℝ) < 0 := by exact_mod_cast (mem_filter.mp hu).2
    rw [val_mix]
    change sign (l.1 || u.1) _
    convert sign_add ((sign_scale (neg_pos.mpr hu')).mpr (h l (mem_filter.mp hl).1))
      ((sign_scale hl').mpr (h u (mem_filter.mp hu).1)) using 1
    ring

def proj (S : Finset (Row α β)) : List β → Finset (Row α β)
  | [] => S
  | i :: is => proj (cut S i) is

lemma sat_proj (S : Finset (Row α β)) (is : List β) (y : α → ℤ) :
    sat (proj S is) y 0 ↔ ∃ w, (∀ j ∉ is, w j = (0:ℝ)) ∧ sat S y w := by
  induction is generalizing S with
  | nil =>
    simp only [proj, List.not_mem_nil, not_false_eq_true, forall_const]
    exact ⟨fun h => ⟨0, fun _ => rfl,h⟩, by
      rintro ⟨w,hw,h⟩
      rwa [show w = 0 by exact funext hw] at h⟩
  | cons i is ih =>
    rw [proj, ih]
    constructor
    · rintro ⟨w, hw,h⟩
      obtain ⟨t,h'⟩ := (sat_cut S i y w).mp h
      refine ⟨_, ?_,h'⟩
      intro j hj
      simp only [List.mem_cons, not_or] at hj
      rw [Function.update_of_ne hj.1, hw j hj.2]
    · rintro ⟨w,hw,h⟩
      refine ⟨Function.update w i 0, fun j hj => ?_, (sat_cut S i y _).mpr ⟨w i, ?_⟩⟩
      · by_cases he : j = i
        · subst j; simp
        rw [Function.update_of_ne he]
        exact hw j (by simp [he,hj])
      · simpa only [Function.update_self, zero_add, Function.update_idem,
          Function.update_eq_self] using h

def finish (r : Row α β) : Form α :=
  (r.2.2.1, r.2.2.2 - if r.1 then 1 else 0)

def order (γ : Type) [Fintype γ] [Encodable γ] : List γ := by
  letI : LinearOrder γ := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (univ : Finset γ).sort (· ≤ ·)

lemma mem_order {γ : Type} [Fintype γ] [Encodable γ] (i : γ) : i ∈ order γ := by
  let _ : LinearOrder γ := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact Finset.mem_sort (· ≤ ·) |>.mpr (mem_univ i)

variable [Encodable β]

def eliminate (S : Finset (Row α β)) : Finset (Form α) :=
  (proj S (order β)).image finish

theorem eliminate_iff (S : Finset (Row α β)) (y : α → ℤ) :
    (∀ r ∈ eliminate S, 0 ≤ valZ r y) ↔ ∃ w, sat S y w := by
  have e (r : Row α β) : (0 ≤ valZ (finish r) y) ↔ sign r.1 (val r y 0) := by
    simp only [val, Pi.zero_apply, mul_zero, sum_const_zero, add_zero, sign, finish]
    rw [show ((0 : ℝ) ≤ (valZ r.2.2 y : ℝ)) ↔ 0 ≤ valZ r.2.2 y by exact_mod_cast Iff.rfl,
      Int.cast_pos]
    unfold valZ
    cases h : r.1 <;> simp
    omega
  simp only [eliminate, forall_mem_image, e]
  rw [← show sat (proj S (order β)) y 0 ↔
      ∀ r ∈ proj S (order β), sign r.1 (val r y 0) from Iff.rfl, sat_proj]
  simp [mem_order]

end AHSQ22.Effective

/-! ## 3. Testing families of projected polyhedra -/

/-! Decide arbitrary Boolean combinations of projected systems, universally over ℤ. -/
namespace AHSQ22.Effective
open Finset
variable {α ι β : Type} [Fintype α] [Fintype ι] [DecidableEq α]

def support (S : ι → Finset (Form α)) : Finset (Form α) := univ.biUnion S

def read (S : ι → Finset (Form α)) (b : ↥(support S) → Bool) (i : ι) : Bool :=
  decide (∀ r ∈ S i, (if h : r ∈ support S then b ⟨r,h⟩ else false) = true)

def judge (S : ι → Finset (Form α)) (f : (ι → Bool) → Bool) : Bool :=
  Digits.test (ι:=↥(support S)) (fun r => r.1.1) (fun r => r.1.2) (fun b => f (read S b))

theorem judge_iff (S : ι → Finset (Form α)) (f : (ι → Bool) → Bool) :
    judge S f = true ↔ ∀ y : α → ℤ, f (fun i => decide (∀ r ∈ S i, 0 ≤ valZ r y)) = true := by
  unfold judge
  rw [Digits.test_iff]
  apply forall_congr'
  intro y
  have eq : read S (Digits.marks (fun r : ↥(support S) => r.1.1) (fun r => r.1.2) y) =
      fun i => decide (∀ r ∈ S i, 0 ≤ valZ r y) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [read, decide_eq_true_eq]
    apply forall_congr'
    intro r
    apply forall_congr'
    intro h
    have hr : r ∈ support S := mem_biUnion.mpr ⟨i,mem_univ _,h⟩
    simp only [hr,dite_eq_left,Digits.marks,valZ,decide_eq_true_eq]
  rw [eq]

variable [Fintype β] [DecidableEq β] [Encodable β]

def empty (S : Finset (Row α β)) : Bool :=
  judge (fun _ : Unit => eliminate S) (fun b => !b ())

theorem empty_iff (S : Finset (Row α β)) :
    empty S = true ↔ ∀ y, ¬ ∃ w, sat S y w := by
  simp only [empty, judge_iff, Bool.not_eq_true', decide_eq_false_iff_not, eliminate_iff]

end AHSQ22.Effective

/-! ## 4. Affine equations and inequalities -/

namespace AHSQ22.Effective

open Finset
variable {α β : Type} [Fintype α] [Fintype β]

def coord [DecidableEq α] (i : α) : α → ℤ := fun j => if i = j then 1 else 0

def eqn (a : β → ℤ) (b : α → ℤ) (c : ℤ) : Finset (Row α β) :=
  {(false, a, b, c), (false, -a, -b, -c)}

theorem eqn_iff (a : β → ℤ) (b : α → ℤ) (c : ℤ) (y : α → ℤ) (w : β → ℝ) :
    sat (eqn a b c) y w ↔ (c : ℝ) + (∑ j, (b j : ℝ) * (y j : ℝ)) +
      ∑ j, (a j : ℝ) * w j = 0 := by
  simp only [sat,eqn,forall_mem_insert,mem_singleton,forall_eq,sign,Bool.false_eq_true,
    IsEmpty.forall_iff, and_true, val, valZ, Pi.neg_apply, Int.cast_add, Int.cast_neg,
    Int.cast_sum, Int.cast_mul, neg_mul,sum_neg_distrib]
  constructor
  · rintro ⟨h,g⟩
    linarith
  · intro h
    constructor <;> linarith

lemma sat_union (S T : Finset (Row α β)) (y : α → ℤ) (w : β → ℝ) :
    sat (S ∪ T) y w ↔ sat S y w ∧ sat T y w := by
  simp only [sat,forall_mem_union]

lemma sat_many {γ : Type} [Fintype γ] (S : γ → Finset (Row α β))
    (y : α → ℤ) (w : β → ℝ) :
    sat (univ.biUnion S) y w ↔ ∀ i, sat (S i) y w := by
  constructor
  · exact fun h i r hr => h r (mem_biUnion.mpr ⟨i,mem_univ _,hr⟩)
  · intro h r hr
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    exact h i r hi

lemma sat_one (r : Row α β) (y : α → ℤ) (w : β → ℝ) :
    sat {r} y w ↔ sign r.1 (val r y w) := by simp [sat]

variable [DecidableEq α] [DecidableEq β]

def positive (α : Type) (j : β) : Finset (Row α β) := {(false,coord j,0,0)}

omit [DecidableEq α] in
lemma sat_positive (j : β) (y : α → ℤ) (w : β → ℝ) :
    sat (positive α j) y w ↔ 0 ≤ w j := by
  rw [positive,sat_one]
  simp [sign,val,valZ,coord,ite_mul]

def point (x : α → ℤ) : Finset (Form α) :=
  eliminate (univ.biUnion fun i => eqn (0 : Empty → ℤ) (coord i) (-x i))

lemma point_iff (x y : α → ℤ) : (∀ r ∈ point x, 0 ≤ valZ r y) ↔ y = x := by
  rw [point, eliminate_iff]
  simp only [sat_many,eqn_iff,coord,Int.cast_neg,Int.cast_ite,Int.cast_one,
    Int.cast_zero,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,
    Finset.univ_eq_empty,sum_empty,add_zero,neg_add_eq_zero,Int.cast_inj]
  constructor
  · rintro ⟨_,h⟩
    exact funext fun j => (h j).symm
  · rintro rfl
    exact ⟨0,fun _ => rfl⟩

variable {d : ℕ}

/-- A single common affine system for convex hulls and observer cones. -/
def combo {γ : Type} [Fintype γ] [DecidableEq γ]
    (G : γ → IntPt d) (p : IntPt d) (unitMass : Bool) : Finset (Row (Fin d) γ) :=
  (univ.biUnion (positive (Fin d))) ∪
  (univ.biUnion fun i => eqn (fun x => -G x i) (coord i) (-p i)) ∪
  (if unitMass then eqn 1 0 (-1) else ∅)

theorem combo_iff {γ : Type} [Fintype γ] [DecidableEq γ] (G : γ → IntPt d) (p : IntPt d)
    (u : Bool) (y : IntPt d) (w : γ → ℝ) :
    sat (combo G p u) y w ↔ (∀ j, 0 ≤ w j) ∧
      (∀ i, (y i : ℝ) - p i = ∑ j, w j * (G j i : ℝ)) ∧
      (u = true → ∑ j, w j = 1) := by
  simp only [combo, sat_union, sat_many, sat_positive, eqn_iff]
  rw [and_assoc]
  apply and_congr_right
  intro _
  apply and_congr
  · apply forall_congr'
    intro i
    simp [coord,ite_mul,neg_mul,sum_neg_distrib, mul_comm (w _)]
    constructor <;> intro h <;> linarith
  · cases u
    · simp [sat]
    · simp [eqn_iff]
      constructor <;> intro h <;> linarith

end AHSQ22.Effective

/-! ## 5. Lattice convexity, observer membership and finite coverage -/

namespace AHSQ22.Effective
open Finset
variable {d : ℕ}

lemma weight_ext (X : Finset (IntPt d)) (w : ↥X → ℝ) :
    ∃ u : IntPt d → ℝ, ∀ j : ↥X, u j = w j := by
  exact ⟨fun x => if h : x ∈ X then w ⟨x,h⟩ else 0, fun j => by simp [j.property]⟩

def cone (X : Finset (IntPt d)) (q : IntPt d) :=
  eliminate (combo (fun x : ↥X => q - x.val) q false)

theorem cone_iff (X : Finset (IntPt d)) (q y : IntPt d) :
    (∀ r ∈ cone X q, 0 ≤ valZ r y) ↔ InObsCone X q y := by
  rw [cone, eliminate_iff]
  simp only [combo_iff, Bool.false_eq_true, IsEmpty.forall_iff, and_true,Pi.sub_apply,Int.cast_sub]
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨u,hu⟩ := weight_ext X w
    refine ⟨u, fun x hx => ?_, fun i => ?_⟩
    · exact (hu ⟨x,hx⟩).symm ▸ hw ⟨x,hx⟩
    · rw [← sum_coe_sort X, h]
      exact sum_congr rfl fun x _ => by rw [hu]
  · rintro ⟨u,hu,h⟩
    refine ⟨fun x => u x, fun x => hu x x.property, fun i => ?_⟩
    rw [h, ← sum_coe_sort X]

def hull (X : Finset (IntPt d)) :=
  eliminate (combo (fun x : ↥X => x.val) 0 true)

theorem hull_iff (X : Finset (IntPt d)) (y : IntPt d) :
    (∀ r ∈ hull X, 0 ≤ valZ r y) ↔ InConvHull (X.image coePt) (coePt y) := by
  rw [hull,eliminate_iff]
  simp only [combo_iff,Pi.zero_apply, Int.cast_zero, sub_zero, forall_const]
  constructor
  · rintro ⟨w,hw,h,hs⟩
    obtain ⟨u,hu⟩ := weight_ext X w
    rw [inConvHull_iff_mem_convexHull]
    apply mem_hull_of_weights X u
    · intro x hx
      rw [show u x = w ⟨x,hx⟩ from hu ⟨x,hx⟩]
      exact hw _
    · rw [← sum_coe_sort X]
      exact (sum_congr rfl (fun x _ => hu x)).trans hs
    · intro i
      rw [← sum_coe_sort X]
      change _ = (y i : ℝ)
      rw [h i]
      exact sum_congr rfl fun x _ => by rw [hu]
  · rintro ⟨w,hw,hs,h⟩
    refine ⟨fun x => w (coePt x), fun x => hw _ (mem_image_of_mem _ x.property), ?_, ?_⟩
    · intro i
      have e := h i
      rw [sum_image (fun a _ b _ eq => coePt_injective eq), ← sum_coe_sort X] at e
      exact e.symm
    · rw [sum_image (fun a _ b _ eq => coePt_injective eq), ← sum_coe_sort X] at hs
      exact hs

def convexCheck (X : Finset (IntPt d)) : Bool :=
  judge (fun i : Option ↥X => i.elim (hull X) (fun x => point x.val))
    (fun b => !b none || decide (∃ x : ↥X, b (some x) = true))

theorem convexCheck_iff (X : Finset (IntPt d)) :
    convexCheck X = true ↔ IsLatticeConvex X := by
  rw [convexCheck,judge_iff]
  apply forall_congr'
  intro y
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  simp only [decide_eq_true_eq]
  simp only [Option.elim, hull_iff, point_iff, Subtype.exists]
  simp [imp_iff_not_or]

def obsCheck (X : Finset (IntPt d)) (p : IntPt d) : Bool :=
  decide (p ∉ X) && convexCheck (insert p X)

theorem obsCheck_iff (X : Finset (IntPt d)) (p : IntPt d) :
    obsCheck X p = true ↔ IsObserver X p := by
  rw [obsCheck,Bool.and_eq_true,decide_eq_true_eq,convexCheck_iff]
  rfl

def covers (X O : Finset (IntPt d)) : Bool :=
  judge (Sum.elim (fun x : ↥X => point x.val) (fun q : ↥O => cone X q.val))
    (fun b => decide (∃ i, b i = true))

theorem covers_iff (X O : Finset (IntPt d)) :
    covers X O = true ↔ ∀ y, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y := by
  rw [covers,judge_iff]
  apply forall_congr'
  intro y
  simp only [decide_eq_true_eq,Sum.exists,Sum.elim_inl,Sum.elim_inr,point_iff,cone_iff,
    Subtype.exists]
  simp

def listCheck (X O : Finset (IntPt d)) : Bool :=
  decide (∀ q ∈ O, obsCheck X q = true) && covers X O

theorem listCheck_iff (X O : Finset (IntPt d)) :
    listCheck X O = true ↔ (∀ q ∈ O, IsObserver X q) ∧
      ∀ y, y ∈ X ∨ ∃ q ∈ O, InObsCone X q y := by
  simp only [listCheck,Bool.and_eq_true,decide_eq_true_eq,obsCheck_iff,covers_iff]

end AHSQ22.Effective

/-! ## 6. A common denominator on projected integral points -/

namespace AHSQ22.Effective
open Finset
variable {d : ℕ}

/-- Mixed weights representing a lattice point modulo the line in direction v.
The line displacement t is arbitrary, and may be negative. -/
def Feas (X : Finset (IntPt d)) (p v z : IntPt d) (a t : ℝ) (w : IntPt d → ℝ) : Prop :=
  0 ≤ a ∧ (∀ x ∈ X, 0 ≤ w x) ∧ a + ∑ x ∈ X, w x = 1 ∧
    ∀ i, a * p i + ∑ x ∈ X, w x * x i + t * v i = (z i : ℝ)

def Grid (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) : Prop :=
  ∀ z a t w, Feas X p v z a t w → ∃ j : ℤ, (D : ℝ) * a = j

abbrev Vars (X : Finset (IntPt d)) := Option (Option ↥X)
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

def packZ (z : IntPt d) (j : ℤ) : Ix d → ℤ := fun k => k.elim j z
def packW (X : Finset (IntPt d)) (a t : ℝ) (w : IntPt d → ℝ) : Vars X → ℝ :=
  fun b => b.elim t (fun j => j.elim a (fun x => w x.val))

set_option maxHeartbeats 1200000 in
theorem violations_iff (X : Finset (IntPt d)) (p v z : IntPt d) (D : ℕ) (j : ℤ)
    (a t : ℝ) (w : IntPt d → ℝ) :
    sat (violations X p v D) (packZ z j) (packW X a t w) ↔
      Feas X p v z a t w ∧ ((j:ℝ) < D * a ∧ (D:ℝ) * a < j + 1) := by
  simp only [violations,sat_union,sat_many,sat_positive,eqn_iff,sat_one]
  simp [sign,
    val,valZ,packZ,packW,Option.forall,Option.elim, Fintype.sum_option,coord,
    ite_mul,neg_mul,sum_neg_distrib,Subtype.forall]
  have es : (∑ x : ↥X, w x.val) = ∑ x ∈ X, w x := sum_coe_sort X w
  have ec (i : Fin d) : (∑ x : ↥X, (x.val i : ℝ) * w x.val) = ∑ x ∈ X, w x * (x i : ℝ) := by
    rw [← sum_coe_sort X]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have eu : X.attach = (univ : Finset ↥X) := rfl
  simp only [eu,es,ec,Feas]
  constructor
  · rintro ⟨⟨⟨⟨⟨ha,hw⟩,hs⟩,he⟩,hl⟩,hu⟩
    exact ⟨⟨ha,hw,by linarith,fun i => by linarith [he i]⟩,by linarith,by linarith⟩
  · rintro ⟨⟨ha,hw,hs,he⟩,hl,hu⟩
    exact ⟨⟨⟨⟨⟨ha,hw⟩,by linarith⟩,fun i => by linarith [he i]⟩,by constructor <;> linarith⟩,
      by constructor <;> linarith⟩

def gridCheck (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) : Bool :=
  empty (violations X p v D)

lemma gap_iff (x : ℝ) : (∀ j : ℤ, ¬ ((j : ℝ) < x ∧ x < j + 1)) ↔ ∃ j : ℤ, x = j := by
  constructor
  · intro h
    exact ⟨⌊x⌋,le_antisymm (le_of_not_gt fun g => h _ ⟨g, Int.lt_floor_add_one _⟩) (Int.floor_le x)⟩
  · rintro ⟨i,rfl⟩ j ⟨hl,hu⟩
    have h : j < i := by exact_mod_cast hl
    have : i < j + 1 := by exact_mod_cast hu
    omega

theorem gridCheck_iff (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) :
    gridCheck X p v D = true ↔ Grid X p v D := by
  rw [gridCheck,empty_iff]
  constructor
  · intro h z a t w hw
    apply (gap_iff _).mp
    intro j hj
    exact h (packZ z j) ⟨_, (violations_iff _ _ _ _ _ _ _ _ _).mpr ⟨hw,hj⟩⟩
  · rintro hg y ⟨r,hr⟩
    obtain ⟨w,hw⟩ := weight_ext X (fun x => r (some (some x)))
    let z : IntPt d := fun i => y (some i)
    have ey : y = packZ z (y none) := by funext i; cases i <;> rfl
    have er : r = packW X (r (some none)) (r none) w := by
      funext i
      rcases i with _|(_|j)
      · rfl
      · rfl
      · exact (hw j).symm
    rw [ey,er,violations_iff] at hr
    exact (gap_iff _).mpr (hg _ _ _ _ hr.1) _ hr.2

end AHSQ22.Effective

/-! ## 7. Existence of a common denominator for every valid ray -/

namespace AHSQ22.Effective
open Finset

/- The geometric normalization is needed in the completeness proof only.
No unimodular matrix has to be guessed by the executable checker. -/
set_option maxHeartbeats 1400000 in
theorem transfer {m : ℕ} (X : Finset (IntPt (1+m))) (p v : IntPt (1+m))
    (T : UnimodularAffine (1+m)) (M : ℕ)
    (hT : ∀ k : ℕ, T.applyI (linePt p v k) =
      rayPt (headI (T.applyI p)) M (tailI (T.applyI p)) k)
    {z : IntPt (1+m)} {a t : ℝ} {w : IntPt (1+m) → ℝ}
    (hw : Feas X p v z a t w) :
    ∃ w', InWeightPoly (X.image T.applyI) (tailI (T.applyI p))
      (tailI (T.applyI z)) a w' := by
  obtain ⟨ha,hw,hs,he⟩ := hw
  let u := fun y => w (T.symmI y)
  have hu (x : IntPt (1+m)) : u (T.applyI x) = w x := by simp [u, T.symmI_applyI]
  have hinj : Set.InjOn T.applyI ↑X := T.applyI_injective.injOn
  refine ⟨u,ha,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (hu y).symm ▸ hw _ hy
  · rw [sum_image hinj]
    simp only [hu]
    exact hs
  · intro j
    let i := Fin.natAdd 1 j
    have ev : ∑ l, (T.mat i l : ℝ) * (v l : ℝ) = 0 := by
      have h1 := congrFun (congrArg tailI (hT 1)) j
      rw [rayPt,tailI_consI] at h1
      change (∑ l, T.mat i l * (p l + (↑(1:ℕ) : ℤ) * v l)) + T.shift i =
        (∑ l, T.mat i l * p l) + T.shift i at h1
      simp only [Nat.cast_one,one_mul,mul_add,sum_add_distrib] at h1
      have h2 : ∑ l, T.mat i l * v l = 0 := by linear_combination h1
      exact_mod_cast h2
    rw [sum_image hinj]
    simp only [hu]
    let r := fun l => (T.mat i l : ℝ)
    let F := fun x : IntPt (1+m) => ∑ l, r l * (x l : ℝ)
    have hm (x : IntPt (1+m)) : (tailI (T.applyI x) j : ℝ) = F x + T.shift i := by
      simp [tailI, UnimodularAffine.applyI, i, F, r]
    simp only [hm, mul_add, sum_add_distrib, ← sum_mul]
    have em : a * F p + ∑ x ∈ X, w x * F x + t * ∑ l, r l * (v l : ℝ) = F z := by
      unfold F
      simp only [mul_sum]
      rw [show (∑ x ∈ X, ∑ l, w x * (r l * (x l : ℝ))) =
           ∑ l, ∑ x ∈ X, w x * (r l * (x l : ℝ)) from sum_comm]
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro l _
      have es : ∑ x ∈ X, w x * (r l * (x l : ℝ)) = r l * ∑ x ∈ X, w x * (x l : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
      rw [es]
      linear_combination r l * he l
    change ∑ l, r l * (v l : ℝ) = 0 at ev
    rw [ev, mul_zero, add_zero] at em
    linear_combination em + (T.shift i : ℝ) * hs

variable {d : ℕ}

def Rigid (X : Finset (IntPt d)) (p v : IntPt d) : Prop :=
  ∀ z a t w b s u, Feas X p v z a t w → Feas X p v z b s u → a = b

lemma clear_den {D : ℕ} {x : ℚ} (h : x.den ∣ D) :
    ∃ j : ℤ, (D : ℝ) * (x : ℝ) = j := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨x.num * k, ?_⟩
  have he : (x : ℝ) * (x.den : ℝ) = x.num := by exact_mod_cast x.mul_den_eq_num
  push_cast
  linear_combination (k : ℝ) * he

theorem ray_grid (X : Finset (IntPt d)) (p v : IntPt d) (hv : v ≠ 0)
    (hr : ∀ k : ℕ, IsObserver X (linePt p v k)) :
    Rigid X p v ∧ ∃ D : ℕ, 0 < D ∧ Grid X p v D := by
  have hd : 0 < d := by
    by_contra! h
    exact hv (funext fun i => False.elim (by have := i.isLt; omega))
  obtain ⟨m, rfl⟩ : ∃ m, d = 1 + m := ⟨d-1, by omega⟩
  obtain ⟨T,M,hM,hT⟩ := ray_normalize p v hv
  let Y := X.image T.applyI
  let c := tailI (T.applyI p)
  let b := headI (T.applyI p)
  have hy : ∀ k : ℕ, IsObserver Y (rayPt b M c k) := by
    intro k
    rw [show rayPt b M c k = _ from (hT k).symm]
    exact (T.isObserver_iff_map X _).mp (hr k)
  obtain ⟨hc,Z,hZ,specs,_⟩ := (ray_test_iff Y c b M hM (fun k => (hy k).1)).mp hy
  constructor
  · intro z a t w a' t' w' h h'
    obtain ⟨u,hu⟩ := transfer X p v T M hT h
    obtain ⟨u',hu'⟩ := transfer X p v T M hT h'
    exact hc _ _ _ _ _ hu hu'
  let den := fun j : ↥Z => (specs j j.property).lam0.den
  refine ⟨∏ j, den j, prod_pos fun j _ => Rat.den_pos _, ?_⟩
  intro z a t w h
  obtain ⟨u,hu⟩ := transfer X p v T M hT h
  let i : ↥Z := ⟨tailI (T.applyI z), hZ _ _ _ hu⟩
  rw [(specs i i.property).hlam_const _ _ hu]
  exact clear_den (dvd_prod_of_mem den (mem_univ i))
end AHSQ22.Effective

/-! ## 8. Testing an entire arithmetic ray -/

namespace AHSQ22.Effective
open Finset
variable {d : ℕ} {X : Finset (IntPt d)} {p v z : IntPt d}

lemma point_weight {x : IntPt d} (hx : x ∈ X) (r : ℝ) (g : IntPt d → ℝ) :
    (∑ y ∈ X, (if x = y then r else (0:ℝ)) * g y) = r * g x := by
  simp [ite_mul,hx]

lemma clean_obs (hX : IsLatticeConvex X) (h : Grid X p 0 1) : IsObserver X p := by
  have hp : p ∉ X := by
    intro hx
    have hf : Feas X p 0 p (1/2) 0 (fun x => if p = x then 1/2 else 0) := by
      refine ⟨by norm_num, fun x _ => ?_, ?_, fun i => ?_⟩
      · dsimp only; split <;> norm_num
      · simp [hx]; norm_num
      · rw [point_weight hx (1/2) (fun x => (x i : ℝ))]
        ring
    obtain ⟨j,hj⟩ := h _ _ _ _ hf
    have := (gap_iff _).mpr (show ∃ n : ℤ, ((1:ℕ):ℝ) * (1/2) = n from ⟨j,hj⟩) 0
    norm_num at this
  refine ⟨hp, fun y hy => ?_⟩
  obtain ⟨a,w,ha,hw,hs,he⟩ := (inConvHull_insert_iff X p hp _).mp hy
  have hf : Feas X p 0 y a 0 w :=
    ⟨ha,hw,hs,fun i => by simpa only [zero_mul,add_zero,coePt] using he i⟩
  obtain ⟨j,hj⟩ := h _ _ _ _ hf
  simp only [Nat.cast_one,one_mul] at hj
  have hj0 : (0:ℝ) ≤ j := hj ▸ ha
  have hj1 : (j:ℝ) ≤ 1 := by linarith [sum_nonneg hw]
  have h0 : 0 ≤ j := by exact_mod_cast hj0
  have h1 : j ≤ 1 := by exact_mod_cast hj1
  rcases (show j = 0 ∨ j = 1 by omega) with e|e
  · have ha0 : a = 0 := by simp [hj,e]
    apply mem_insert_of_mem
    apply hX y
    rw [inConvHull_iff_mem_convexHull]
    apply mem_hull_of_weights X w hw (by linarith)
    intro i
    simpa only [ha0, zero_mul,zero_add] using he i
  · have ha1 : a = 1 := by simp [hj,e]
    have hw0 := (sum_eq_zero_iff_of_nonneg hw).mp (show ∑ x ∈ X, w x = 0 by linarith)
    apply mem_insert.mpr
    left
    apply coePt_injective
    funext i
    have es : ∑ x ∈ X, w x * (x i : ℝ) = 0 :=
      sum_eq_zero fun x hx => by rw [hw0 x hx,zero_mul]
    have hi := he i
    rw [ha1,one_mul,es,add_zero] at hi
    exact hi.symm

lemma lift_feas {a t : ℝ} {w : IntPt d → ℝ} {k : ℕ}
    (h : Feas X (linePt p v k) 0 z a t w) :
    Feas X p v z a (a*k) w := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun i => ?_⟩
  have e := h.2.2.2 i
  simp only [linePt, Pi.zero_apply,Int.cast_zero,mul_zero,add_zero,Int.cast_add,
    Int.cast_mul, Int.cast_natCast] at e
  linear_combination e

lemma ray_clean (hr : ∀ k : ℕ, IsObserver X (linePt p v k)) (hg : Rigid X p v)
    (k : ℕ) : Grid X (linePt p v k) 0 1 := by
  intro z a t w h
  have hf := lift_feas h
  have hz := (hr k).2 z ((inConvHull_insert_iff X _ (hr k).1 _).mpr
    ⟨a,w,h.1,h.2.1,h.2.2.1,fun i => by simpa [coePt] using h.2.2.2 i⟩)
  rcases mem_insert.mp hz with rfl|hz
  · have f : Feas X p v (linePt p v k) 1 k 0 := by
      refine ⟨by norm_num,by simp,by simp,fun i => ?_⟩
      simp [linePt]
    exact ⟨1, by rw [hg _ _ _ _ _ _ _ hf f]; norm_num⟩
  · have f : Feas X p v z 0 0 (fun x => if z = x then 1 else 0) := by
      refine ⟨le_refl _, fun x _ => ?_, by simp [hz],fun i => ?_⟩
      · dsimp only; split <;> norm_num
      · rw [point_weight hz 1 (fun x => (x i : ℝ))]
        ring
    exact ⟨0, by rw [hg _ _ _ _ _ _ _ hf f]; norm_num⟩

/-- Subtract an integral multiple of the step and return to the tested
residue. This is valid even when p is not primitive or v is not primitive. -/
lemma period_clean {D : ℕ} (hg : Grid X p v D)
    (hc : ∀ k : ℕ, k < D → Grid X (linePt p v k) 0 1) (hD : 0 < D)
    (k : ℕ) : Grid X (linePt p v k) 0 1 := by
  intro z a t w h
  obtain ⟨j,hj⟩ := hg _ _ _ _ (lift_feas h)
  let z' : IntPt d := fun i => z i - j * (k / D : ℕ) * v i
  refine hc (k % D) (Nat.mod_lt _ hD) z' a 0 w
    ⟨h.1,h.2.1,h.2.2.1,fun i => ?_⟩
  have e := h.2.2.2 i
  have ek : ((k % D : ℕ) : ℝ) + D * ((k / D : ℕ) : ℝ) = k := by
    exact_mod_cast Nat.mod_add_div k D
  simp only [linePt, z', Pi.zero_apply,Int.cast_zero,mul_zero,add_zero,Int.cast_add,
    Int.cast_mul,Int.cast_natCast,Int.cast_sub] at e ⊢
  linear_combination e + a * (v i : ℝ) * ek - ((k / D : ℕ) : ℝ) * (v i : ℝ) * hj

def ticket (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) : Bool :=
  decide (0 < D) && gridCheck X p v D &&
    decide (∀ k ∈ range D, gridCheck X (linePt p v k) 0 1 = true)

theorem ticket_iff (X : Finset (IntPt d)) (p v : IntPt d) (D : ℕ) :
    ticket X p v D = true ↔ (0 < D ∧ Grid X p v D) ∧
      ∀ k : ℕ, k < D → Grid X (linePt p v k) 0 1 := by
  simp only [ticket,Bool.and_eq_true,decide_eq_true_eq,mem_range,gridCheck_iff]

theorem ticket_exact (hX : IsLatticeConvex X) (hv : v ≠ 0) :
    (∃ D, ticket X p v D = true) ↔ ∀ k : ℕ, IsObserver X (linePt p v k) := by
  constructor
  · rintro ⟨D,h⟩ k
    obtain ⟨⟨hD,hg⟩,hc⟩ := (ticket_iff X p v D).mp h
    exact clean_obs hX (period_clean hg hc hD k)
  · intro h
    obtain ⟨hg,D,hD,hd⟩ := ray_grid X p v hv h
    exact ⟨D,(ticket_iff _ _ _ _).mpr ⟨⟨hD,hd⟩,fun k _ => ray_clean h hg k⟩⟩

/-- Test whether k gives a counterexample or certifies a valid denominator. Both tests can fail at k. -/
def rayStop (X : Finset (IntPt d)) (p v : IntPt d) (k : ℕ) : Bool :=
  !obsCheck X (linePt p v k) || ticket X p v k

theorem rayStops (hX : IsLatticeConvex X) (p : IntPt d) (hv : v ≠ 0) :
    ∃ k, rayStop X p v k = true := by
  by_cases h : ∀ k : ℕ, IsObserver X (linePt p v k)
  · obtain ⟨D,hD⟩ := (ticket_exact hX hv).mpr h
    exact ⟨D,by simp [rayStop,hD]⟩
  · push Not at h
    obtain ⟨k,hk⟩ := h
    have he : obsCheck X (linePt p v k) ≠ true := mt (obsCheck_iff _ _).mp hk
    exact ⟨k,by simp [rayStop,Bool.eq_false_iff.mpr he]⟩

def rayDecision (X : Finset (IntPt d)) (hX : IsLatticeConvex X)
    (p v : IntPt d) (hv : v ≠ 0) : Bool :=
  ticket X p v (Nat.find (rayStops hX p hv))

theorem rayDecision_iff (hX : IsLatticeConvex X) (hv : v ≠ 0) :
    rayDecision X hX p v hv = true ↔ ∀ k : ℕ, IsObserver X (linePt p v k) := by
  constructor
  · exact fun h => (ticket_exact hX hv).mp ⟨_,h⟩
  · intro h
    have g := Nat.find_spec (rayStops hX p hv)
    rw [rayStop, (obsCheck_iff _ _).mpr (h _)] at g
    exact g

end AHSQ22.Effective

/-! ## 9. Computing and verifying the two possible outputs -/

namespace AHSQ22.Effective
open Finset
variable {d : ℕ}

abbrev Answer (d : ℕ) := Finset (IntPt d) ⊕ (IntPt d × IntPt d)

/-- A finite answer specifies the set exactly. An infinite answer gives
a starting point and a nonzero direction valid at every natural index. -/
def Valid (X : Finset (IntPt d)) : Answer d → Prop
  | .inl O => ObsSet X = ↑O
  | .inr (p,v) => v ≠ 0 ∧ ∀ k : ℕ, IsObserver X (linePt p v k)

def radius (p : IntPt d) : ℕ := univ.sup fun i => (p i).natAbs

def box (d n : ℕ) : Finset (IntPt d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n:ℤ)) (n:ℤ)

lemma in_box {p : IntPt d} {n : ℕ} (h : radius p ≤ n) : p ∈ box d n := by
  apply Fintype.mem_piFinset.mpr
  intro j
  rw [mem_Icc]
  have he := (le_sup (f := fun i => (p i).natAbs) (mem_univ j)).trans h
  omega

def inside (X : Finset (IntPt d)) (n : ℕ) : Finset (IntPt d) :=
  (box d n).filter (fun p => obsCheck X p = true)

def pairs (d n : ℕ) : List (IntPt d × IntPt d) :=
  (order ↥(box d n ×ˢ box d n)).map Subtype.val

def goodDir (X : Finset (IntPt d)) (hX : IsLatticeConvex X) (r : IntPt d × IntPt d) : Bool :=
  if hv : r.2 ≠ 0 then rayDecision X hX r.1 r.2 hv else false

lemma goodDir_iff (X : Finset (IntPt d)) (hX : IsLatticeConvex X) (r : IntPt d × IntPt d) :
    goodDir X hX r = true ↔ Valid X (.inr r) := by
  unfold goodDir
  split
  · rename_i hv
    rw [rayDecision_iff]
    exact ⟨fun h => ⟨hv,h⟩, fun h => h.2⟩
  · rename_i hv
    exact ⟨by simp, fun h => (hv h.1).elim⟩

def stage (X : Finset (IntPt d)) (hX : IsLatticeConvex X) (n : ℕ) : Option (Answer d) :=
  if covers X (inside X n) then some (.inl (inside X n))
  else ((pairs d n).find? (goodDir X hX)).map Sum.inr

lemma stage_sound (X : Finset (IntPt d)) (hX : IsLatticeConvex X)
    (n : ℕ) {a : Answer d} (e : stage X hX n = some a) : Valid X a := by
  unfold stage at e
  split at e
  · rename_i hc
    obtain rfl := Option.some.inj e
    exact obs_eq_of_cover X (inside X n)
      (fun q hq => (obsCheck_iff _ _).mp (mem_filter.mp hq).2) ((covers_iff _ _).mp hc)
  · obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp e
    exact (goodDir_iff X hX r).mp (List.find?_some hr)

theorem stage_stops (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    ∃ n, (stage X hX n).isSome = true := by
  obtain ⟨hf,hi⟩ := ahs_q22_certificates X hX
  rcases (ObsSet X).finite_or_infinite with h|h
  · obtain ⟨O,hO,hc⟩ := hf.mp h
    let n := O.sup radius
    have hs : O ⊆ inside X n := by
      intro q hq
      exact mem_filter.mpr ⟨in_box (le_sup hq),(obsCheck_iff _ _).mpr (hO q hq)⟩
    have hc' : covers X (inside X n) = true := by
      apply (covers_iff _ _).mpr
      intro y
      rcases hc y with hy|⟨q,hq,e⟩
      · exact Or.inl hy
      · exact Or.inr ⟨q,hs hq,e⟩
    exact ⟨n,by simp [stage,hc']⟩
  · obtain ⟨p,v,hv,hr⟩ := hi.mp h
    let n := radius p + radius v
    have hpv : (p,v) ∈ box d n ×ˢ box d n :=
      mem_product.mpr ⟨in_box (Nat.le_add_right _ _), in_box (Nat.le_add_left _ _)⟩
    have hm : (p,v) ∈ pairs d n :=
      List.mem_map.mpr ⟨⟨(p,v),hpv⟩,mem_order _,rfl⟩
    refine ⟨n,?_⟩
    unfold stage
    split
    · rfl
    · rw [Option.isSome_map,List.find?_isSome]
      exact ⟨(p,v),hm,(goodDir_iff _ _ _).mpr ⟨hv,hr⟩⟩

/-- Total witness-producing algorithm. The proofs used by Nat.find and
Option.get are erased. The search predicates are executable Booleans. -/
def solve (X : Finset (IntPt d)) (hX : IsLatticeConvex X) : Answer d :=
  (stage X hX (Nat.find (stage_stops X hX))).get (Nat.find_spec (stage_stops X hX))

theorem ahs_q22_decision (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    Valid X (solve X hX) :=
  stage_sound X hX _ (Option.some_get (Nat.find_spec (stage_stops X hX))).symm

def finiteDecision (X : Finset (IntPt d)) (hX : IsLatticeConvex X) : Bool :=
  (solve X hX).isLeft

theorem finiteDecision_iff (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    finiteDecision X hX = true ↔ (ObsSet X).Finite := by
  have hs := ahs_q22_decision X hX
  unfold finiteDecision
  cases he : solve X hX with
  | inl O =>
    rw [he] at hs
    change ObsSet X = ↑O at hs
    exact ⟨fun _ => hs.symm ▸ O.finite_toSet,fun _ => rfl⟩
  | inr r =>
    rw [he] at hs
    have hinf : (ObsSet X).Infinite := hasArithRay_imp_infinite ⟨r.1,r.2,hs.1,hs.2⟩
    exact ⟨by simp,fun h => (hinf.not_finite h).elim⟩

def decideObservers (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    Decidable (ObsSet X).Finite :=
  decidable_of_iff (finiteDecision X hX = true) (finiteDecision_iff X hX)

/-- No promise or proof argument at the public input boundary. -/
def run (X : Finset (IntPt d)) : Option (Answer d) :=
  if h : convexCheck X = true then some (solve X ((convexCheck_iff X).mp h)) else none

theorem run_spec (X : Finset (IntPt d)) :
    (run X = none ↔ ¬IsLatticeConvex X) ∧
    ∀ a, run X = some a → IsLatticeConvex X ∧ Valid X a := by
  unfold run
  split
  · rename_i h
    have hx := (convexCheck_iff X).mp h
    refine ⟨by simp [hx],?_⟩
    intro a ha
    obtain rfl := Option.some.inj ha
    exact ⟨hx,ahs_q22_decision X hx⟩
  · rename_i h
    have hx := mt (convexCheck_iff X).mpr h
    simp [hx]

end AHSQ22.Effective

/-! ## 10. The public decision theorem and the four-dimensional example -/

namespace AHSQ22.Effective
open Finset
variable {d : ℕ}

/-- The two outcomes at the public API, with the output witnesses retained. -/
theorem ahs_q22_all_dims (X : Finset (IntPt d)) (hX : IsLatticeConvex X) :
    ((ObsSet X).Finite ↔ ∃ O, run X = some (.inl O) ∧ ObsSet X = ↑O) ∧
    ((ObsSet X).Infinite ↔ ∃ p v, run X = some (.inr (p,v)) ∧ v ≠ 0 ∧
      ∀ k : ℕ, IsObserver X (linePt p v k)) := by
  have e : run X = some (solve X hX) := by
    simp [run, (convexCheck_iff X).mpr hX]
  have hs := ahs_q22_decision X hX
  constructor
  · constructor
    · intro hf
      cases he : solve X hX with
      | inl O => rw [he] at hs e; exact ⟨O,e,hs⟩
      | inr r =>
        rw [he] at hs
        exact (hasArithRay_imp_infinite (S := ObsSet X) ⟨r.1,r.2,hs.1,hs.2⟩ hf).elim
    · rintro ⟨O,_,ho⟩
      rw [ho]
      exact O.finite_toSet
  · constructor
    · intro hi
      cases he : solve X hX with
      | inl O =>
        rw [he] at hs
        change ObsSet X = ↑O at hs
        rw [hs] at hi
        exact (hi O.finite_toSet).elim
      | inr r => rw [he] at hs e; exact ⟨r.1,r.2,e,hs⟩
    · rintro ⟨p,v,_,hv,hr⟩
      exact hasArithRay_imp_infinite ⟨p,v,hv,hr⟩

def dotI (u x : IntPt d) : ℤ := ∑ i, u i * x i

/-- Width of the convex hull in the lattice. Linear extrema occur on X.
The first clause is the lower bound in every nonzero integral direction.
The second exhibits one direction attaining the upper bound. -/
def HasLatticeWidth (X : Finset (IntPt d)) (w : ℤ) : Prop :=
  (∀ u : IntPt d, u ≠ 0 → ∃ x ∈ X, ∃ y ∈ X, w ≤ dotI u x - dotI u y) ∧
    ∃ u : IntPt d, u ≠ 0 ∧ ∀ x ∈ X, ∀ y ∈ X, dotI u x - dotI u y ≤ w

def axis (i : Fin d) (z : ℤ) : IntPt d := fun j => if i = j then z else 0

lemma dot_axis (u : IntPt d) (i : Fin d) (z : ℤ) :
    dotI u (axis i z) = u i * z := by
  simp [dotI,axis,mul_ite]

theorem width_twoDelta4 : HasLatticeWidth twoDelta4 2 := by
  constructor
  · intro u hu
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h
      exact hu (funext h)
    have hx : axis i 2 ∈ twoDelta4 := by
      rw [mem_twoDelta4_iff]
      fin_cases i <;> norm_num [axis]
    have h0 : (0 : IntPt 4) ∈ twoDelta4 := by simp [mem_twoDelta4_iff]
    have he : dotI u 0 = 0 := by simp [dotI]
    rcases lt_or_gt_of_ne hi with h|h
    · exact ⟨0,h0,_,hx,by rw [he,dot_axis]; omega⟩
    · exact ⟨_,hx,0,h0,by rw [he,dot_axis]; omega⟩
  · refine ⟨axis 0 1,?_,?_⟩
    · intro h
      have := congrFun h 0
      simp [axis] at this
    · intro x hx y hy
      rw [mem_twoDelta4_iff] at hx hy
      simp [axis,dotI,ite_mul]
      omega

theorem example_4d :
    twoDelta4.card = 15 ∧ IsLatticeConvex twoDelta4 ∧ HasLatticeWidth twoDelta4 2 ∧
    HasArithLine (ObsSet twoDelta4) ∧ (ObsSet twoDelta4).Infinite ∧
    ∃ p v, run twoDelta4 = some (.inr (p,v)) ∧ v ≠ 0 ∧
      ∀ k : ℕ, IsObserver twoDelta4 (linePt p v k) :=
  ⟨by decide +kernel,twoDelta4_latticeConvex,width_twoDelta4,
    twoDelta4_arith_line,twoDelta4_infinite_obs,
    (ahs_q22_all_dims _ twoDelta4_latticeConvex).2.mp twoDelta4_infinite_obs⟩

end AHSQ22.Effective

#print axioms AHSQ22.multi_point_flatness
#print axioms AHSQ22.eta_inequality
#print axioms AHSQ22.discrete_coset_finiteness
#print axioms AHSQ22.exists_int_kernel_of_real_kernel
#print axioms AHSQ22.step5_common_kernel_exists
#print axioms AHSQ22.step7_arithmetic_line_closure
#print axioms AHSQ22.growing_fiber_breaks_ray
#print axioms AHSQ22.movingFiberClean_iff_forall_nat
#print axioms AHSQ22.constant_slope_ray_iff
#print axioms AHSQ22.twoDelta4_latticeConvex
#print axioms AHSQ22.twoDelta4_arith_line
#print axioms AHSQ22.twoDelta4_infinite_obs
#print axioms AHSQ22.ahs_q22_theorem_A
#print axioms AHSQ22.ahs_q22_ray_decidability_summary
#print axioms AHSQ22.ahs_q22_width2_4d_witness
#print axioms AHSQ22.khinchin_flatness
#print axioms AHSQ22.polyR_subset_convexHull_rat
#print axioms AHSQ22.core_arith
#print axioms AHSQ22.arith_line_of_infinite_obs
#print axioms AHSQ22.ahs_q22_theorem_1_1
#print axioms AHSQ22.exists_constantFiberSpec
#print axioms AHSQ22.ray_test_iff
#print axioms AHSQ22.ray_normalize
#print axioms AHSQ22.ahs_q22_ray_test
#print axioms AHSQ22.obs_finite_iff_cert
#print axioms AHSQ22.ahs_q22_certificates
#print axioms AHSQ22.ahs_q22_dovetail
#print axioms AHSQ22.Effective.Digits.test_iff
#print axioms AHSQ22.Effective.eliminate_iff
#print axioms AHSQ22.Effective.judge_iff
#print axioms AHSQ22.Effective.cone_iff
#print axioms AHSQ22.Effective.hull_iff
#print axioms AHSQ22.Effective.convexCheck_iff
#print axioms AHSQ22.Effective.obsCheck_iff
#print axioms AHSQ22.Effective.covers_iff
#print axioms AHSQ22.Effective.listCheck_iff
#print axioms AHSQ22.Effective.gridCheck_iff
#print axioms AHSQ22.Effective.ray_grid
#print axioms AHSQ22.Effective.ticket_exact
#print axioms AHSQ22.Effective.rayStops
#print axioms AHSQ22.Effective.rayDecision_iff
#print axioms AHSQ22.Effective.stage_sound
#print axioms AHSQ22.Effective.stage_stops
#print axioms AHSQ22.Effective.solve
#print axioms AHSQ22.Effective.ahs_q22_decision
#print axioms AHSQ22.Effective.finiteDecision_iff
#print axioms AHSQ22.Effective.decideObservers
#print axioms AHSQ22.Effective.run
#print axioms AHSQ22.Effective.run_spec
#print axioms AHSQ22.Effective.ahs_q22_all_dims
#print axioms AHSQ22.Effective.width_twoDelta4
#print axioms AHSQ22.Effective.example_4d
