import CannasHarness.Chapter14ActualComplexTensorConjugation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Actual determinant wedges of the true signed cotangent vectors

The word of p positive, then q negative, literal complexified covectors acts
on the same complexified tangent. Its ordered kernel restriction factors
as the product of two determinants. Other numbers of positive arguments
give zero, including all linear combinations of these wedge words.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000

noncomputable section
open scoped BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section Wedges
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cxCovectorMatrix (f : ι → W →ₗ[ℂ] ℂ) (x : ι → W) : Matrix ι ι ℂ :=
  fun i j => f j (x i)

def cxDetWedge (f : ι → W →ₗ[ℂ] ℂ) : W [⋀^ι]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi f)

theorem cx_det_wedge_apply (f : ι → W →ₗ[ℂ] ℂ) (x : ι → W) :
    cxDetWedge f x = (cxCovectorMatrix f x).det := rfl

def cxAltEvalLinear (x : ι → W) : (W [⋀^ι]→ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ where
  toFun a := a x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Wedges

section NativeWedges
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (J : V →L[ℝ] V)

abbrev PosTensorTan := cxType (cxExtend V J.toLinearMap) Complex.I
abbrev NegTensorTan := cxType (cxExtend V J.toLinearMap) (-Complex.I)
abbrev sumTypeSlots (p q : ℕ) := Sum (Fin p) (Fin q)

theorem cx_native_plus_vanishes_on_neg (f : PosTensorCot V J) (z : NegTensorTan V J) :
    cxNativeCotangentCompare V f.val z.val = 0 :=
  cx_eigencovector_annihilates_opposite (cxExtend V J.toLinearMap) Complex.I Complex.I_ne_zero
    (cxNativeCotangentTypeComparison V J Complex.I f).property z.property

theorem cx_native_neg_vanishes_on_plus (f : NegTensorCot V J) (z : PosTensorTan V J) :
    cxNativeCotangentCompare V f.val z.val = 0 := by
  have h : z.val ∈ cxType (cxExtend V J.toLinearMap) (-(-Complex.I)) := by
    simpa only [neg_neg] using z.property
  exact cx_eigencovector_annihilates_opposite (cxExtend V J.toLinearMap) (-Complex.I)
    (neg_ne_zero.mpr Complex.I_ne_zero) (cxNativeCotangentTypeComparison V J (-Complex.I) f).property h

def cxOrderedNativeCovectors {p q : ℕ} (f : Fin p → PosTensorCot V J)
    (g : Fin q → NegTensorCot V J) : sumTypeSlots p q → TensorDual V :=
  Sum.elim (fun i => cxNativeCotangentCompare V (f i).val)
    (fun j => cxNativeCotangentCompare V (g j).val)

def cxNativeMixedWedge {p q : ℕ} (f : Fin p → PosTensorCot V J) (g : Fin q → NegTensorCot V J) :
    (Cx V) [⋀^sumTypeSlots p q]→ₗ[ℂ] ℂ :=
  cxDetWedge (cxOrderedNativeCovectors V J f g)

theorem cx_native_mixed_wedge_det {p q : ℕ} (f : Fin p → PosTensorCot V J)
    (g : Fin q → NegTensorCot V J) (x : sumTypeSlots p q → Cx V) :
    cxNativeMixedWedge V J f g x = (cxCovectorMatrix (cxOrderedNativeCovectors V J f g) x).det :=
  cx_det_wedge_apply _ x

def cxNativeMixedWedgeOnFin {p q : ℕ} (f : Fin p → PosTensorCot V J)
    (g : Fin q → NegTensorCot V J) : (Cx V) [⋀^Fin (p+q)]→ₗ[ℂ] ℂ :=
  (cxNativeMixedWedge V J f g).domDomCongr finSumFinEquiv

theorem cx_native_mixed_wedge_pure_blocks {p q : ℕ}
    (f : Fin p → PosTensorCot V J) (g : Fin q → NegTensorCot V J)
    (x : Fin p → PosTensorTan V J) (y : Fin q → NegTensorTan V J) :
    cxNativeMixedWedge V J f g (Sum.elim (fun i => (x i).val) (fun j => (y j).val)) =
      Matrix.det (fun i j => cxNativeCotangentCompare V (f j).val (x i).val : Matrix (Fin p) (Fin p) ℂ) *
      Matrix.det (fun i j => cxNativeCotangentCompare V (g j).val (y i).val : Matrix (Fin q) (Fin q) ℂ) := by
  rw [cx_native_mixed_wedge_det]
  let A : Matrix (Fin p) (Fin p) ℂ := fun i j => cxNativeCotangentCompare V (f j).val (x i).val
  let D : Matrix (Fin q) (Fin q) ℂ := fun i j => cxNativeCotangentCompare V (g j).val (y i).val
  have h : cxCovectorMatrix (cxOrderedNativeCovectors V J f g)
      (Sum.elim (fun i => (x i).val) (fun j => (y j).val)) =
      Matrix.fromBlocks A 0 0 D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact cx_native_neg_vanishes_on_plus V J (g j) (x i)
    · exact cx_native_plus_vanishes_on_neg V J (f j) (y i)
    · rfl
  rw [h, Matrix.det_fromBlocks_zero₂₁]

theorem cx_native_mixed_wedge_on_fin_order {p q : ℕ}
    (f : Fin p → PosTensorCot V J) (g : Fin q → NegTensorCot V J)
    (x : Fin p → PosTensorTan V J) (y : Fin q → NegTensorTan V J) :
    cxNativeMixedWedgeOnFin V J f g (Fin.addCases (fun i => (x i).val) (fun j => (y j).val)) =
      Matrix.det (fun i j => cxNativeCotangentCompare V (f j).val (x i).val : Matrix (Fin p) (Fin p) ℂ) *
      Matrix.det (fun i j => cxNativeCotangentCompare V (g j).val (y i).val : Matrix (Fin q) (Fin q) ℂ) := by
  change cxNativeMixedWedge V J f g
    (Fin.addCases (fun i => (x i).val) (fun j => (y j).val) ∘ finSumFinEquiv) = _
  have h : (Fin.addCases (fun i => (x i).val) (fun j => (y j).val) ∘ finSumFinEquiv) =
      Sum.elim (fun i => (x i).val) (fun j => (y j).val) := by
    funext i
    cases i <;> simp
  rw [h]
  exact cx_native_mixed_wedge_pure_blocks V J f g x y

theorem cx_native_mixed_wedge_wrong_count {p q : ℕ}
    (f : Fin p → PosTensorCot V J) (g : Fin q → NegTensorCot V J)
    (x : sumTypeSlots p q → Cx V) (s : Finset (sumTypeSlots p q))
    (hp : ∀ i ∈ s, x i ∈ cxType (cxExtend V J.toLinearMap) Complex.I)
    (hn : ∀ i ∉ s, x i ∈ cxType (cxExtend V J.toLinearMap) (-Complex.I))
    (hc : s.card ≠ p) : cxNativeMixedWedge V J f g x = 0 := by
  classical
  rw [cx_native_mixed_wedge_det, Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro sigma _
  let B := cxCovectorMatrix (cxOrderedNativeCovectors V J f g) x
  suffices h : (∏ i, B (sigma i) i) = 0 by
    change _ * (∏ i, B (sigma i) i) = _
    rw [h, mul_zero]
  by_contra h
  have hpos (i : Fin p) : sigma (Sum.inl i) ∈ s := by
    by_contra hi
    have hz : B (sigma (Sum.inl i)) (Sum.inl i) = 0 :=
      cx_native_plus_vanishes_on_neg V J (f i) ⟨x _, hn _ hi⟩
    exact h (Finset.prod_eq_zero (Finset.mem_univ _) hz)
  have hneg (i : Fin q) : sigma (Sum.inr i) ∉ s := by
    intro hi
    have hz : B (sigma (Sum.inr i)) (Sum.inr i) = 0 :=
      cx_native_neg_vanishes_on_plus V J (g i) ⟨x _, hp _ hi⟩
    exact h (Finset.prod_eq_zero (Finset.mem_univ _) hz)
  let emb : Fin p ↪ sumTypeSlots p q :=
    ⟨fun i => sigma (Sum.inl i), sigma.injective.comp Sum.inl_injective⟩
  have hm : (Finset.univ.map emb) = s := by
    ext j
    constructor
    · intro hj
      rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
      exact hpos i
    · intro hj
      obtain ⟨i, rfl⟩ := sigma.surjective j
      rcases i with i | i
      · exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · exact (hneg i hj).elim
  apply hc
  rw [← hm, Finset.card_map, Finset.card_univ, Fintype.card_fin]

def cxNativeMixedWedgeSpan (p q : ℕ) : Submodule ℂ ((Cx V) [⋀^sumTypeSlots p q]→ₗ[ℂ] ℂ) :=
  Submodule.span ℂ {w | ∃ (f : Fin p → PosTensorCot V J) (g : Fin q → NegTensorCot V J),
    cxNativeMixedWedge V J f g = w}

theorem cx_native_mixed_wedge_mem {p q : ℕ}
    (f : Fin p → PosTensorCot V J) (g : Fin q → NegTensorCot V J) :
    cxNativeMixedWedge V J f g ∈ cxNativeMixedWedgeSpan V J p q :=
  Submodule.subset_span ⟨f,g,rfl⟩

theorem cx_native_mixed_span_wrong_count {p q : ℕ}
    (x : sumTypeSlots p q → Cx V) (s : Finset (sumTypeSlots p q))
    (hp : ∀ i ∈ s, x i ∈ cxType (cxExtend V J.toLinearMap) Complex.I)
    (hn : ∀ i ∉ s, x i ∈ cxType (cxExtend V J.toLinearMap) (-Complex.I))
    (hc : s.card ≠ p) {w : (Cx V) [⋀^sumTypeSlots p q]→ₗ[ℂ] ℂ}
    (hw : w ∈ cxNativeMixedWedgeSpan V J p q) : w x = 0 := by
  have H : cxNativeMixedWedgeSpan V J p q ≤ (cxAltEvalLinear x).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,g,rfl⟩
    exact (LinearMap.mem_ker).mpr (cx_native_mixed_wedge_wrong_count V J f g x s hp hn hc)
  exact (LinearMap.mem_ker).mp (H hw)

end NativeWedges

#print axioms cxCovectorMatrix
#print axioms cxDetWedge
#print axioms cx_det_wedge_apply
#print axioms cxAltEvalLinear
#print axioms cx_native_plus_vanishes_on_neg
#print axioms cx_native_neg_vanishes_on_plus
#print axioms cxOrderedNativeCovectors
#print axioms cxNativeMixedWedge
#print axioms cx_native_mixed_wedge_det
#print axioms cxNativeMixedWedgeOnFin
#print axioms cx_native_mixed_wedge_pure_blocks
#print axioms cx_native_mixed_wedge_on_fin_order
#print axioms cx_native_mixed_wedge_wrong_count
#print axioms cxNativeMixedWedgeSpan
#print axioms cx_native_mixed_wedge_mem
#print axioms cx_native_mixed_span_wrong_count

end CannasHarness.Chapter14ActualComplexification
