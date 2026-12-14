import CannasHarness.Chapter29ActualPrimitiveFacetPresentation
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.FDeriv.Linear

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (B : ActualPrimitiveFacetPresentation K J P)

/-- Transport by a true indexing equivalence, from the source complex or real product. -/
def facetReindex {X : Type} (e : ↥A.indices ≃ ↥B.indices) (z : ↥A.indices → X) :
    ↥B.indices → X := z ∘ e.symm

@[simp]
theorem facetReindex_apply {X : Type} (e : ↥A.indices ≃ ↥B.indices)
    (z : ↥A.indices → X) (i : ↥A.indices) :
    facetReindex A B e z (e i) = z i := by
  simp [facetReindex]

@[simp]
theorem facetReindex_symm {X : Type} (e : ↥A.indices ≃ ↥B.indices)
    (z : ↥A.indices → X) :
    facetReindex B A e.symm (facetReindex A B e z) = z := by
  funext i
  exact facetReindex_apply A B e z i

theorem facetReindex_continuous {X : Type} [TopologicalSpace X]
    (e : ↥A.indices ≃ ↥B.indices) :
    Continuous (facetReindex (X:=X) A B e) :=
  continuous_pi fun j ↦ continuous_apply (e.symm j)

/-- The ordinary real continuous linear map between the two actual C-products. -/
def facetReindexComplex (e : ↥A.indices ≃ ↥B.indices) :
    (↥A.indices → ℂ) →L[ℝ] (↥B.indices → ℂ) where
  toFun := facetReindex A B e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := facetReindex_continuous A B e

theorem facetReindexComplex_hasFDerivAt (e : ↥A.indices ≃ ↥B.indices)
    (z : ↥A.indices → ℂ) :
    HasFDerivAt (facetReindex (X:=ℂ) A B e) (facetReindexComplex A B e) z :=
  (facetReindexComplex A B e).hasFDerivAt

variable (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))

/-- The literal original real normal map, here in the common physical frame. -/
def facetRealNormal (a : ↥A.indices → ℝ) : K → ℝ :=
  ∑ i, a i • realRow (A.rows i.val)

/-- The actual affine component uses the book construction's minus sign and factor 1/2. -/
def facetAffineValue (z : ↥A.indices → ℂ) (a : ↥A.indices → ℝ) : ℝ :=
  ∑ i, a i * (A.bounds i.val - Complex.normSq (z i) / 2)

include he in
theorem facetRealNormal_reindex (a : ↥A.indices → ℝ) :
    facetRealNormal B (facetReindex A B e a) = facetRealNormal A a := by
  unfold facetRealNormal
  rw [← e.sum_comp (fun j ↦ facetReindex A B e a j • realRow (B.rows j.val))]
  apply Finset.sum_congr rfl
  intro i _
  rw [facetReindex_apply]
  have hi : A.rows i.val = B.rows (e i).val := congrArg Prod.fst (he i)
  rw [hi]

include he in
theorem facetAffineValue_reindex (z : ↥A.indices → ℂ) (a : ↥A.indices → ℝ) :
    facetAffineValue B (facetReindex A B e z) (facetReindex A B e a) =
      facetAffineValue A z a := by
  unfold facetAffineValue
  rw [← e.sum_comp (fun j ↦ facetReindex A B e a j *
    (B.bounds j.val - Complex.normSq (facetReindex A B e z j) / 2))]
  apply Finset.sum_congr rfl
  intro i _
  rw [facetReindex_apply,facetReindex_apply]
  have hi : A.bounds i.val = B.bounds (e i).val := congrArg Prod.snd (he i)
  rw [hi]

/-- Pointwise zero of the original affine moment restricted to the literal real normal kernel. -/
def facetAffineKernelLevel (z : ↥A.indices → ℂ) : Prop :=
  ∀ a : ↥A.indices → ℝ, facetRealNormal A a = 0 → facetAffineValue A z a = 0

include he in
theorem facetAffineKernelLevel_reindex (z : ↥A.indices → ℂ) :
    facetAffineKernelLevel A z ↔ facetAffineKernelLevel B (facetReindex A B e z) := by
  constructor
  · intro h a ha
    let r := facetReindex B A e.symm a
    have hh : facetReindex A B e r = a := facetReindex_symm B A e.symm a
    rw [← hh] at ha ⊢
    rw [facetRealNormal_reindex A B e he] at ha
    rw [facetAffineValue_reindex A B e he]
    exact h r ha
  · intro h a ha
    have hA : facetRealNormal B (facetReindex A B e a) = 0 := by
      rwa [facetRealNormal_reindex A B e he]
    have hB := h (facetReindex A B e a) hA
    rwa [facetAffineValue_reindex A B e he] at hB

/-- A witness is the unchanged physical covector, not a renamed moment value. -/
def facetFeasibleCovectorGraph (z : ↥A.indices → ℂ) (q : (K → ℝ) →L[ℝ] ℝ) : Prop :=
  q ∈ P ∧ ∀ i : ↥A.indices, Complex.normSq (z i) =
    2 * (A.bounds i.val - q (realRow (A.rows i.val)))

include he in
theorem facetFeasibleCovectorGraph_reindex (z : ↥A.indices → ℂ) (q : (K → ℝ) →L[ℝ] ℝ) :
    facetFeasibleCovectorGraph A z q ↔ facetFeasibleCovectorGraph B (facetReindex A B e z) q := by
  have h j : Complex.normSq (facetReindex A B e z (e j)) =
      2 * (B.bounds (e j).val - q (realRow (B.rows (e j).val))) ↔
      Complex.normSq (z j) = 2 * (A.bounds j.val - q (realRow (A.rows j.val))) := by
    rw [facetReindex_apply]
    exact Iff.of_eq (congrArg (fun p : (K → ℤ) × ℝ ↦
      Complex.normSq (z j) = 2 * (p.2 - q (realRow p.1))) (he j).symm)
  constructor
  · rintro ⟨hq,hA⟩
    refine ⟨hq,?_⟩
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact (h i).mpr (hA i)
  · rintro ⟨hq,hB⟩
    exact ⟨hq,fun i ↦ (h i).mp (hB (e i))⟩

/-- The literal original stock tensor on the two real tangent arguments. -/
def facetAmbientStandardTensor (u v : ↥A.indices → ℂ) : ℝ :=
  ∑ i, ((u i).re * (v i).im - (u i).im * (v i).re)

theorem facetAmbientStandardTensor_reindex (u v : ↥A.indices → ℂ) :
    facetAmbientStandardTensor B (facetReindexComplex A B e u) (facetReindexComplex A B e v) =
      facetAmbientStandardTensor A u v := by
  unfold facetAmbientStandardTensor
  rw [← e.sum_comp (fun j ↦
    (facetReindexComplex A B e u j).re * (facetReindexComplex A B e v j).im -
    (facetReindexComplex A B e u j).im * (facetReindexComplex A B e v j).re)]
  apply Finset.sum_congr rfl
  intro i _
  change (facetReindex A B e u (e i)).re * (facetReindex A B e v (e i)).im -
    (facetReindex A B e u (e i)).im * (facetReindex A B e v (e i)).re = _
  simp only [facetReindex_apply]

/-- The same equality holds with the fixed unit-period book factor. -/
theorem facetAmbientBookTensor_reindex (u v : ↥A.indices → ℂ) :
    (2 * Real.pi)⁻¹ * facetAmbientStandardTensor B
      (facetReindexComplex A B e u) (facetReindexComplex A B e v) =
    (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A u v :=
  congrArg (fun z : ℝ ↦ (2 * Real.pi)⁻¹ * z) (facetAmbientStandardTensor_reindex A B e u v)

#print axioms facetAmbientBookTensor_reindex
#print axioms facetReindexComplex_hasFDerivAt
#print axioms facetRealNormal_reindex
#print axioms facetAffineValue_reindex
#print axioms facetAffineKernelLevel_reindex
#print axioms facetFeasibleCovectorGraph_reindex
#print axioms facetAmbientStandardTensor_reindex
end CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
