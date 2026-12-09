import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# The standard two-form under real padding in the Delzant chart

Cannas da Silva §29.1, toric quotient chart. Coordinates in the chosen
index subset are retained; all other coordinates take values in the
real line inside ℂ. The result is pointwise on any smooth padding patch
and does not require a regularity hypothesis on the toric quotient.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators ContDiff
open ContinuousLinearMap

namespace CannasHarness.Smooth

/-- The standard form dx ∧ dy on one complex coordinate regarded as real. -/
def delzantComplexStdForm : ℂ [⋀^Fin 2]→L[ℝ] ℝ where
  toContinuousMultilinearMap :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      ![Complex.reCLM, Complex.imCLM] -
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      ![Complex.imCLM, Complex.reCLM]
  map_eq_zero_of_eq' v i j h₁ h₂ := by
    have h : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, Fin.prod_univ_two, h, mul_comm]

theorem delzantComplexStdForm_apply (v : Fin 2 → ℂ) :
    delzantComplexStdForm v =
      (v 0).re * (v 1).im - (v 0).im * (v 1).re := by
  change ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      ![Complex.reCLM, Complex.imCLM] -
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      ![Complex.imCLM, Complex.reCLM]) v = _
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, Fin.prod_univ_two]

/-- The literal ambient standard real symplectic two-form, with no π factor. -/
def delzantCoordinateStdForm (ι : Type*) [Fintype ι] :
    (ι → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ i : ι, delzantComplexStdForm.compContinuousLinearMap (ContinuousLinearMap.proj i)

theorem delzantCoordinateStdForm_apply {ι : Type*} [Fintype ι]
    (v : Fin 2 → (ι → ℂ)) :
    delzantCoordinateStdForm ι v =
      ∑ i : ι, ((v 0 i).re * (v 1 i).im - (v 0 i).im * (v 1 i).re) := by
  simp [delzantCoordinateStdForm, delzantComplexStdForm_apply]

theorem delzantCoordinateStdForm_apply_hermitian {ι : Type*} [Fintype ι]
    (v : Fin 2 → (ι → ℂ)) :
    delzantCoordinateStdForm ι v = ∑ i : ι, (star (v 0 i) * v 1 i).im := by
  rw [delzantCoordinateStdForm_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_im]
  ring

variable {ι : Type*} [Fintype ι] (I : ι → Prop) [DecidablePred I]
local notation "C₀" => ({i : ι // I i} → ℂ)

/-- Keep the coordinates indexed by I; use the supplied real radius off I. -/
def delzantRealPadding (r : {i : ι // ¬ I i} → C₀ → ℝ) (q : C₀) (i : ι) : ℂ :=
  if h : I i then q ⟨i, h⟩ else Complex.ofReal (r ⟨i, h⟩ q)

/-- Jacobian of the padding: the original velocities on I and entirely real
velocities on the complementary coordinates. -/
theorem delzantRealPadding_fderiv
    (r : {i : ι // ¬ I i} → C₀ → ℝ) (q v : C₀)
    (hr : ∀ i, DifferentiableAt ℝ (r i) q) (i : ι) :
    fderiv ℝ (delzantRealPadding I r) q v i =
      if h : I i then v ⟨i, h⟩ else Complex.ofReal (fderiv ℝ (r ⟨i,h⟩) q v) := by
  have hd (a : ι) : DifferentiableAt ℝ (fun w ↦ delzantRealPadding I r w a) q := by
    by_cases h : I a
    · simp only [delzantRealPadding, dif_pos h]
      exact (ContinuousLinearMap.proj (R := ℝ) ⟨a,h⟩ : C₀ →L[ℝ] ℂ).differentiableAt
    · simp only [delzantRealPadding, dif_neg h]
      exact Complex.ofRealCLM.differentiableAt.comp q (hr ⟨a,h⟩)
  have hda : DifferentiableAt ℝ (delzantRealPadding I r) q :=
    differentiableAt_pi.mpr hd
  have he := congrArg (fun L : C₀ →L[ℝ] ℂ ↦ L v) (fderiv_apply hda i)
  change fderiv ℝ (fun w ↦ delzantRealPadding I r w i) q v =
    fderiv ℝ (delzantRealPadding I r) q v i at he
  rw [← he]
  by_cases h : I i
  · simp only [delzantRealPadding, dif_pos h]
    exact congrArg (fun L : C₀ →L[ℝ] ℂ ↦ L v)
      ((ContinuousLinearMap.proj (R := ℝ) ⟨i,h⟩ : C₀ →L[ℝ] ℂ).hasFDerivAt.fderiv)
  · simp only [delzantRealPadding, dif_neg h]
    exact congrArg (fun L : C₀ →L[ℝ] ℂ ↦ L v)
      ((Complex.ofRealCLM.hasFDerivAt.comp q (hr ⟨i,h⟩).hasFDerivAt).fderiv)

/-- Exact equality of continuous alternating two-forms under the actual real
Fréchet derivative. Positivity of the real radii is irrelevant to the equality. -/
theorem delzantRealPadding_pullback_stdForm
    (r : {i : ι // ¬ I i} → C₀ → ℝ) (q : C₀)
    (hr : ∀ i, DifferentiableAt ℝ (r i) q) :
    (delzantCoordinateStdForm ι).compContinuousLinearMap
      (fderiv ℝ (delzantRealPadding I r) q) = delzantCoordinateStdForm {i : ι // I i} := by
  ext v
  change delzantCoordinateStdForm ι (fun j ↦ fderiv ℝ (delzantRealPadding I r) q (v j)) =
    delzantCoordinateStdForm {i : ι // I i} v
  rw [delzantCoordinateStdForm_apply, delzantCoordinateStdForm_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype I]
  simp only [delzantRealPadding_fderiv I r q _ hr]
  have hzero : ∑ i : {i : ι // ¬ I i},
      ((if h : I i.val then v 0 ⟨i.val, h⟩ else Complex.ofReal (fderiv ℝ (r ⟨i.val,h⟩) q (v 0))).re *
       (if h : I i.val then v 1 ⟨i.val, h⟩ else Complex.ofReal (fderiv ℝ (r ⟨i.val,h⟩) q (v 1))).im -
       (if h : I i.val then v 0 ⟨i.val, h⟩ else Complex.ofReal (fderiv ℝ (r ⟨i.val,h⟩) q (v 0))).im *
       (if h : I i.val then v 1 ⟨i.val, h⟩ else Complex.ofReal (fderiv ℝ (r ⟨i.val,h⟩) q (v 1))).re) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [i.property]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.property]

/-- A genuinely smooth real-padding map on an open chart pulls back the
constant ambient form to the constant standard form on the retained coordinates. -/
theorem delzantRealPadding_smoothOn_and_pullback
    (r : {i : ι // ¬ I i} → C₀ → ℝ) {D : Set C₀} (hD : IsOpen D)
    (hr : ∀ i, ContDiffOn ℝ ∞ (r i) D) :
    ContDiffOn ℝ ∞ (delzantRealPadding I r) D ∧
    ∀ q ∈ D, (delzantCoordinateStdForm ι).compContinuousLinearMap
      (fderiv ℝ (delzantRealPadding I r) q) = delzantCoordinateStdForm {i : ι // I i} := by
  constructor
  · apply contDiffOn_pi.mpr
    intro a
    by_cases h : I a
    · simp only [delzantRealPadding, dif_pos h]
      exact (ContinuousLinearMap.proj (R := ℝ) ⟨a,h⟩ : C₀ →L[ℝ] ℂ).contDiff.contDiffOn
    · simp only [delzantRealPadding, dif_neg h]
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hr ⟨a,h⟩)
  · intro q hq
    exact delzantRealPadding_pullback_stdForm I r q
      (fun i ↦ ((hr i q hq).contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp))

#print axioms delzantCoordinateStdForm_apply_hermitian
#print axioms delzantRealPadding_fderiv
#print axioms delzantRealPadding_pullback_stdForm
#print axioms delzantRealPadding_smoothOn_and_pullback

end CannasHarness.Smooth
