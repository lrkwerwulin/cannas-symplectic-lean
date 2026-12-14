import CannasHarness.HW20ActualRowQuotientOrbitKernel
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Matrix.Trace

/-! HW20(1), genuine pullback of the original positive coordinate area
tensor on the rectangular matrix space to the native row level.
The sign and scale match the historical HW19(5) coordinate evaluation:
sum of dx∧dy, equivalently Im trace(V Uᴴ). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

noncomputable section
open Function Set ContinuousLinearMap ContinuousAlternatingMap
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.HW20ActualRowRestrictedForm

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowIntrinsic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "R" => Matrix ι κ ℂ

private def entry (i : ι) (j : κ) : R →L[ℝ] ℂ := by
  letI : FiniteDimensional ℝ R := by
    change FiniteDimensional ℝ (ι → κ → ℂ)
    infer_instance
  exact ({ toFun := fun X ↦ X i j
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : R →ₗ[ℝ] ℂ).toContinuousLinearMap

private theorem entry_apply (i : ι) (j : κ) (X : R) : entry i j X = X i j := rfl

private def entryArea (i : ι) (j : κ) : R [⋀^Fin 2]→L[ℝ] ℝ :=
  alternatizeUncurryFin ((Complex.reCLM.comp (entry i j)).smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℝ R ℝ (0 : Fin 1)
      (Complex.imCLM.comp (entry i j))))

private theorem entryArea_eval (i : ι) (j : κ) (U V : R) :
    entryArea i j ![U,V] = (U i j).re * (V i j).im - (V i j).re * (U i j).im := by
  rw [entryArea,alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h₀ : Fin.removeNth 0 (![U,V] : Fin 2 → R) 0 = V := rfl
  have h₁ : Fin.removeNth 1 (![U,V] : Fin 2 → R) 0 = U := rfl
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply,h₀,h₁,
    Matrix.cons_val_zero,Matrix.cons_val_one,ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,entry_apply]
  norm_num
  ring

/-- The literal positive standard ambient two-form in these resident
matrix normed coordinates, before restriction / quotient. -/
def actualRectangularStandardForm (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Matrix ι κ ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ j : κ, ∑ i : ι, entryArea i j

theorem actualRectangularStandardForm_coordinates (U V : R) :
    actualRectangularStandardForm ι κ ![U,V] =
      ∑ j : κ, ∑ i : ι, ((U i j).re * (V i j).im - (V i j).re * (U i j).im) := by
  simp only [actualRectangularStandardForm,ContinuousAlternatingMap.sum_apply,entryArea_eval]

/-- Exact normalization: no sign/scale change from the original
columnwise Euclidean form. -/
theorem actualRectangularStandardForm_trace (U V : R) :
    actualRectangularStandardForm ι κ ![U,V] = (Matrix.trace (V * Uᴴ)).im := by
  rw [actualRectangularStandardForm_coordinates,Matrix.trace_mul_comm V Uᴴ,Matrix.trace]
  change _ = Complex.imCLM (∑ j : κ, (Uᴴ * V) j j)
  rw [_root_.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.conjTranspose_apply,Complex.imCLM_apply,Complex.mul_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im]
  ring

theorem actualRectangularStandardForm_self_phase (U : R) :
    actualRectangularStandardForm ι κ ![U,Complex.I • U] =
      ∑ j : κ, ∑ i : ι, Complex.normSq (U i j) := by
  rw [actualRectangularStandardForm_coordinates]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  change (U i j).re * (Complex.I * U i j).im -
    (Complex.I * U i j).re * (U i j).im = _
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,zero_add]
  ring

theorem actualRectangularStandardForm_self_phase_eq_zero_iff (U : R) :
    actualRectangularStandardForm ι κ ![U,Complex.I • U] = 0 ↔ U = 0 := by
  rw [actualRectangularStandardForm_self_phase]
  constructor
  · intro h
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      Finset.sum_nonneg (fun i _ ↦ Complex.normSq_nonneg (U i j)))).mp h j (Finset.mem_univ j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      Complex.normSq_nonneg (U i j))).mp hj i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  · rintro rfl
    simp

variable [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ

/-- The real continuous alternating pullback on the actual native
tangent of the printed row level, via the true inclusion differential. -/
def actualRowRestrictedTwoForm (A : Z) : M [⋀^Fin 2]→L[ℝ] ℝ :=
  (actualRectangularStandardForm ι κ).compContinuousLinearMap (actualRowInclusionDifferential A)

theorem actualRowRestrictedTwoForm_eval (A : Z) (u v : M) :
    actualRowRestrictedTwoForm A ![u,v] = actualRectangularStandardForm ι κ
      ![actualRowInclusionDifferential A u,actualRowInclusionDifferential A v] := by
  rw [actualRowRestrictedTwoForm,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem actualRowRestrictedTwoForm_trace (A : Z) (u v : M) :
    actualRowRestrictedTwoForm A ![u,v] =
      (Matrix.trace ((actualRowInclusionDifferential A v) * (actualRowInclusionDifferential A u)ᴴ)).im := by
  rw [actualRowRestrictedTwoForm_eval,actualRectangularStandardForm_trace]

#print axioms actualRectangularStandardForm
#print axioms actualRectangularStandardForm_coordinates
#print axioms actualRectangularStandardForm_trace
#print axioms actualRectangularStandardForm_self_phase
#print axioms actualRectangularStandardForm_self_phase_eq_zero_iff
#print axioms actualRowRestrictedTwoForm
#print axioms actualRowRestrictedTwoForm_eval
#print axioms actualRowRestrictedTwoForm_trace
end CannasHarness.Smooth.HW20ActualRowRestrictedForm
