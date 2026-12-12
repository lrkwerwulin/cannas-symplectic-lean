import CannasHarness.Chapter16DolbeaultFiniteInduction
import CannasHarness.Chapter16NativeDbarProjection

/-! Native alternating-form dictionary for the local degree-one
Dolbeault solver. Actual projected exterior closedness is converted to
true coefficient closedness, not supplied as a replacement premise. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16NativeDbarDictionary
open Ch16CauchyKernel Ch16MixedDbarDerivatives Ch16DolbeaultElimination
open Ch16NativeDbarProjection Ch16CoordinateDbarCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def standardJ : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

theorem standardJ_apply (v : E) : standardJ v = Complex.I • v := rfl

def oneForm (a : E → E →L[ℝ] ℂ) : E → E [⋀^Fin 1]→L[ℝ] ℂ :=
  fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) (a x)

theorem oneForm_pair (a : E → E →L[ℝ] ℂ) (x v : E) : oneForm a x ![v] = a x v := rfl

theorem covector_eval_fderiv (a : E → E →L[ℝ] ℂ) (x v : E)
    (ha : DifferentiableAt ℝ a x) :
    fderiv ℝ (fun y => a y v) x = (ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ a x) :=
  ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x ha.hasFDerivAt).fderiv

/-- Actual derivative of a local complex-antilinear covector field is
itself antlinear in the covector slot. This is derived from local equality. -/
theorem covector_derivative_antilinear (a : E → E →L[ℝ] ℂ) {U : Set E} (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U)
    (hAnti : ∀ x ∈ U, ∀ v, a x (Complex.I • v) = -Complex.I * a x v)
    (x : E) (hx : x ∈ U) (v w : E) :
    fderiv ℝ a x w (Complex.I • v) = -Complex.I * fderiv ℝ a x w v := by
  have hd := (ha.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hNear : (fun y => a y (Complex.I • v)) =ᶠ[𝓝 x] (fun y => -Complex.I * a y v) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hAnti y hy v
  have hL := covector_eval_fderiv a x (Complex.I • v) hd
  have hR : fderiv ℝ (fun y => -Complex.I * a y v) x =
      -Complex.I • ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ a x)) :=
    (((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x hd.hasFDerivAt).const_smul (-Complex.I)).fderiv
  have he := hNear.fderiv_eq (𝕜 := ℝ)
  rw [hL,hR] at he
  exact DFunLike.congr_fun he w

/-- Native exterior derivative of the actual alternating one-form. -/
theorem oneForm_extDeriv_pair (a : E → E →L[ℝ] ℂ) (x v w : E)
    (ha : DifferentiableAt ℝ a x) :
    extDeriv (oneForm a) x ![v,w] = fderiv ℝ a x v w - fderiv ℝ a x w v := by
  let O := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hD : fderiv ℝ (oneForm a) x = O.comp (fderiv ℝ a x) :=
    (O.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) ![v,w] = ![w] := by funext i; fin_cases i; rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![v,w] = ![v] := by funext i; fin_cases i; rfl
  rw [h0,h1,hD]
  change (1 : ℤ) • (fderiv ℝ a x v w) + (-1 : ℤ) • (fderiv ℝ a x w v) = _
  simp [sub_eq_add_neg]

/-- Exact native projected exterior derivative equals actual coordinate
bar-partial skew. No coefficient-closedness premise is used. -/
theorem projection02_coefficient_pair (a : E → E →L[ℝ] ℂ) {U : Set E} (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U)
    (hAnti : ∀ x ∈ U, ∀ v, a x (Complex.I • v) = -Complex.I * a x v)
    (x : E) (hx : x ∈ U) (v w : E) :
    projection02 standardJ (extDeriv (oneForm a) x) ![v,w] =
      dbarAlong (fun y => a y w) v x - dbarAlong (fun y => a y v) w x := by
  have hd := (ha.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [projection02_pair]
  simp only [standardJ_apply,oneForm_extDeriv_pair a x _ _ hd]
  rw [covector_derivative_antilinear a hU ha hAnti x hx w v,
    covector_derivative_antilinear a hU ha hAnti x hx v w,
    covector_derivative_antilinear a hU ha hAnti x hx w (Complex.I • v),
    covector_derivative_antilinear a hU ha hAnti x hx v (Complex.I • w)]
  unfold dbarAlong
  rw [covector_eval_fderiv a x w hd,covector_eval_fderiv a x v hd,
    barEvaluation_apply,barEvaluation_apply]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Actual scalar bar-covector of a complex-valued function. -/
def scalarBarCovector (f : E → ℂ) (x : E) : E →L[ℝ] ℂ :=
  (1/2 : ℝ) • (fderiv ℝ f x + Complex.I • (fderiv ℝ f x).comp standardJ)

theorem scalarBarCovector_pair (f : E → ℂ) (x v : E) :
    scalarBarCovector f x v = dbarAlong f v x := by
  unfold scalarBarCovector dbarAlong
  rw [barEvaluation_apply]
  change ((1/2 : ℝ) : ℂ) * (fderiv ℝ f x v + Complex.I * fderiv ℝ f x (Complex.I • v)) = _
  norm_num

theorem scalarBarCovector_antilinear (f : E → ℂ) (x v : E) :
    scalarBarCovector f x (Complex.I • v) = -Complex.I * scalarBarCovector f x v := by
  rw [scalarBarCovector_pair,scalarBarCovector_pair]
  unfold dbarAlong
  rw [barEvaluation_apply,barEvaluation_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

#print axioms covector_derivative_antilinear
#print axioms oneForm_extDeriv_pair
#print axioms projection02_coefficient_pair
#print axioms scalarBarCovector_antilinear
end CannasHarness.Smooth.Ch16NativeDbarDictionary
