import CannasHarness.Chapter16CauchyParameterDerivatives
import Mathlib.Analysis.Complex.Conformal

/-! Native interpretation of the commuting parameter bar-partial
coefficient and preservation of genuine complex differentiability. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16CauchyParameterHolomorphic
open Ch16CauchyKernel Ch16CauchyTransformSmooth Ch16CauchyParameterDerivatives

/-- The coefficient is the actual Frechet derivative in the fixed
parameter slice, not an unrelated formal operator. -/
theorem parameterDbar_eq_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (a : P → ℂ → ℂ) (v p : P) (z : ℂ)
    (ha : DifferentiableAt ℝ (Function.uncurry a) (p,z)) :
    parameterDbar a v p z = (1/2 : ℂ) *
      (fderiv ℝ (fun q => a q z) p v + Complex.I * fderiv ℝ (fun q => a q z) p (Complex.I • v)) := by
  have hι : HasFDerivAt (fun q : P => (q,z))
      ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] ℂ)) p :=
    (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (𝕜 := ℝ) z p)
  have hh := ha.hasFDerivAt.comp p hι
  have hD : fderiv ℝ (fun q => a q z) p =
      (fderiv ℝ (Function.uncurry a) (p,z)).comp
        ((ContinuousLinearMap.id ℝ P).prod (0 : P →L[ℝ] ℂ)) := hh.fderiv
  unfold parameterDbar
  rw [parameterDbarOperator_apply,hD]
  rfl

theorem parameterDbar_eq_dbarScalar (a : ℂ → ℂ → ℂ) (p z : ℂ)
    (ha : DifferentiableAt ℝ (Function.uncurry a) (p,z)) :
    parameterDbar a 1 p z = dbarScalar (fun q => a q z) p := by
  rw [parameterDbar_eq_slice a 1 p z ha]
  unfold dbarScalar
  rw [dbarDerivative_apply]
  simp only [smul_eq_mul,mul_one]

/-- The ordinary native Cauchy-Riemann criterion expressed in the
actual scalar Wirtinger coefficient. -/
theorem dbar_zero_iff_complex_differentiable (a : ℂ → ℂ) (p : ℂ)
    (ha : DifferentiableAt ℝ a p) :
    dbarScalar a p = 0 ↔ DifferentiableAt ℂ a p := by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  constructor
  · intro hz
    refine ⟨ha,?_⟩
    unfold dbarScalar at hz
    rw [dbarDerivative_apply] at hz
    have he : fderiv ℝ a p 1 + Complex.I * fderiv ℝ a p Complex.I = 0 :=
      (mul_eq_zero.mp hz).resolve_left (by norm_num)
    change fderiv ℝ a p Complex.I = Complex.I * fderiv ℝ a p 1
    calc
      fderiv ℝ a p Complex.I = -(Complex.I * (Complex.I * fderiv ℝ a p Complex.I)) := by
        rw [← mul_assoc,Complex.I_mul_I]
        ring
      _ = Complex.I * fderiv ℝ a p 1 := by linear_combination -Complex.I * he
  · rintro ⟨_,h⟩
    unfold dbarScalar
    rw [dbarDerivative_apply]
    change (1/2 : ℂ) * (fderiv ℝ a p 1 + Complex.I * fderiv ℝ a p Complex.I) = 0
    change fderiv ℝ a p Complex.I = Complex.I * fderiv ℝ a p 1 at h
    rw [h,← mul_assoc,Complex.I_mul_I]
    ring

/-- Actual complex differentiability of the untouched complex parameter
is preserved by the genuine scalar Cauchy transform, not just real smoothness. -/
theorem transform_preserves_holomorphic_parameter (a : ℂ → ℂ → ℂ)
    {S K : Set ℂ} (hS : IsOpen S) (hK : IsCompact K)
    (hSupport : ∀ p z, p ∈ S → z ∉ K → a p z = 0)
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (S ×ˢ univ))
    (p : ℂ) (hp : p ∈ S) (hHol : ∀ y, DifferentiableAt ℂ (fun q => a q y) p) (z : ℂ) :
    DifferentiableAt ℂ (fun q => cauchyTransform (a q) z) p := by
  have hDiff (y : ℂ) : DifferentiableAt ℝ (Function.uncurry a) (p,y) :=
    ((ha.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp,mem_univ y⟩)).differentiableAt (by simp))
  have hZero (y : ℂ) : parameterDbar a 1 p y = 0 := by
    rw [parameterDbar_eq_dbarScalar a p y (hDiff y)]
    exact (dbar_zero_iff_complex_differentiable _ p ((hHol y).restrictScalars ℝ)).mpr (hHol y)
  have ht := transform_parameter_contDiff hS hK a hSupport ha
  have htDiff : DifferentiableAt ℝ
      (Function.uncurry (fun q => cauchyTransform (a q))) (p,z) :=
    (ht.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp,mem_univ z⟩)).differentiableAt (by simp)
  have hι : DifferentiableAt ℝ (fun q : ℂ => (q,z)) p :=
    (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const z)
  have htSlice := htDiff.comp p hι
  change DifferentiableAt ℝ (fun q => cauchyTransform (a q) z) p at htSlice
  apply (dbar_zero_iff_complex_differentiable _ p htSlice).mp
  rw [← parameterDbar_eq_dbarScalar _ p z htDiff]
  exact transform_preserves_parameter_dbar_zero a hS hK hSupport ha 1 p hp hZero z

#print axioms parameterDbar_eq_slice
#print axioms parameterDbar_eq_dbarScalar
#print axioms dbar_zero_iff_complex_differentiable
#print axioms transform_preserves_holomorphic_parameter
end CannasHarness.Smooth.Ch16CauchyParameterHolomorphic
