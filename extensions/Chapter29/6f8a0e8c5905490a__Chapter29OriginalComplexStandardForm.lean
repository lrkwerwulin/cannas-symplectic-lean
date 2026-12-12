import CannasHarness.Chapter29KernelHamiltonianTensor
import CannasHarness.Chapter16LocalExteriorCalculus

/-! The ORIGINAL standard complex-coordinate tensor is bundled as a
true native alternating differential form, without altering its sign. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalComplexStandardForm
open CannasHarness.Smooth
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
variable {I : Type*} (s : Finset I)

/-- The actual positive sum dx_j wedge dy_j, now a genuine continuous
alternating map, equal to the previously checked original bilinear tensor. -/
def actualComplexStandardAlternating : (s→ℂ)[⋀^Fin 2]→L[ℝ]ℝ where
  toFun v := actualComplexStandardOmega s (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp
  map_update_smul' v i a x := by
    fin_cases i <;> simp
  map_eq_zero_of_eq' v i j he hne := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · change v 0=v 1 at he
      change actualComplexStandardOmega s (v 0) (v 1)=0
      rw [he]
      exact actualComplexStandardOmega_alternating s _
    · change v 1=v 0 at he
      change actualComplexStandardOmega s (v 0) (v 1)=0
      rw [he]
      exact actualComplexStandardOmega_alternating s _
    · exact False.elim (hne rfl)
  cont := ((actualComplexStandardOmega s).continuous.comp (continuous_apply 0)).clm_apply (continuous_apply 1)

theorem actualComplexStandardAlternating_eval (u v : s→ℂ) :
    actualComplexStandardAlternating s ![u,v]=actualComplexStandardOmega s u v := rfl

/-- Constant native ambient differential form in the ORIGINAL selected
complex coordinates. No cotangent/real-coordinate replacement space. -/
def actualComplexStandardForm : Form (s→ℂ) (s→ℂ) 2 := fun _↦actualComplexStandardAlternating s

theorem actualComplexStandardForm_eval (z u v : s→ℂ) :
    Form.eval₂ (actualComplexStandardForm s) z u v=actualComplexStandardOmega s u v := rfl

theorem actualComplexStandardForm_smooth : Form.IsSmooth (actualComplexStandardForm s) := by
  intro p
  rw [inChart_model]
  exact contDiffOn_const

theorem actualComplexStandardForm_closed : Form.IsClosed (actualComplexStandardForm s) := by
  intro p y _hy
  rw [inChart_model]
  unfold actualComplexStandardForm extDerivWithin
  rw [fderivWithin_const_apply,←ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  exact map_zero _

theorem actualComplexStandardForm_nondegenerate : Form.IsNondegenerate (actualComplexStandardForm s) := by
  intro p u hu
  exact actualComplexStandardOmega_nondegenerate s u (fun v↦hu v)

/-- Literal fixed ORIGINAL coordinate-phase multiplication as an actual
real continuous linear operator. -/
def actualComplexPhaseLinear (g : s→Circle) : (s→ℂ)→L[ℝ](s→ℂ) :=
  ContinuousLinearMap.pi (fun i↦(ContinuousLinearMap.mul ℝ ℂ (g i : ℂ)).comp (ContinuousLinearMap.proj i))

theorem actualComplexPhaseLinear_value (g : s→Circle) (u : s→ℂ) (i : s) :
    actualComplexPhaseLinear s g u i=(g i : ℂ)*u i := rfl

/-- The actual positive original omega0 is invariant under ALL fixed
coordinate phases, not just infinitesimally invariant directions. -/
theorem actualComplexStandardOmega_phase_invariant (g : s→Circle) (u v : s→ℂ) :
    actualComplexStandardOmega s (actualComplexPhaseLinear s g u) (actualComplexPhaseLinear s g v)=
      actualComplexStandardOmega s u v := by
  rw [actualComplexStandardOmega_value,actualComplexStandardOmega_value]
  apply Finset.sum_congr rfl
  intro i _
  have hN : (g i : ℂ).re^2+(g i : ℂ).im^2=1 := by
    simpa only [Complex.normSq_apply,pow_two] using Circle.normSq_coe (g i)
  change (((g i : ℂ)*u i).re*((g i : ℂ)*v i).im-
      ((g i : ℂ)*u i).im*((g i : ℂ)*v i).re)=_
  calc
    _ = ((g i : ℂ).re^2+(g i : ℂ).im^2)*((u i).re*(v i).im-(u i).im*(v i).re) := by
      simp only [Complex.mul_re,Complex.mul_im]
      ring
    _ = _ := by rw [hN,one_mul]

end CannasHarness.Chapter29OriginalComplexStandardForm
