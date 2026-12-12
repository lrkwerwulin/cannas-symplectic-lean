import CannasHarness.Chapter11HoferNativeWholePlaneLogPolarMap
import CannasHarness.Chapter11HoferNativeHalfCylinderActionLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual signed action of the pulled-back small circles
tends to zero. The given plane is smooth at its real Cartesian
center; the angular derivative is not treated as a fixed vector
at a shrinking loop. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Function Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "k" => nativeHoferTurn

def nativePlaneRadialActionExpression (a : P→ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1,
    fderiv ℝ a (nativeHoferCircle r t) (k • nativeHoferCircle r t)

theorem native_plane_radial_action_expression_continuous
    (a : P→ℝ) (ha : ContDiff ℝ ∞ a) :
    Continuous (nativePlaneRadialActionExpression a) := by
  let c := fun z : P=>nativeHoferCircle z.1 z.2
  have hC : Continuous c := native_hofer_circle_smooth.continuous
  have hD : Continuous (fderiv ℝ a) := ha.continuous_fderiv (by simp)
  have hU : Continuous (uncurry (fun r t=>
      fderiv ℝ a (nativeHoferCircle r t) (k • nativeHoferCircle r t))) :=
    (hD.comp hC).clm_apply (hC.const_smul k)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hU (0:ℝ) 1

theorem native_plane_radial_action_expression_zero (a : P→ℝ) :
    nativePlaneRadialActionExpression a 0=0 := by
  have hZ (t : ℝ) : nativeHoferCircle 0 t=(0:P) := by
    change (0*Real.cos (k*t-Real.pi),0*Real.sin (k*t-Real.pi))=(0,0)
    simp
  simp [nativePlaneRadialActionExpression,hZ]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_native_log_polar_signed_action_eq_radial
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E) (hJ2 : ∀ p (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v)) (s : ℝ) :
    nativeHalfSliceAction α (F.u∘nativeHoferLogPolar) s=
      nativePlaneRadialActionExpression F.a (Real.exp (k*s)) := by
  unfold nativeHalfSliceAction nativePlaneRadialActionExpression
  apply intervalIntegral.integral_congr
  intro t _
  let z : P := (s,t)
  have hCR := actual_native_whole_plane_log_polar_equations α R hR J hJ2 F z
  have hDA := (actual_native_whole_plane_log_polar_derivatives α R (fun p v=>J p v) F z).2
  have hS := (native_hofer_log_polar_columns z).1
  change _ = fderiv ℝ F.a (nativeHoferLogPolar z) (k • nativeHoferLogPolar z)
  calc
    _=fderiv ℝ (F.a∘nativeHoferLogPolar) z domainS := hCR.real_s.symm
    _=_ := by rw [hDA,ContinuousLinearMap.comp_apply,hS]

theorem actual_native_log_polar_shrinking_contact_action
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E) (hJ2 : ∀ p (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v)) :
    Tendsto (nativeHalfSliceAction α (F.u∘nativeHoferLogPolar)) atBot (𝓝 0) := by
  have hR0 : Tendsto (fun s : ℝ=>Real.exp (k*s)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot native_hofer_turn_pos)
  have hC := ((native_plane_radial_action_expression_continuous F.a F.smooth_a).continuousAt (x:=0)).tendsto.comp hR0
  rw [native_plane_radial_action_expression_zero] at hC
  exact hC.congr (fun s=>(actual_native_log_polar_signed_action_eq_radial α R hR J hJ2 F s).symm)

#print axioms native_plane_radial_action_expression_continuous
#print axioms actual_native_log_polar_signed_action_eq_radial
#print axioms actual_native_log_polar_shrinking_contact_action
end CannasHarness.Smooth.Ch11HoferEnergy
