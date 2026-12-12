import CannasHarness.Chapter11HoferNativeRoundDiskGeometry
import CannasHarness.Chapter11HoferNativeLogPolarCutoffNaturality

/-! Exact pullback of an arbitrary actual smooth one-form in the
positive (radial, angular) order, including the seam coefficients
and the shrinking boundary integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 520000
noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped Topology ContDiff Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeDisk
open Ch11HoferEnergy Ch16LocalExteriorCalculus Ch27ActualPullback
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "χ" => nativeHoferLogPolar
local notation "k" => nativeHoferTurn

def nativeHoferDiskLogPull (B : PlaneOneCoefficients) : PlaneOneCoefficients := Form.pullback χ B

def nativeHoferPlaneExteriorDensity (B : PlaneOneCoefficients) (x : P) : ℝ :=
  Form.eval₂ (Form.exteriorDerivative B) x domainS domainT

private theorem native_disk_form_smooth (B : PlaneOneCoefficients) (hB : ContDiff ℝ ∞ B) :
    Form.IsSmooth B := by
  intro p
  rw [inChart_model]
  exact hB.contDiffOn

theorem native_hofer_disk_log_pull_smooth (B : PlaneOneCoefficients) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (nativeHoferDiskLogPull B) :=
  contDiff_iff_contDiffAt.mpr (fun z=>actual_local_pullback_contDiffAt B (native_disk_form_smooth B hB)
    χ isOpen_univ native_hofer_log_polar_smooth.contMDiff.contMDiffOn z (mem_univ z))

theorem native_hofer_plane_exterior_density_continuous
    (B : PlaneOneCoefficients) (hB : ContDiff ℝ ∞ B) :
    Continuous (nativeHoferPlaneExteriorDensity B) := by
  have h₁ := (nativePlaneCoefficient_smooth B hB domainT).continuous_fderiv (by simp)
  have h₂ := (nativePlaneCoefficient_smooth B hB domainS).continuous_fderiv (by simp)
  exact ((h₁.clm_apply continuous_const).sub (h₂.clm_apply continuous_const)).congr
    (fun z=>(actual_plane_exterior_pair_eq_partial_difference B hB z).symm)

theorem native_hofer_disk_log_pull_coefficient
    (B : PlaneOneCoefficients) (z v : P) :
    nativePlaneCoefficient (nativeHoferDiskLogPull B) v z=
      nativePlaneCoefficient B (nativeHoferLogPolarDerivative z v) (χ z) := by
  have hχ := (native_hofer_log_polar_hasFDerivAt z).hasMFDerivAt.mfderiv
  change B (χ z) (fun i=>mfderiv IP IP χ z (![v] i))=
    B (χ z) ![nativeHoferLogPolarDerivative z v]
  rw [hχ]
  apply congrArg (B (χ z))
  funext i
  fin_cases i
  rfl

theorem native_hofer_disk_log_pull_seam
    (B : PlaneOneCoefficients) (s : ℝ) :
    nativePlaneCoefficient (nativeHoferDiskLogPull B) domainS (s,1)=
      nativePlaneCoefficient (nativeHoferDiskLogPull B) domainS (s,0) := by
  rw [native_hofer_disk_log_pull_coefficient,native_hofer_disk_log_pull_coefficient,
    (native_hofer_log_polar_columns (s,1)).1,(native_hofer_log_polar_columns (s,0)).1]
  have h : χ (s,1)=χ (s,0) := by simpa using native_hofer_log_polar_periodic s 0
  rw [h]

theorem native_hofer_disk_log_pull_t_coefficient
    (B : PlaneOneCoefficients) (s t : ℝ) :
    nativePlaneCoefficient (nativeHoferDiskLogPull B) domainT (s,t)=
      nativePlaneCoefficient B (nativeHoferCircleVelocity (Real.exp (k*s)) t)
        (nativeHoferCircle (Real.exp (k*s)) t) := by
  rw [native_hofer_disk_log_pull_coefficient,(native_hofer_log_polar_columns (s,t)).2,
    (native_hofer_log_polar_columns (s,t)).1]
  rfl

theorem native_hofer_disk_log_pull_positive_density
    (B : PlaneOneCoefficients) (hB : ContDiff ℝ ∞ B) (z : P) :
    nativeHoferPlaneExteriorDensity (nativeHoferDiskLogPull B) z=
      nativeHoferLogJacobian z*nativeHoferPlaneExteriorDensity B (χ z) := by
  have h :=
    exteriorDerivative_pullback_onOpen χ isOpen_univ
      native_hofer_log_polar_smooth.contMDiff.contMDiffOn B (native_disk_form_smooth B hB) z (mem_univ z)
  have hχ := (native_hofer_log_polar_hasFDerivAt z).hasMFDerivAt.mfderiv
  change (Form.exteriorDerivative (Form.pullback χ B) z) (![domainS,domainT] : Fin 2→P)=
    nativeHoferLogJacobian z*(Form.exteriorDerivative B (χ z)) ![domainS,domainT]
  rw [h,hχ,←native_hofer_log_polar_det]
  change (Form.exteriorDerivative B (χ z))
       (fun i=>nativeHoferLogPolarDerivative z (![domainS,domainT] i)) =
    (nativeHoferLogPolarDerivative z).det*(Form.exteriorDerivative B (χ z)) ![domainS,domainT]
  have he : (fun i=>nativeHoferLogPolarDerivative z (![domainS,domainT] i))=
      ![nativeHoferLogPolarDerivative z domainS,nativeHoferLogPolarDerivative z domainT] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact native_plane_alternating_ordered_columns_det _ _

/-- The signed one-form integral in the positive angular direction
of the actual full circle, using its actual derivative. -/
def nativeHoferCircleOneFormIntegral (B : PlaneOneCoefficients) (r : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, nativePlaneCoefficient B (nativeHoferCircleVelocity r t) (nativeHoferCircle r t)

theorem native_hofer_circle_integrand_joint_continuous
    (B : PlaneOneCoefficients) (hB : Continuous B) :
    Continuous (fun z : P=>nativePlaneCoefficient B (nativeHoferCircleVelocity z.1 z.2)
      (nativeHoferCircle z.1 z.2)) := by
  have hV : Continuous (fun z : P=>(![nativeHoferCircleVelocity z.1 z.2] : Fin 1→P)) := by
    apply continuous_pi
    intro i
    fin_cases i
    exact native_hofer_circle_velocity_continuous
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (hB.comp native_hofer_circle_smooth.continuous).continuousAt.eval hV.continuousAt

theorem native_hofer_circle_one_form_integral_continuous
    (B : PlaneOneCoefficients) (hB : Continuous B) :
    Continuous (nativeHoferCircleOneFormIntegral B) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (native_hofer_circle_integrand_joint_continuous B hB) (0:ℝ) 1

theorem native_hofer_circle_one_form_integral_zero (B : PlaneOneCoefficients) :
    nativeHoferCircleOneFormIntegral B 0=0 := by
  have h0 (p : P) : nativePlaneCoefficient B 0 p=0 := by
    change B p (![0] : Fin 1→P)=0
    have h : (![0] : Fin 1→P)=0 := by
      funext i
      fin_cases i
      rfl
    rw [h]
    exact (B p).toAlternatingMap.map_zero
  simp [nativeHoferCircleOneFormIntegral,native_hofer_circle_velocity_zero,h0]

theorem native_hofer_disk_inner_circle_action_tends_to_zero
    (B : PlaneOneCoefficients) (hB : Continuous B) (s₁ : ℝ) :
    Tendsto (fun n : ℕ=>nativeHoferCircleOneFormIntegral B (Real.exp (k*(s₁-(n:ℝ))))) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun n : ℕ=>s₁-(n:ℝ)) atTop atBot := by
    apply tendsto_atBot.2
    intro d
    have hD : ∀ᶠ n : ℕ in atTop,s₁-d≤(n:ℝ) := hN.eventually (eventually_ge_atTop (s₁-d))
    exact hD.mono (fun n hn=>by linarith)
  have hR : Tendsto (fun n : ℕ=>Real.exp (k*(s₁-(n:ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hS.const_mul_atBot native_hofer_turn_pos)
  have hC := (native_hofer_circle_one_form_integral_continuous B hB).continuousAt.tendsto.comp hR
  rw [native_hofer_circle_one_form_integral_zero B] at hC
  exact hC

#print axioms native_hofer_disk_log_pull_seam
#print axioms native_hofer_disk_log_pull_positive_density
#print axioms native_hofer_disk_inner_circle_action_tends_to_zero
end CannasHarness.Smooth.Ch11HoferNativeDisk
