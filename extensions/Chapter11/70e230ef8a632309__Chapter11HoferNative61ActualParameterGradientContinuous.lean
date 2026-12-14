import CannasHarness.Chapter11HoferNative61ActualLiftedGradientContinuous
import CannasHarness.Chapter11HoferNative61ActualInteriorCoercivity

/-! Genuine joint continuity of the same lifted gradient after
the actual standard disk maps on a fixed closed parameter window,
including all original boundary source points. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
noncomputable section
open Set Complex Function Manifold Bundle Metric
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "K" => nativeHoferRoundClosedDisk 1
local notation "IP" => 𝓘(ℝ,P)
local notation "PE" => (ℂ × ℂ)
local notation "X" => ((ℂ × ℂ)×P)
local notation "CE" => Complex.equivRealProdCLM

def nativeHofer61CompactParameterWindow (r : ℝ) : Set PE :=
  {p | ‖p.1‖≤r ∧ ‖p.2‖=1}

theorem native_hofer_61_actual_parameter_window_compact (r : ℝ) :
    IsCompact (nativeHofer61CompactParameterWindow r) := by
  have h : nativeHofer61CompactParameterWindow r=
      Metric.closedBall (0:ℂ) r ×ˢ Metric.sphere (0:ℂ) 1 := by
    ext p
    change (‖p.1‖≤r ∧ ‖p.2‖=1)↔
      p.1∈Metric.closedBall (0:ℂ) r ∧ p.2∈Metric.sphere (0:ℂ) 1
    simp only [Metric.mem_closedBall,Metric.mem_sphere,dist_zero_right]
  rw [h]
  exact (isCompact_closedBall _ _).prod (isCompact_sphere _ _)

private theorem native61_closed_iff (z : P) :
    z∈K↔‖Complex.equivRealProdCLM.symm z‖≤1 := by
  change nativeHoferRadiusSq z≤(1:ℝ)^2↔_
  rw [native_round_radius_sq_of_prod]
  exact sq_le_sq₀ (norm_nonneg _) zero_le_one

theorem native_hofer_61_actual_cartesian_general_closed_mobius_derivative
    {b phase : ℂ} (hb : ‖b‖<1) {z : P} (hz : z∈K) :
    HasFDerivAt (nativeHofer61CartesianMobius b phase)
      (nativeCayleyProdMultiplier (nativeHofer61CartesianMobiusMultiplier b phase z)) z := by
  have hN := native_hofer_61_true_disk_denom_nonzero hb ((native61_closed_iff z).mp hz)
  have hD := (native_hofer_61_standard_mobius_complex_actual_derivative b phase
    (Complex.equivRealProdCLM.symm z) hN).hasFDerivAt.restrictScalars ℝ
  exact Complex.equivRealProdCLM.toContinuousLinearMap.hasFDerivAt.comp z
    (hD.comp z Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt)

theorem native_hofer_61_true_parameter_window_mobius_carries_original_closed_disk_into_itself
    {r : ℝ} (hr : r<1) :
    MapsTo (fun x : X=>nativeHofer61CartesianMobius x.1.1 x.1.2 x.2)
      (nativeHofer61CompactParameterWindow r ×ˢ K) K := by
  intro x hx
  have hC : ‖x.1.1‖≤r ∧ ‖x.1.2‖=1 := hx.1
  have hz := (native61_closed_iff x.2).mp hx.2
  apply (native61_closed_iff _).mpr
  change ‖Complex.equivRealProdCLM.symm (CE
    (nativeHofer61StandardMobius x.1.1 x.1.2 (Complex.equivRealProdCLM.symm x.2)))‖≤1
  rw [Complex.equivRealProdCLM.symm_apply_apply]
  exact (native_hofer_61_standard_mobius_true_disk_radial_conditions (hC.1.trans_lt hr) hC.2 hz).1.1

theorem native_hofer_61_actual_parameter_window_mobius_and_multiplier_joint_continuity
    {r : ℝ} (hr : r<1) :
    let U := nativeHofer61CompactParameterWindow r ×ˢ K
    ContinuousOn (fun x : X=>nativeHofer61CartesianMobius x.1.1 x.1.2 x.2) U ∧
      ContinuousOn (fun x : X=>nativeHofer61CartesianMobiusMultiplier x.1.1 x.1.2 x.2) U := by
  let U := nativeHofer61CompactParameterWindow r ×ˢ K
  let b : X→ℂ := fun x=>x.1.1
  let phase : X→ℂ := fun x=>x.1.2
  let w : X→ℂ := fun x=>Complex.equivRealProdCLM.symm x.2
  have hb : Continuous b := continuous_fst.comp continuous_fst
  have hP : Continuous phase := continuous_snd.comp continuous_fst
  have hw : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp continuous_snd
  have hN : Continuous (fun x : X=>nativeHofer61DiskDen (b x) (w x)) :=
    continuous_const.sub (hb.star.mul hw)
  have hNz (x : X) (hx : x∈U) : nativeHofer61DiskDen (b x) (w x)≠0 := by
    have hB : ‖b x‖≤r := hx.1.1
    exact native_hofer_61_true_disk_denom_nonzero (hB.trans_lt hr) ((native61_closed_iff x.2).mp hx.2)
  have hR : Continuous (fun x : X=>(nativeHofer61CenterGap (b x):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub (hb.norm.pow 2))
  refine ⟨?_,?_⟩
  · exact Complex.equivRealProdCLM.continuous.comp_continuousOn
      (hP.continuousOn.mul ((hw.sub hb).continuousOn.div hN.continuousOn hNz))
  · exact hP.continuousOn.mul (hR.continuousOn.div (hN.pow 2).continuousOn
      (fun x hx=>pow_ne_zero 2 (hNz x hx)))

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

def nativeHofer61ActualParametricLiftedGradient
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (u : P→M) (a : P→ℝ) (p : PE) (z : P) : ℝ :=
  let φ := nativeHofer61CartesianMobius p.1 p.2
  nativeHofer61ActualLiftedGradient α R J (u∘φ) (a∘φ) z

theorem native_hofer_61_true_parametric_gradient_exact_factorization_on_closed_disk
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (u : P→M) (a : P→ℝ) {W : Set P} (hW : IsOpen W) (hWK : K⊆W)
    (hu : ContMDiffOn IP IE ∞ u W) (ha : ContDiffOn ℝ ∞ a W)
    {r : ℝ} (hr : r<1) {p : PE} (hp : p∈nativeHofer61CompactParameterWindow r)
    {z : P} (hz : z∈K) :
    nativeHofer61ActualParametricLiftedGradient α R J u a p z=
      ‖nativeHofer61CartesianMobiusMultiplier p.1 p.2 z‖*
        nativeHofer61ActualLiftedGradient α R J u a (nativeHofer61CartesianMobius p.1 p.2 z) := by
  let φ := nativeHofer61CartesianMobius p.1 p.2
  have hB : ‖p.1‖≤r := hp.1
  have hQ : φ z∈W := hWK (native_hofer_61_true_parameter_window_mobius_carries_original_closed_disk_into_itself hr
    (show (p,z)∈nativeHofer61CompactParameterWindow r ×ˢ K from ⟨hp,hz⟩))
  have hU := ((hu _ hQ).contMDiffAt (hW.mem_nhds hQ)).mdifferentiableAt (by simp)
  have hA := ((ha _ hQ).contDiffAt (hW.mem_nhds hQ)).differentiableAt (by simp)
  exact native_hofer_61_same_lifted_gradient_scales_exactly α R J u a φ rfl
    (native_hofer_61_actual_cartesian_general_closed_mobius_derivative (hB.trans_lt hr) hz) hU hA

theorem native_hofer_61_true_parametric_lifted_gradient_joint_continuous
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (J : M→E→L[ℝ]E) (hJ : Continuous fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB))
    (u : P→M) (a : P→ℝ) {W : Set P} (hW : IsOpen W) (hWK : K⊆W)
    (hu : ContMDiffOn IP IE ∞ u W) (ha : ContDiffOn ℝ ∞ a W) {r : ℝ} (hr : r<1) :
    ContinuousOn (fun x : X=>nativeHofer61ActualParametricLiftedGradient α R J u a x.1 x.2)
      (nativeHofer61CompactParameterWindow r ×ˢ K) := by
  obtain ⟨hC,hD⟩ := native_hofer_61_actual_parameter_window_mobius_and_multiplier_joint_continuity hr
  have hG := native_hofer_61_actual_lifted_gradient_continuousOn α hα R J hJ u a hW hu ha
  have hMap := native_hofer_61_true_parameter_window_mobius_carries_original_closed_disk_into_itself hr
  have hComp := hG.comp hC (fun _ hx=>hWK (hMap hx))
  refine (hD.norm.mul hComp).congr ?_
  intro x hx
  exact native_hofer_61_true_parametric_gradient_exact_factorization_on_closed_disk α R J u a hW hWK hu ha hr hx.1 hx.2

#print axioms native_hofer_61_actual_parameter_window_compact
#print axioms native_hofer_61_actual_cartesian_general_closed_mobius_derivative
#print axioms native_hofer_61_actual_parameter_window_mobius_and_multiplier_joint_continuity
#print axioms native_hofer_61_true_parametric_gradient_exact_factorization_on_closed_disk
#print axioms native_hofer_61_true_parametric_lifted_gradient_joint_continuous
end CannasHarness.Smooth.Ch11HoferNativeBubble
