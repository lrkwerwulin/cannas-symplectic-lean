import CannasHarness.Chapter11HoferNativeBishopSecondForcePointwise
import CannasHarness.Chapter11HoferNativeCRCommonCutoffBudget

/-! The new twice-linearized source has a true integrated L²
estimate on the first plateau. The estimate uses three actual
Hessian column energies, not a uniform higher derivative bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeBishopCRLocalSquareIntegral (q : P→F) (p : P) (r : ℝ) : ℝ :=
  ∫ z in ball p r,‖q z‖^2 ∂ν

def nativeBishopCRSecondForceBudget (r M₁ M₂ G H : ℝ) : ℝ :=
  4*((M₁*G)^2*(3*H)+(2*r)^2*(M₂*G^3)^2)

omit [NormedSpace ℝ F] in
theorem native_bishop_CR_local_square_integrable (q : P→F) (p : P) (r : ℝ)
    (hq : ContinuousOn q (closedBall p r)) :
    Integrable (fun z=>‖q z‖^2) ((ν).restrict (ball p r)) :=
  (hq.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall

theorem native_bishop_CR_one_axis_integral_le_jet_energy
    (q : P→F) (p : P) (r R : ℝ) (hrR : r<R)
    (hq : ContDiffOn ℝ ∞ q (ball p R)) (v : P) (hv : v=domainS ∨ v=domainT) :
    nativeBishopCRLocalSquareIntegral (nativeBishopCRJet q v) p r≤nativeBishopCRTrueInteriorJetEnergy q p r := by
  let μ := (ν).restrict (ball p r)
  have hInt (e : P) : Integrable (fun z=>‖nativeBishopCRJet q e z‖^2) μ :=
    native_bishop_CR_local_square_integrable _ p r
      ((native_bishop_actual_CR_jet_smoothOn isOpen_ball hq e).continuousOn.mono (closedBall_subset_ball hrR))
  change (∫ z,‖nativeBishopCRJet q v z‖^2 ∂μ)≤
    ∫ z,‖nativeBishopCRJet q domainS z‖^2+‖nativeBishopCRJet q domainT z‖^2 ∂μ
  apply integral_mono_ae (hInt v) ((hInt domainS).add (hInt domainT))
  apply ae_of_all
  intro z
  rcases hv with rfl|rfl
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem native_bishop_CR_twice_force_L2_from_actual_hessian
    (A : F→F→L[ℝ]F) (f : P→F) (p e v : P) (r R M₁ M₂ G H : ℝ)
    (hr : 0<r) (hrR : r<R) (hM₁ : 0≤M₁) (hM₂ : 0≤M₂) (he : ‖e‖≤1)
    (hv : v=domainS ∨ v=domainT) (hf : ContDiffOn ℝ ∞ f (ball p R))
    (hF : ContinuousOn (nativeBishopCRTwiceLinearizedForce A f e v) (closedBall p r))
    (hCap : ∀ z∈closedBall p r,‖fderiv ℝ f z‖≤G ∧
      ‖fderiv ℝ A (f z)‖≤M₁ ∧ ‖iteratedFDeriv ℝ 2 A (f z)‖≤M₂)
    (hH : nativeBishopCRTrueInteriorJetEnergy (nativeBishopCRJet f e) p r≤H)
    (hHs : nativeBishopCRTrueInteriorJetEnergy (nativeBishopCRJet f domainS) p r≤H) :
    (Integrable (fun z=>‖nativeBishopCRTwiceLinearizedForce A f e v z‖^2) ((ν).restrict (ball p r))) ∧
    nativeBishopCRLocalSquareIntegral (nativeBishopCRTwiceLinearizedForce A f e v) p r≤
      nativeBishopCRSecondForceBudget r M₁ M₂ G H := by
  let μ := (ν).restrict (ball p r)
  let h₀ := nativeBishopCRSecondJet f e domainS
  let h₁ := nativeBishopCRSecondJet f e v
  let h₂ := nativeBishopCRSecondJet f domainS v
  let F₂ := nativeBishopCRTwiceLinearizedForce A f e v
  let X := fun z=>‖h₀ z‖^2+‖h₁ z‖^2+‖h₂ z‖^2
  let m := (M₁*G)^2
  let c := (M₂*G^3)^2
  have iF : Integrable (fun z=>‖F₂ z‖^2) μ := native_bishop_CR_local_square_integrable _ p r hF
  refine ⟨iF,?_⟩
  have hv' : ‖v‖≤1 := by
    rcases hv with rfl|rfl
    · exact native_bishop_CR_euclidean_axis_norms.1.le
    · exact native_bishop_CR_euclidean_axis_norms.2.le
  have h₀₂ (e v : P) : Integrable (fun z=>‖nativeBishopCRSecondJet f e v z‖^2) μ := by
    have hSmooth := native_bishop_actual_CR_jet_smoothOn isOpen_ball
      (native_bishop_actual_CR_jet_smoothOn isOpen_ball hf e) v
    exact native_bishop_CR_local_square_integrable _ p r (hSmooth.continuousOn.mono (closedBall_subset_ball hrR))
  have i₀ : Integrable (fun z=>‖h₀ z‖^2) μ := h₀₂ e domainS
  have i₁ : Integrable (fun z=>‖h₁ z‖^2) μ := h₀₂ e v
  have i₂ : Integrable (fun z=>‖h₂ z‖^2) μ := h₀₂ domainS v
  have iX : Integrable X μ := (i₀.add i₁).add i₂
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=r)).ne
  have iC : Integrable (fun _:P=>c) μ := integrable_const _
  have hE (d w : P) (hw : w=domainS ∨ w=domainT)
      (hd : nativeBishopCRTrueInteriorJetEnergy (nativeBishopCRJet f d) p r≤H) :
      (∫ z,‖nativeBishopCRSecondJet f d w z‖^2 ∂μ)≤H :=
    (native_bishop_CR_one_axis_integral_le_jet_energy _ p r R hrR
      (native_bishop_actual_CR_jet_smoothOn isOpen_ball hf d) w hw).trans hd
  have hX : (∫ z,X z ∂μ)≤3*H := by
    change (∫ z,‖h₀ z‖^2+‖h₁ z‖^2+‖h₂ z‖^2 ∂μ)≤_
    have i₀₁ : Integrable (fun z=>‖h₀ z‖^2+‖h₁ z‖^2) μ := i₀.add i₁
    rw [integral_add i₀₁ i₂,integral_add i₀ i₁]
    linarith only [hE e domainS (Or.inl rfl) hH,hE e v hv hH,hE domainS v hv hHs]
  have hMono : (∫ z,‖F₂ z‖^2 ∂μ)≤∫ z,4*(m*X z+c) ∂μ := by
    apply integral_mono_ae iF (((iX.const_mul m).add iC).const_mul 4)
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=r))] with z hz
    obtain ⟨hg,h₁A,h₂A⟩ := hCap z (ball_subset_closedBall hz)
    exact native_bishop_CR_twice_force_actual_square_bound A f e v z M₁ M₂ G hM₁ hM₂ he hv' hg h₁A h₂A
  have hμ : μ.real univ=(2*r)^2 := by
    simpa [μ,measureReal_def] using native_hofer_CR_shared_ball_volume_square p r hr.le
  rw [integral_const_mul,integral_add (iX.const_mul m) iC,integral_const_mul,integral_const,smul_eq_mul,hμ] at hMono
  change (∫ z,‖F₂ z‖^2 ∂μ)≤4*(m*(3*H)+(2*r)^2*c)
  exact hMono.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hX (sq_nonneg _)) le_rfl) (by norm_num))

#print axioms native_bishop_CR_one_axis_integral_le_jet_energy
#print axioms native_bishop_CR_twice_force_L2_from_actual_hessian
end CannasHarness.Smooth.Ch11HoferNativeBubble
