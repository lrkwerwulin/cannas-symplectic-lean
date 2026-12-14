import CannasHarness.Chapter11HoferNativeFourthActualCutoffL4

/-! The integral fourth-power bound for a genuine real coordinate
of a vector jet on the same source ball. Both value and directional
square integrals are those of the original uncut vector jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1210000
noncomputable section
open Set Filter Function Metric Manifold MeasureTheory Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem native_bishop_scalar_component_value_square_bound (ℓ : F→L[ℝ]ℝ) (w : F) :
    (ℓ w)^2≤‖ℓ‖^2*‖w‖^2 := by
  calc
    _=‖ℓ w‖^2 := (sq_abs _).symm
    _≤(‖ℓ‖*‖w‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (ℓ.le_opNorm w) 2
    _=_ := mul_pow _ _ _

theorem native_bishop_actual_scalar_component_L4_of_original_jet_energy
    (q : P→F) (ℓ : F→L[ℝ]ℝ) (χ : P→ℝ) (p : P) (r b R D H T : ℝ)
    (hrb : r<b) (hbR : b<R) (hCut : NativeBishopCRInteriorSmoothCut p r b χ D)
    (hq : ContDiffOn ℝ ∞ q (ball p R))
    (hH : nativeBishopCRLocalSquareIntegral q p b≤H)
    (hT : nativeBishopCRTrueInteriorJetEnergy q p b≤T) :
    (∫ z in ball p r,(ℓ (q z))^4 ∂ν)≤(‖ℓ‖^2*((1+2*D^2)*H+2*T))^2 := by
  let h := fun z=>ℓ (q z)
  let C : ℝ := 1+2*D^2
  let A : P→ℝ := fun z=>‖q z‖^2
  let B : P→ℝ := fun z=>‖fderiv ℝ q z domainS‖^2+‖fderiv ℝ q z domainT‖^2
  let F₁ : P→ℝ := fun z=>C*(h z)^2+
    2*((fderiv ℝ h z domainS)^2+(fderiv ℝ h z domainT)^2)
  have hh : ContDiffOn ℝ ∞ h (ball p R) := ℓ.contDiff.comp_contDiffOn hq
  have hL4 : (∫ z in ball p r,(h z)^4 ∂ν)≤(∫ z in ball p b,F₁ z ∂ν)^2 :=
    native_bishop_actual_scalar_cutoff_local_L4_bound h χ p r b R D hrb hbR hCut hh
  have hBoom : closedBall p b⊆ball p R := closedBall_subset_ball hbR
  have hDer (z : P) (hz : z∈closedBall p b) (e : P) :
      fderiv ℝ h z e=ℓ (fderiv ℝ q z e) := by
    have hQz := ((hq z (hBoom hz)).contDiffAt (isOpen_ball.mem_nhds (hBoom hz))).differentiableAt (by simp)
    exact congrArg (fun L : P→L[ℝ]ℝ=>L e) (ℓ.hasFDerivAt.comp z hQz.hasFDerivAt).fderiv
  have hbcont (e : P) : ContinuousOn (fun z=>fderiv ℝ q z e) (closedBall p b) := by
    intro z hz
    have hz' := hBoom hz
    have hQz := ((hq z hz').contDiffAt (isOpen_ball.mem_nhds hz')).continuousAt_fderiv (by simp)
    exact (hQz.clm_apply continuousAt_const).continuousWithinAt
  have hA : ContinuousOn A (closedBall p b) := ((hq.continuousOn.mono hBoom).norm).pow 2
  have hB : ContinuousOn B (closedBall p b) :=
    ((hbcont domainS).norm.pow 2).add ((hbcont domainT).norm.pow 2)
  have hbcontH (e : P) : ContinuousOn (fun z=>fderiv ℝ h z e) (closedBall p b) :=
    (ℓ.continuous.comp_continuousOn (hbcont e)).congr (fun z hz=>hDer z hz e)
  have hF : ContinuousOn F₁ (closedBall p b) :=
    (((hh.continuousOn.mono hBoom).pow 2).const_mul C).add
      ((((hbcontH domainS).pow 2).add ((hbcontH domainT).pow 2)).const_mul 2)
  have hAI : IntegrableOn A (ball p b) ν :=
    (hA.integrableOn_compact (isCompact_closedBall p b)).mono_set ball_subset_closedBall
  have hBI : IntegrableOn B (ball p b) ν :=
    (hB.integrableOn_compact (isCompact_closedBall p b)).mono_set ball_subset_closedBall
  have hFI : IntegrableOn F₁ (ball p b) ν :=
    (hF.integrableOn_compact (isCompact_closedBall p b)).mono_set ball_subset_closedBall
  have hC : 0≤C := by dsimp [C]; positivity
  have hDom (z : P) (hz : z∈ball p b) : F₁ z≤‖ℓ‖^2*(C*A z+2*B z) := by
    have hzC := ball_subset_closedBall hz
    have hVal : (h z)^2≤‖ℓ‖^2*A z :=
      native_bishop_scalar_component_value_square_bound ℓ (q z)
    have hD2 (e : P) : (fderiv ℝ h z e)^2≤‖ℓ‖^2*‖fderiv ℝ q z e‖^2 := by
      rw [hDer z hzC e]
      exact native_bishop_scalar_component_value_square_bound ℓ _
    change C*(h z)^2+2*((fderiv ℝ h z domainS)^2+(fderiv ℝ h z domainT)^2)≤_
    exact (add_le_add (mul_le_mul_of_nonneg_left hVal hC)
      (mul_le_mul_of_nonneg_left (add_le_add (hD2 domainS) (hD2 domainT)) (by norm_num))).trans_eq
        (by dsimp [B]; ring)
  have hNorm : (∫ z in ball p b,F₁ z ∂ν)≤‖ℓ‖^2*(C*H+2*T) := by
    refine (setIntegral_mono_on hFI (((hAI.const_mul C).add (hBI.const_mul 2)).const_mul _)
      measurableSet_ball hDom).trans ?_
    rw [integral_const_mul]
    change ‖ℓ‖^2*(∫ z in ball p b,C*A z+2*B z ∂ν)≤_
    rw [integral_add (hAI.const_mul C) (hBI.const_mul 2),integral_const_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hH hC)
        (mul_le_mul_of_nonneg_left hT (by norm_num))) (sq_nonneg _)
  have h0 : 0≤∫ z in ball p b,F₁ z ∂ν :=
    setIntegral_nonneg measurableSet_ball (fun z _=>by dsimp [F₁,C]; positivity)
  exact hL4.trans (pow_le_pow_left₀ h0 hNorm 2)

#print axioms native_bishop_scalar_component_value_square_bound
#print axioms native_bishop_actual_scalar_component_L4_of_original_jet_energy
end CannasHarness.Smooth.Ch11HoferNativeBubble
