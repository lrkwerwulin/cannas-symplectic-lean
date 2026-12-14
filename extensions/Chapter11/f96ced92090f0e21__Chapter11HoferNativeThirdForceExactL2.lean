import CannasHarness.Chapter11HoferNativeThirdForceProductL2

/-! Literal L² cap for the true finite sum, along the actual same
coefficient and smooth row. The genuinely quadratic Hessian terms
use their checked L² integral bound, not a pointwise Hessian cap. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20500000
set_option synthInstance.maxHeartbeats 1220000
set_option synthInstance.maxSize 768
noncomputable section
open Set Filter Function Metric Manifold MeasureTheory Topology
open scoped BigOperators ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "L₁" => F→L[ℝ]F
local notation "L₂" => F→L[ℝ]L₁
local notation "L₃" => F→L[ℝ]L₂
local notation "L₄" => F→L[ℝ]L₃
local instance exactL2NormOne : NormedAddCommGroup L₁ := ContinuousLinearMap.toNormedAddCommGroup
local instance exactL2SpaceOne : NormedSpace ℝ L₁ := inferInstance
local instance exactL2NormTwo : NormedAddCommGroup L₂ := ContinuousLinearMap.toNormedAddCommGroup
local instance exactL2SpaceTwo : NormedSpace ℝ L₂ := inferInstance
local instance exactL2NormThree : NormedAddCommGroup L₃ := ContinuousLinearMap.toNormedAddCommGroup
local instance exactL2SpaceThree : NormedSpace ℝ L₃ := inferInstance
local instance exactL2NormFour : NormedAddCommGroup L₄ := ContinuousLinearMap.toNormedAddCommGroup

def nativeBishopCRThirdForceL2Budget (p : P) (r M₁ M₂ M₃ G H₂ H₃ H₂₂ : ℝ) : ℝ :=
  14*(4*((M₁*G)^2*H₃)+3*H₂₂+6*((M₂*G^2)^2*H₂)+
    (M₃*G^4)^2*(∫ _ in ball p r,(1:ℝ) ∂ν))

theorem native_bishop_CR_actual_third_force_L2_of_jet_budgets
    (A : F→L₁) (f : P→F) (p : P) (r R M₁ M₂ M₃ G H₂ H₃ H₂₂ : ℝ)
    (hr : r<R) (hf : ContDiffOn ℝ ∞ f (ball p R))
    (hA : ∀ z∈closedBall p r,ContDiffAt ℝ ∞ A (f z))
    (hCap : ∀ z∈closedBall p r,‖fderiv ℝ f z‖≤G ∧ ‖fderiv ℝ A (f z)‖≤M₁ ∧
      ‖fderiv ℝ (fderiv ℝ A) (f z)‖≤M₂ ∧ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ A)) (f z)‖≤M₃)
    (hH₂ : ∀ e v : P,‖e‖≤1→(v=domainS ∨ v=domainT)→
      nativeBishopCRLocalSquareIntegral (nativeBishopCRSecondJet f e v) p r≤H₂)
    (hH₃ : ∀ e v w : P,‖e‖≤1→(v=domainS ∨ v=domainT)→(w=domainS ∨ w=domainT)→
      nativeBishopCRLocalSquareIntegral (nativeBishopCRThirdJet f e v w) p r≤H₃)
    (hH₂₂ : ∀ e v e' v' : P,‖e‖≤1→(v=domainS ∨ v=domainT)→‖e'‖≤1→
      (v'=domainS ∨ v'=domainT)→ nativeBishopCRLocalSquareIntegral
        (fun z=>fderiv ℝ A (f z) (nativeBishopCRSecondJet f e v z)
          (nativeBishopCRSecondJet f e' v' z)) p r≤H₂₂)
    (e v w : P) (he : ‖e‖≤1) (hv : v=domainS ∨ v=domainT) (hw : w=domainS ∨ w=domainT) :
    let F₃ := nativeBishopCRThriceLinearizedForce A f e v w
    Integrable (fun z=>‖F₃ z‖^2) (Measure.restrict ν (ball p r)) ∧
      nativeBishopCRLocalSquareIntegral F₃ p r≤nativeBishopCRThirdForceL2Budget p r M₁ M₂ M₃ G H₂ H₃ H₂₂ := by
  intro F₃
  let V := closedBall p r
  let B : P→L₂ := fderiv ℝ A∘f
  let C : P→L₃ := fderiv ℝ (fderiv ℝ A)∘f
  let D : P→L₄ := fderiv ℝ (fderiv ℝ (fderiv ℝ A))∘f
  let Q := fun d=>nativeBishopCRJet f d
  let H := fun d b=>nativeBishopCRSecondJet f d b
  let T := fun d b c=>nativeBishopCRThirdJet f d b c
  let q := fun (i : Fin 14) z=>nativeBishopCRThirdForceSummands A f e v w z i
  let U₁ := (M₁*G)^2*H₃
  let U₂ := (M₂*G^2)^2*H₂
  let U₃ := (M₃*G^4)^2*(∫ _ in ball p r,(1:ℝ) ∂ν)
  have hIn : V⊆ball p R := closedBall_subset_ball hr
  have hfc (z : P) (hz : z∈V) : ContinuousAt f z :=
    (hf.continuousOn z (hIn hz)).continuousAt (isOpen_ball.mem_nhds (hIn hz))
  have hBc : ContinuousOn B V := fun z hz=>
    (((native_bishop_CR_nested_operator_derivatives_continuousAt A (f z) (hA z hz)).1).comp
      (hfc z hz)).continuousWithinAt
  have hCc : ContinuousOn C V := fun z hz=>
    (((native_bishop_CR_nested_operator_derivatives_continuousAt A (f z) (hA z hz)).2.1).comp
      (hfc z hz)).continuousWithinAt
  have hDc : ContinuousOn D V := fun z hz=>
    (((native_bishop_CR_nested_operator_derivatives_continuousAt A (f z) (hA z hz)).2.2).comp
      (hfc z hz)).continuousWithinAt
  have hQs (d : P) : ContDiffOn ℝ ∞ (Q d) (ball p R) :=
    native_bishop_actual_CR_jet_smoothOn isOpen_ball hf d
  have hHs (d b : P) : ContDiffOn ℝ ∞ (H d b) (ball p R) :=
    native_bishop_actual_CR_jet_smoothOn isOpen_ball (hQs d) b
  have hQc (d : P) : ContinuousOn (Q d) V := (hQs d).continuousOn.mono hIn
  have hHc (d b : P) : ContinuousOn (H d b) V := (hHs d b).continuousOn.mono hIn
  have hTc (d b c : P) : ContinuousOn (T d b c) V :=
    (native_bishop_actual_CR_jet_smoothOn isOpen_ball (hHs d b) c).continuousOn.mono hIn
  have hs : ‖domainS‖≤1 := native_bishop_CR_euclidean_axis_norms.1.le
  have hv₁ : ‖v‖≤1 := by rcases hv with rfl|rfl; exact hs; exact native_bishop_CR_euclidean_axis_norms.2.le
  have hw₁ : ‖w‖≤1 := by rcases hw with rfl|rfl; exact hs; exact native_bishop_CR_euclidean_axis_norms.2.le
  have hGq (d : P) (hd : ‖d‖≤1) (z : P) (hz : z∈V) : ‖Q d z‖≤G := by
    change ‖fderiv ℝ f z d‖≤G
    exact ((fderiv ℝ f z).le_opNorm_of_le hd).trans (by simpa only [mul_one] using (hCap z hz).1)
  have hC₂ (u b : P→F) (hu : ContinuousOn u V) (hb : ContinuousOn b V) :
      ContinuousOn (fun z=>B z (u z) (b z)) V := (hBc.clm_apply hu).clm_apply hb
  have hC₃ (u b c : P→F) (hu : ContinuousOn u V) (hb : ContinuousOn b V)
      (hc : ContinuousOn c V) : ContinuousOn (fun z=>C z (u z) (b z) (c z)) V :=
    ((hCc.clm_apply hu).clm_apply hb).clm_apply hc
  have hIc (i : Fin 14) : ContinuousOn (q i) V := by
    fin_cases i
    · exact hC₂ _ _ (hQc w) (hTc e v domainS)
    · exact hC₂ _ _ (hQc v) (hTc e domainS w)
    · exact hC₂ _ _ (hTc e v w) (hQc domainS)
    · exact hC₂ _ _ (hQc e) (hTc domainS v w)
    · exact hC₂ _ _ (hHc v w) (hHc e domainS)
    · exact hC₂ _ _ (hHc e v) (hHc domainS w)
    · exact hC₂ _ _ (hHc e w) (hHc domainS v)
    · exact hC₃ _ _ _ (hQc w) (hQc v) (hHc e domainS)
    · exact hC₃ _ _ _ (hHc v w) (hQc e) (hQc domainS)
    · exact hC₃ _ _ _ (hQc v) (hHc e w) (hQc domainS)
    · exact hC₃ _ _ _ (hQc v) (hQc e) (hHc domainS w)
    · exact hC₃ _ _ _ (hQc w) (hHc e v) (hQc domainS)
    · exact hC₃ _ _ _ (hQc w) (hQc e) (hHc domainS v)
    · exact (((hDc.clm_apply (hQc w)).clm_apply (hQc v)).clm_apply (hQc e)).clm_apply (hQc domainS)
  have hI₁ (d a b c : P) (hd : ‖d‖≤1) (ha : ‖a‖≤1)
      (hb : b=domainS ∨ b=domainT) (hc : c=domainS ∨ c=domainT) :=
    native_bishop_CR_actual_two_slot_L2_mixed B (Q d) (T a b c) p r M₁ G H₃ hBc
      (hQc d) (hTc a b c) (fun z hz=>(hCap z hz).2.1) (hGq d hd) (hH₃ a b c ha hb hc)
  have hI₂ (d d' a b : P) (hd : ‖d‖≤1) (hd' : ‖d'‖≤1) (ha : ‖a‖≤1)
      (hb : b=domainS ∨ b=domainT) :=
    native_bishop_CR_actual_three_slot_L2_mixed C (Q d) (Q d') (H a b) p r M₂ G H₂ hCc
      (hQc d) (hQc d') (hHc a b) (fun z hz=>(hCap z hz).2.2.1)
      (fun z hz=>⟨hGq d hd z hz,hGq d' hd' z hz⟩) (hH₂ a b ha hb)
  have hI₃ := native_bishop_CR_actual_four_slot_L2_bounded D (Q w) (Q v) (Q e) (Q domainS)
    p r M₃ G hDc (hQc w) (hQc v) (hQc e) (hQc domainS) (fun z hz=>(hCap z hz).2.2.2)
    (fun z hz=>⟨hGq w hw₁ z hz,hGq v hv₁ z hz,hGq e he z hz,hGq domainS hs z hz⟩)
  have hIs (i : Fin 14) : nativeBishopCRLocalSquareIntegral (q i) p r≤
      nativeBishopCRThirdForceTermCaps U₁ H₂₂ U₂ U₃ i := by
    fin_cases i
    · exact (hI₁ w e v domainS hw₁ he hv (Or.inl rfl)).1
    · exact (hI₁ v e domainS w hv₁ he (Or.inl rfl) hw).1
    · exact (hI₁ domainS e v w hs he hv hw).2
    · exact (hI₁ e domainS v w he hs hv hw).1
    · exact hH₂₂ v w e domainS hv₁ hw he (Or.inl rfl)
    · exact hH₂₂ e v domainS w he hv hs hw
    · exact hH₂₂ e w domainS v he hw hs hv
    · exact (hI₂ w v e domainS hw₁ hv₁ he (Or.inl rfl)).1
    · exact (hI₂ e domainS v w he hs hv₁ hw).2.2
    · exact (hI₂ v domainS e w hv₁ hs he hw).2.1
    · exact (hI₂ v e domainS w hv₁ he hs hw).1
    · exact (hI₂ w domainS e v hw₁ hs he hv).2.1
    · exact (hI₂ w e domainS v hw₁ he hs hv).1
    · exact hI₃
  have hBnd := native_bishop_CR_actual_finite_sum_square_integral_budget q p r
    (nativeBishopCRThirdForceTermCaps U₁ H₂₂ U₂ U₃) hIc hIs
  have hEq : F₃=fun z=>∑ i,q i z := funext (native_bishop_CR_actual_third_force_eq_sum A f e v w)
  rw [hEq]
  refine ⟨hBnd.1,?_⟩
  exact hBnd.2.trans_eq (by
    rw [native_bishop_CR_third_force_term_caps_sum,Fintype.card_fin]
    rfl)

#print axioms native_bishop_CR_actual_third_force_L2_of_jet_budgets
end CannasHarness.Smooth.Ch11HoferNativeBubble
