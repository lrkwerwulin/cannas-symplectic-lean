import CannasHarness.Chapter11HoferNativeBishopWordMonomialProductBound

/-! Actual high-order source monomial in L²: either every jet is
strictly low and uniformly bounded, or its single real high jet
contributes its own square-integral budget. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20400000
set_option synthInstance.maxHeartbeats 1180000
noncomputable section
open Set Filter Metric Function Topology MeasureTheory
open scoped BigOperators ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
theorem native_bishop_CR_local_square_integral_le_const_norm
    (q : P→F) (p : P) (r D : ℝ) (hq : ContinuousOn q (closedBall p r))
    (hD : ∀ z∈closedBall p r,‖q z‖≤D) :
    nativeBishopCRLocalSquareIntegral q p r≤D^2*(∫ _ in ball p r,(1:ℝ) ∂ν) := by
  have hqI := native_bishop_CR_local_square_integrable q p r hq
  have hDI : IntegrableOn (fun _ : P=>D^2) (ball p r) ν :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  refine (setIntegral_mono_on hqI hDI measurableSet_ball (fun z hz=>
    pow_le_pow_left₀ (norm_nonneg _) (hD z (ball_subset_closedBall hz)) 2)).trans_eq ?_
  rw [←integral_const_mul]
  simp only [mul_one]

theorem NativeBishopCRForceTerm.actual_square_integral_of_high_order_profile
    (t : NativeBishopCRForceTerm) (A : F→F→L[ℝ]F) (f : P→F) (p : P) (r R : ℝ)
    (m : ℕ) (hm : 4≤m) (ht : t.profile (m+1)) (hr : r<R)
    (hf : ContDiffOn ℝ ∞ f (ball p R)) (hA : ∀ z∈closedBall p r,ContDiffAt ℝ ∞ A (f z))
    (M C H : ℝ) (hM : 1≤M)
    (hC : ∀ z∈closedBall p r,‖iteratedFDeriv ℝ t.degree A (f z)‖≤C)
    (hLow : ∀ w : NativeBishopCRWord,0<w.length→w.length≤m-2→
      ∀ z∈closedBall p r,‖nativeBishopCRWordJet f w z‖≤M)
    (hEnergy : ∀ w : NativeBishopCRWord,0<w.length→w.length≤m→
      nativeBishopCRLocalSquareIntegral (nativeBishopCRWordJet f w) p r≤H) :
    nativeBishopCRLocalSquareIntegral (t.eval A f) p r≤
      (C*M^(t.degree+1))^2*max H (∫ _ in ball p r,(1:ℝ) ∂ν) := by
  let V := closedBall p r
  let U := fun i=>nativeBishopCRWordJet f (t.allWords i)
  let D := C*M^(t.degree+1)
  have hInc : V⊆ball p R := closedBall_subset_ball hr
  have hEc : ContinuousOn (t.eval A f) V := by
    intro z hz
    have hfs := (hf z (hInc hz)).contDiffAt (isOpen_ball.mem_nhds (hInc hz))
    exact (t.actual_directional_derivative A f z 0 (hA z hz) hfs).1.continuousAt.continuousWithinAt
  have hP := t.profile_separates_high_orders m hm ht
  have hNorm (z : P) (hz : z∈V) : ‖t.eval A f z‖≤C*∏ i,‖U i z‖ :=
    (t.norm_eval_le_actual_product A f z).trans (mul_le_mul_of_nonneg_right (hC z hz)
      (Finset.prod_nonneg (fun i _=>norm_nonneg (U i z))))
  by_cases hHi : ∃ i,m-2<(t.allWords i).length
  · obtain ⟨i,hi⟩ := hHi
    have hOne (j : Fin (t.degree+1)) (hj : j≠i) : (t.allWords j).length≤m-2 :=
      (hP.2 hj.symm).resolve_left (not_le_of_gt hi)
    have hUn : ContinuousOn (U i) V :=
      (native_bishop_CR_word_jet_smooth_on f isOpen_ball hf (t.allWords i)).continuousOn.mono hInc
    have hNorm' (z : P) (hz : z∈V) : ‖t.eval A f z‖≤D*‖U i z‖ := by
      have hc : 0≤C := (norm_nonneg _).trans (hC z hz)
      have hb := native_bishop_CR_product_with_fixed_exception_bound (fun j=>‖U j z‖) i M hM
        (fun j=>norm_nonneg _) (fun j hj=>hLow _ (hP.1 j).1 (hOne j hj) z hz)
      calc
        _≤C*∏ j,‖U j z‖ := hNorm z hz
        _≤C*(M^(Fintype.card (Fin (t.degree+1)))*‖U i z‖) := mul_le_mul_of_nonneg_left hb hc
        _=D*‖U i z‖ := by rw [Fintype.card_fin]; exact (mul_assoc _ _ _).symm
    exact (native_bishop_CR_actual_square_integral_of_norm_compare (t.eval A f) (U i)
      p r D hEc hUn hNorm').trans (mul_le_mul_of_nonneg_left
        ((hEnergy _ (hP.1 i).1 (hP.1 i).2).trans (le_max_left _ _)) (sq_nonneg _))
  · have hLow' (i : Fin (t.degree+1)) : (t.allWords i).length≤m-2 :=
      le_of_not_gt (fun h=>hHi ⟨i,h⟩)
    have hD (z : P) (hz : z∈V) : ‖t.eval A f z‖≤D := by
      have hc : 0≤C := (norm_nonneg _).trans (hC z hz)
      have hProd : (∏ i,‖U i z‖)≤M^(t.degree+1) := by
        have hbc := Finset.prod_le_prod (s:=Finset.univ) (f:=fun i=>‖U i z‖)
          (g:=fun _=>M) (fun _ _=>norm_nonneg _) (fun i _=>hLow _ (hP.1 i).1 (hLow' i) z hz)
        simpa using hbc
      exact (hNorm z hz).trans (mul_le_mul_of_nonneg_left hProd hc)
    exact (native_bishop_CR_local_square_integral_le_const_norm (t.eval A f) p r D hEc hD).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))

#print axioms native_bishop_CR_local_square_integral_le_const_norm
#print axioms NativeBishopCRForceTerm.actual_square_integral_of_high_order_profile
end CannasHarness.Smooth.Ch11HoferNativeBubble
