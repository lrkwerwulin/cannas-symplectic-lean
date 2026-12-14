import CannasHarness.Chapter11HoferNativeBishopWordMonomialL2
import CannasHarness.Chapter11HoferNativeBishopWordSourceCountBound
import CannasHarness.Chapter11HoferNativeBishopActualAllOrderSignedRows

/-! True common source bound for every ordered word of a fixed
higher order. The highest jet is used only in L²; lower jets and
the iterated original coefficient derivatives use genuine caps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20400000
set_option synthInstance.maxHeartbeats 1190000
noncomputable section
open Set Filter Metric Function Topology MeasureTheory
open scoped BigOperators ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem native_bishop_CR_actual_compact_coefficient_order_cap (A : F→F→L[ℝ]F)
    (K : Set F) (hK : IsCompact K) (hA : ∀ y∈K,ContDiffAt ℝ ∞ A y) (m : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ k≤m,∀ y∈K,‖iteratedFDeriv ℝ k A y‖≤C := by
  have hOne (k : ℕ) : ∃ C : ℝ,0≤C ∧ ∀ y∈K,‖iteratedFDeriv ℝ k A y‖≤C := by
    have hD : ContinuousOn (iteratedFDeriv ℝ k A) K := by
      intro y hy
      exact ((hA y hy).continuousAt_iteratedFDeriv
        (WithTop.coe_le_coe.mpr (show (k:ℕ∞)≤⊤ from le_top))).continuousWithinAt
    obtain ⟨b,hb⟩ := hK.bddAbove_image hD.norm
    exact ⟨max 0 b,le_max_left _ _,fun y hy=>(hb (mem_image_of_mem _ hy)).trans (le_max_right _ _)⟩
  induction m with
  | zero =>
    obtain ⟨C,hC,hBound⟩ := hOne 0
    refine ⟨C,hC,?_⟩
    intro k hk
    have he : k=0 := by omega
    subst k
    exact hBound
  | succ m hm =>
    obtain ⟨C,hC,hb⟩ := hm
    obtain ⟨D,_,hd⟩ := hOne (m+1)
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    intro k hk y hy
    by_cases h : k≤m
    · exact (hb k h y hy).trans (le_max_left _ _)
    · have he : k=m+1 := by omega
      subst k
      exact (hd y hy).trans (le_max_right _ _)

def nativeBishopCRAllWordSourceBudget (p : P) (r : ℝ) (m : ℕ) (C M H : ℝ) : ℝ :=
  (nativeBishopCRSourceCount m : ℝ)^2*((C*M^(m+1))^2*max H (∫ _ in ball p r,(1:ℝ) ∂ν))

theorem native_bishop_CR_actual_all_word_force_L2
    (A : F→F→L[ℝ]F) (f : P→F) (p : P) (r R : ℝ)
    (m : ℕ) (hm : 4≤m) (hr : r<R)
    (hf : ContDiffOn ℝ ∞ f (ball p R)) (hA : ∀ z∈closedBall p r,ContDiffAt ℝ ∞ A (f z))
    (C M H : ℝ) (hC₀ : 0≤C) (hM : 1≤M) (hH : 0≤H)
    (hC : ∀ k≤m,∀ z∈closedBall p r,‖iteratedFDeriv ℝ k A (f z)‖≤C)
    (hLow : ∀ w : NativeBishopCRWord,0<w.length→w.length≤m-2→
      ∀ z∈closedBall p r,‖nativeBishopCRWordJet f w z‖≤M)
    (hEnergy : ∀ w : NativeBishopCRWord,0<w.length→w.length≤m→
      nativeBishopCRLocalSquareIntegral (nativeBishopCRWordJet f w) p r≤H)
    (w : NativeBishopCRWord) (hw : w.length=m) :
    Integrable (fun z=>‖nativeBishopCRWordForce A f w z‖^2) (Measure.restrict ν (ball p r)) ∧
    nativeBishopCRLocalSquareIntegral (nativeBishopCRWordForce A f w) p r≤
      nativeBishopCRAllWordSourceBudget p r m C M H := by
  let l := nativeBishopCRWordForceTerms w
  let D := (C*M^(m+1))^2*max H (∫ _ in ball p r,(1:ℝ) ∂ν)
  let Q := fun (i : Fin l.length) z=> (l[i]).eval A f z
  have hPosM : 0≤M := zero_le_one.trans hM
  have hPosD : 0≤D := mul_nonneg (sq_nonneg _) (hH.trans (le_max_left _ _))
  have hInc : closedBall p r⊆ball p R := closedBall_subset_ball hr
  have hCq (i : Fin l.length) : ContinuousOn (Q i) (closedBall p r) := by
    intro z hz
    have hb := (hf z (hInc hz)).contDiffAt (isOpen_ball.mem_nhds (hInc hz))
    exact ((l[i]).actual_directional_derivative A f z 0 (hA z hz) hb).1.continuousAt.continuousWithinAt
  have hI (i : Fin l.length) : nativeBishopCRLocalSquareIntegral (Q i) p r≤D := by
    let t := l[i]
    have ht : t∈l := List.getElem_mem _
    have hP : t.profile (m+1) := hw ▸ native_bishop_CR_word_force_term_profile w ht
    have hde := t.degree_succ_le_of_profile _ hP
    have hL := t.actual_square_integral_of_high_order_profile A f p r R m hm hP hr hf hA M C H hM
      (hC t.degree (by omega)) hLow hEnergy
    have hPw : (C*M^(t.degree+1))^2≤(C*M^(m+1))^2 :=
      pow_le_pow_left₀ (mul_nonneg hC₀ (pow_nonneg hPosM _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hde) hC₀) 2
    exact hL.trans (mul_le_mul_of_nonneg_right hPw (hH.trans (le_max_left _ _)))
  have hsum := native_bishop_CR_actual_finite_sum_square_integral_budget Q p r (fun _=>D) hCq hI
  have hEq : nativeBishopCRWordForce A f w=fun z=>∑ i,Q i z := by
    funext z
    change (l.map (fun t=>t.eval A f z)).sum=_
    have hl : List.ofFn (fun i : Fin l.length=>l[i])=l := List.ofFn_getElem
    calc
      (l.map (fun t=>t.eval A f z)).sum=
          ((List.ofFn (fun i : Fin l.length=>l[i])).map (fun t=>t.eval A f z)).sum :=
        congrArg (fun l' : List NativeBishopCRForceTerm=>(l'.map (fun t=>t.eval A f z)).sum) hl.symm
      _=_ := by simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,Q]
  rw [hEq]
  refine ⟨hsum.1,?_⟩
  have hlen : l.length≤nativeBishopCRSourceCount m :=
    hw ▸ native_bishop_CR_force_terms_length_bound w
  have hBound : nativeBishopCRLocalSquareIntegral (fun z=>∑ i,Q i z) p r≤(l.length:ℝ)^2*D := by
    simpa [pow_two,nsmul_eq_mul,mul_assoc] using hsum.2
  exact hBound.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hlen) 2) hPosD)

#print axioms native_bishop_CR_actual_compact_coefficient_order_cap
#print axioms native_bishop_CR_actual_all_word_force_L2
end CannasHarness.Smooth.Ch11HoferNativeBubble
