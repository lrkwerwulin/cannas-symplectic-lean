import CannasHarness.Chapter30MarkedParametricForcedLinearJointDerivative

/-! The actual selected zero-initial forced linear solution inherits
all finite degrees of joint regularity on the genuine closed clock.
The induction applies to varying target spaces so it also applies
to the true Jacobian's operator-valued forced equation. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option maxHeartbeats 720000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "T(" S ")" => (S ×ˢ I)

theorem marked_parametric_forced_linear_contDiffOn_nat {S : Set P} (hS : IsOpen S) (n : ℕ) :
    ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y},
      ContDiffOn ℝ (n : ℕ∞ω) A (T(S)) →
      ContDiffOn ℝ (n : ℕ∞ω) H (T(S)) →
      (∀ z ∈ T(S), ‖A z‖ ≤ (1/8:ℝ)) →
      ContDiffOn ℝ (n : ℕ∞ω) (markedParametricForcedLinearSolution A H) (T(S)) := by
  induction n with
  | zero =>
    intro Y _ _ _ A H hA hH hSmall
    let D : MarkedParametricForcedLinearData S A H := ⟨hA.continuousOn,hH.continuousOn,hSmall⟩
    exact contDiffOn_zero.2 D.joint_continuousOn
  | succ n ih =>
    intro Y _ _ _ A H hA hH hSmall
    let A' := markedClosedClockSpatialDerivative S A
    let H' := markedClosedClockSpatialDerivative S H
    let U := markedParametricForcedLinearSolution A H
    let V := markedParametricForcedLinearJacobian A H A' H'
    have hASucc : ContDiffOn ℝ ((n:ℕ∞ω)+1) A (T(S)) := by simpa only [Nat.cast_succ] using hA
    have hHSucc : ContDiffOn ℝ ((n:ℕ∞ω)+1) H (T(S)) := by simpa only [Nat.cast_succ] using hH
    have D : MarkedParametricForcedLinearData S A H := ⟨hASucc.continuousOn,hHSucc.continuousOn,hSmall⟩
    have hAn : ContDiffOn ℝ (n : ℕ∞ω) A (T(S)) := hASucc.of_le le_self_add
    have hHn : ContDiffOn ℝ (n : ℕ∞ω) H (T(S)) := hHSucc.of_le le_self_add
    have hU : ContDiffOn ℝ (n : ℕ∞ω) U (T(S)) := ih hAn hHn hSmall
    have hDA : ContDiffOn ℝ (n : ℕ∞ω) A' (T(S)) :=
      marked_closed_clock_spatial_derivative_contDiffOn hS hASucc
    have hDH : ContDiffOn ℝ (n : ℕ∞ω) H' (T(S)) :=
      marked_closed_clock_spatial_derivative_contDiffOn hS hHSucc
    let E : Y →L[ℝ] ((Y →L[ℝ] Y) →L[ℝ] Y) := ContinuousLinearMap.apply ℝ Y
    have hEval : ContDiff ℝ (n : ℕ∞ω) (E : Y → ((Y →L[ℝ] Y) →L[ℝ] Y)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Y) (F := ((Y →L[ℝ] Y) →L[ℝ] Y)) (n := (n:ℕ∞ω)) E
    have hE : ContDiffOn ℝ (n : ℕ∞ω) (fun z => E (U z)) (T(S)) :=
      hEval.comp_contDiffOn hU
    have hForcing : ContDiffOn ℝ (n : ℕ∞ω) (markedParametricForcedDerivativeForcing U A' H') (T(S)) :=
      (hE.clm_comp hDA).add hDH
    have hLift : ContDiff ℝ (n : ℕ∞ω)
        (markedParametricForcedCoefficientLift (P := P) (Y := Y) :
          (Y →L[ℝ] Y) → ((P →L[ℝ] Y) →L[ℝ] (P →L[ℝ] Y))) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (Y →L[ℝ] Y))
        (F := ((P →L[ℝ] Y) →L[ℝ] (P →L[ℝ] Y))) (n := (n:ℕ∞ω))
        (markedParametricForcedCoefficientLift (P := P) (Y := Y))
    have hCoeff : ContDiffOn ℝ (n : ℕ∞ω)
        (fun z => markedParametricForcedCoefficientLift (P := P) (A z)) (T(S)) :=
      hLift.comp_contDiffOn hAn
    have hV : ContDiffOn ℝ (n : ℕ∞ω) V (T(S)) :=
      ih (Y := P →L[ℝ] Y) hCoeff hForcing (fun z hz =>
        (marked_parametric_forced_coefficient_lift_bound (P := P) (A z)).trans (hSmall z hz))
    have hRhs : ContDiffOn ℝ (n : ℕ∞ω) (markedParametricForcedRhs A H) (T(S)) :=
      (hAn.clm_apply hU).add hHn
    let B : Y →L[ℝ] (P × ℝ →L[ℝ] Y) :=
      ContinuousLinearMap.smulRightL ℝ (P × ℝ) Y (ContinuousLinearMap.snd ℝ P ℝ)
    have hBs : ContDiff ℝ (n : ℕ∞ω) (B : Y → (P × ℝ →L[ℝ] Y)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Y) (F := (P × ℝ →L[ℝ] Y)) (n := (n:ℕ∞ω)) B
    have hD : ContDiffOn ℝ (n : ℕ∞ω) (markedParametricForcedSolutionDifferential A H A' H') (T(S)) :=
      (hV.clm_comp contDiffOn_const).add (hBs.comp_contDiffOn hRhs)
    have hLe : (1 : ℕ∞ω) ≤ (n:ℕ∞ω)+1 := by
      simpa only [zero_add] using
        (add_le_add (show (0:ℕ∞ω) ≤ (n:ℕ∞ω) from zero_le)
          (show (1:ℕ∞ω) ≤ 1 from le_rfl))
    have ha (p : P) (hp : p ∈ S) (t : ℝ) (ht : t ∈ I) :
        HasFDerivAt (fun q => A (q,t)) (A' (p,t)) p :=
      marked_closed_clock_spatial_derivative_is_actual hS (hASucc.of_le hLe) hp ht
    have hh (p : P) (hp : p ∈ S) (t : ℝ) (ht : t ∈ I) :
        HasFDerivAt (fun q => H (q,t)) (H' (p,t)) p :=
      marked_closed_clock_spatial_derivative_is_actual hS (hHSucc.of_le hLe) hp ht
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (hS.uniqueDiffOn.prod uniqueDiffOn_Icc_zero_one)]
    exact ⟨by simp,markedParametricForcedSolutionDifferential A H A' H',hD,
      fun _ hz => D.joint_hasFDerivWithinAt hS hDA.continuousOn hDH.continuousOn ha hh hz⟩

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem marked_parametric_forced_linear_contDiffOn_infty {S : Set P} (hS : IsOpen S)
    {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    (hA : ContDiffOn ℝ ∞ A (T(S))) (hH : ContDiffOn ℝ ∞ H (T(S)))
    (hSmall : ∀ z ∈ T(S), ‖A z‖ ≤ (1/8:ℝ)) :
    ContDiffOn ℝ ∞ (markedParametricForcedLinearSolution A H) (T(S)) :=
  contDiffOn_infty.2 fun n => marked_parametric_forced_linear_contDiffOn_nat hS n
    (contDiffOn_infty.1 hA n) (contDiffOn_infty.1 hH n) hSmall

theorem marked_parametric_forced_linear_fixed_clock_contDiffOn {S : Set P} (hS : IsOpen S)
    {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    (hA : ContDiffOn ℝ ∞ A (T(S))) (hH : ContDiffOn ℝ ∞ H (T(S)))
    (hSmall : ∀ z ∈ T(S), ‖A z‖ ≤ (1/8:ℝ)) {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ ∞ (fun p => markedParametricForcedLinearSolution A H (p,t)) S :=
  (marked_parametric_forced_linear_contDiffOn_infty hS hA hH hSmall).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hp => ⟨hp,ht⟩)

end Cannas.ActualCoisotropicAffine
