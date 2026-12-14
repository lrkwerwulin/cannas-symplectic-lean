import CannasHarness.Chapter30MarkedEndpointIntegralJointDerivative
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! The true finite-mesh integration operator preserves every native
finite degree of joint regularity on the same open-parameter/closed-clock
product. Passing through all degrees proves actual smoothness there. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 670000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "T(" S ")" => (S ×ˢ I)

section ActualSpatialDerivative
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def markedClosedClockSpatialDerivative (S : Set X) (F : X × ℝ → Y) (z : X × ℝ) : X →L[ℝ] Y :=
  (fderivWithin ℝ F (T(S)) z).comp (ContinuousLinearMap.inl ℝ X ℝ)

theorem marked_closed_clock_spatial_derivative_is_actual {S : Set X} (hS : IsOpen S)
    {F : X × ℝ → Y} (hF : ContDiffOn ℝ 1 F (T(S))) {p : X} (hp : p ∈ S) {t : ℝ} (ht : t ∈ I) :
    HasFDerivAt (fun q => F (q,t)) (markedClosedClockSpatialDerivative S F (p,t)) p := by
  let j : X → X × ℝ := fun q => (q,t)
  have hj : HasFDerivAt j (ContinuousLinearMap.inl ℝ X ℝ) p := by
    exact (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
  have hD := ((hF (p,t) ⟨hp,ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hM : MapsTo j S (T(S)) := fun _ hq => ⟨hq,ht⟩
  exact (hD.comp p hj.hasFDerivWithinAt hM).hasFDerivAt (hS.mem_nhds hp)

theorem marked_closed_clock_spatial_derivative_contDiffOn {S : Set X} (hS : IsOpen S)
    {F : X × ℝ → Y} {n : ℕ∞ω} (hF : ContDiffOn ℝ (n+1) F (T(S))) :
    ContDiffOn ℝ n (markedClosedClockSpatialDerivative S F) (T(S)) := by
  have h := hF.fderivWithin (hS.uniqueDiffOn.prod uniqueDiffOn_Icc_zero_one) (m := n) le_rfl
  exact h.clm_comp contDiffOn_const

end ActualSpatialDerivative

/-- The proof is inductive in the derivative order and holds for
arbitrary complete target spaces, including the literal derivative
operator space. No assumption that parameter integration is smooth
is made when replacing the target by that operator space. -/
theorem marked_clock_parameter_integral_contDiffOn_nat {S : Set X} (hS : IsOpen S) (n : ℕ) :
    ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {F : X × ℝ → Y},
      ContDiffOn ℝ (n : ℕ∞ω) F (T(S)) →
      ContDiffOn ℝ (n : ℕ∞ω) (markedClockParameterIntegral F) (T(S)) := by
  induction n with
  | zero =>
    intro Y _ _ _ F hF
    exact contDiffOn_zero.2 (marked_clock_integral_joint_continuousOn hF.continuousOn)
  | succ n ih =>
    intro Y _ _ _ F hF
    let A := markedClosedClockSpatialDerivative S F
    have hF' : ContDiffOn ℝ ((n:ℕ∞ω)+1) F (T(S)) := by simpa only [Nat.cast_succ] using hF
    have hA : ContDiffOn ℝ (n : ℕ∞ω) A (T(S)) :=
      marked_closed_clock_spatial_derivative_contDiffOn hS hF'
    have hJ : ContDiffOn ℝ (n : ℕ∞ω) (markedClockParameterIntegral A) (T(S)) := ih hA
    let mulTime : Y →L[ℝ] (X × ℝ →L[ℝ] Y) :=
      ContinuousLinearMap.smulRightL ℝ (X × ℝ) Y (ContinuousLinearMap.snd ℝ X ℝ)
    have hFn : ContDiffOn ℝ (n : ℕ∞ω) F (T(S)) := hF'.of_le le_self_add
    have hB := mulTime.contDiff.comp_contDiffOn hFn
    have hZ : ContDiffOn ℝ (n : ℕ∞ω) (markedClockIntegralDifferential F A) (T(S)) :=
      (hJ.clm_comp contDiffOn_const).add hB
    have hLe : (1 : ℕ∞ω) ≤ (n:ℕ∞ω)+1 := by
      simpa only [zero_add] using
        (add_le_add (show (0:ℕ∞ω) ≤ (n:ℕ∞ω) from zero_le)
          (show (1:ℕ∞ω) ≤ 1 from le_rfl))
    have hF1 : ContDiffOn ℝ 1 F (T(S)) := hF'.of_le hLe
    have hD (p : X) (hp : p ∈ S) (t : ℝ) (ht : t ∈ I) :
        HasFDerivAt (fun q => F (q,t)) (A (p,t)) p :=
      marked_closed_clock_spatial_derivative_is_actual hS hF1 hp ht
    have hU := hS.uniqueDiffOn.prod uniqueDiffOn_Icc_zero_one
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU]
    exact ⟨by simp,markedClockIntegralDifferential F A,hZ,fun _ hz =>
      marked_clock_integral_joint_hasFDerivWithinAt hS hF'.continuousOn hA.continuousOn hD hz⟩

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem marked_clock_parameter_integral_contDiffOn_infty
    {S : Set X} (hS : IsOpen S) {F : X × ℝ → Y} (hF : ContDiffOn ℝ ∞ F (T(S))) :
    ContDiffOn ℝ ∞ (markedClockParameterIntegral F) (T(S)) :=
  contDiffOn_infty.2 fun n =>
    marked_clock_parameter_integral_contDiffOn_nat hS n (contDiffOn_infty.1 hF n)

theorem marked_clock_parameter_integral_fixed_clock_contDiffOn
    {S : Set X} (hS : IsOpen S) {F : X × ℝ → Y} (hF : ContDiffOn ℝ ∞ F (T(S)))
    {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ ∞ (fun p => markedClockParameterIntegral F (p,t)) S := by
  have hC : ContDiff ℝ ∞ (fun p : X => (p,t)) := contDiff_id.prodMk contDiff_const
  exact (marked_clock_parameter_integral_contDiffOn_infty hS hF).comp
    hC.contDiffOn (fun _ hp => ⟨hp,ht⟩)

end Cannas.ActualCoisotropicAffine
