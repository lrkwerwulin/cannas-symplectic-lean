import CannasHarness.Chapter30MarkedParametricForcedLinearDerivativeEquation
import CannasHarness.Chapter30MarkedEndpointParameterRemainder

/-! The moving-parameter residual is an actual zero-start forced ODE.
Absolute estimates on its genuine compact clock prove that the
operator-space candidate is the true spatial Fréchet derivative. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "T(" S ")" => (S ×ˢ I)
local notation "EndY" => (Y →L[ℝ] Y)
local notation "DY" => (P →L[ℝ] Y)
local notation "dEndY" => (P →L[ℝ] EndY)


def markedParametricForcedResidualSource
    (A : P × ℝ → EndY) (H : P × ℝ → Y) (A' : P × ℝ → dEndY) (H' : P × ℝ → DY)
    (p q : P) (t : ℝ) : Y :=
  (A (q,t)-A (p,t)) (markedParametricForcedLinearJacobian A H A' H' (p,t) (q-p))+
    (A (q,t)-A (p,t)-A' (p,t) (q-p)) (markedParametricForcedLinearSolution A H (p,t))+
    (H (q,t)-H (p,t)-H' (p,t) (q-p))

theorem MarkedParametricForcedLinearData.residual_absorption
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {A' : P × ℝ → P →L[ℝ] (Y →L[ℝ] Y)} {H' : P × ℝ → P →L[ℝ] Y}
    (D : MarkedParametricForcedLinearData S A H)
    (hA' : ContinuousOn A' (T(S))) (hH' : ContinuousOn H' (T(S))) {p q : P} (hp : p ∈ S) (hq : q ∈ S)
    {C : ℝ} (hC : 0 ≤ C) (hForce : ∀ t ∈ I, ‖markedParametricForcedResidualSource A H A' H' p q t‖ ≤ C) :
    ∀ t ∈ I, ‖markedParametricForcedLinearSolution A H (q,t)-markedParametricForcedLinearSolution A H (p,t)-
        markedParametricForcedLinearJacobian A H A' H' (p,t) (q-p)‖ ≤ (8/7:ℝ)*C := by
  let U := markedParametricForcedLinearSolution A H
  let V := markedParametricForcedLinearJacobian A H A' H'
  let R := fun t : ℝ => U (q,t)-U (p,t)-V (p,t) (q-p)
  let B := markedParametricForcedResidualSource A H A' H' p q
  have hR₀ : R 0 = 0 := by
    change markedParametricForcedLinearSolution A H (q,0)-markedParametricForcedLinearSolution A H (p,0)-
      markedParametricForcedLinearJacobian A H A' H' (p,0) (q-p) = 0
    rw [D.initial hq,D.initial hp,D.jacobian_initial hA' hH' hp,zero_apply,sub_self,sub_zero]
  have hO (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt R (A (q,t) (R t)+B t) I t := by
    let a := A (q,t)
    let b := A (p,t)
    let u := U (q,t)
    let v := U (p,t)
    let w := V (p,t) (q-p)
    let L := A' (p,t) (q-p)
    let k := H' (p,t) (q-p)
    have he : a u+H (q,t)-(b v+H (p,t))-(b w+(L v+k)) =
        a (u-v-w)+((a-b) w+(a-b-L) v+(H (q,t)-H (p,t)-k)) := by
      simp only [map_sub,sub_apply]
      abel
    have hR := ((D.clock_ode hq ht).sub (D.clock_ode hp ht)).sub
      (D.applied_jacobian_clock_ode hA' hH' hp (q-p) ht)
    change HasDerivWithinAt R (a u+H (q,t)-(b v+H (p,t))-(b w+(L v+k))) I t at hR
    exact he ▸ hR
  exact marked_small_forced_residual_bound hR₀ hO (fun t ht => D.small (q,t) ⟨hq,ht⟩) hC hForce

theorem MarkedParametricForcedLinearData.jacobian_uniform_remainder
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {A' : P × ℝ → P →L[ℝ] (Y →L[ℝ] Y)} {H' : P × ℝ → P →L[ℝ] Y}
    (D : MarkedParametricForcedLinearData S A H) (hS : IsOpen S)
    (hA' : ContinuousOn A' (T(S))) (hH' : ContinuousOn H' (T(S)))
    (hA : ∀ p ∈ S, ∀ t ∈ I, HasFDerivAt (fun q => A (q,t)) (A' (p,t)) p)
    (hH : ∀ p ∈ S, ∀ t ∈ I, HasFDerivAt (fun q => H (q,t)) (H' (p,t)) p)
    {p : P} (hp : p ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ q ∈ S, ‖q-p‖ < d → ∀ t ∈ I,
      ‖markedParametricForcedLinearSolution A H (q,t)-markedParametricForcedLinearSolution A H (p,t)-
        markedParametricForcedLinearJacobian A H A' H' (p,t) (q-p)‖ ≤ ε*‖q-p‖ := by
  let U := markedParametricForcedLinearSolution A H
  let V := markedParametricForcedLinearJacobian A H A' H'
  obtain ⟨Mu,hMu,hU⟩ := marked_closed_clock_curve_norm_bound (D.clock_continuousOn hp)
  have hv : ContinuousOn (fun t => V (p,t)) I := (D.derivative_data hA' hH').clock_continuousOn hp
  obtain ⟨Mv,hMv,hV⟩ := marked_closed_clock_curve_norm_bound hv
  let m := Mu+Mv+1
  have hm : 0 < m := by dsimp only [m]; linarith
  let a := (ε/2)/m
  have ha : 0 < a := div_pos (half_pos hε) hm
  obtain ⟨d,hd,hOsc⟩ := marked_relative_product_norm_oscillation D.coefficient hp ha
  obtain ⟨e,he,hAR⟩ := marked_compact_clock_parameter_remainder hS hA' hA hp ha
  obtain ⟨e',he',hHR⟩ := marked_compact_clock_parameter_remainder hS hH' hH hp ha
  refine ⟨min d (min e e'),lt_min hd (lt_min he he'),?_⟩
  intro q hq hNear t ht
  let u := q-p
  have hNd := hNear.trans_le (min_le_left d (min e e'))
  have hNe := hNear.trans_le ((min_le_right d (min e e')).trans (min_le_left e e'))
  have hNe' := hNear.trans_le ((min_le_right d (min e e')).trans (min_le_right e e'))
  have hf (s : ℝ) (hs : s ∈ I) :
      ‖markedParametricForcedResidualSource A H A' H' p q s‖ ≤ (ε/2)*‖u‖ := by
    let D₁ := A (q,s)-A (p,s)
    let D₂ := A (q,s)-A (p,s)-A' (p,s) u
    let D₃ := H (q,s)-H (p,s)-H' (p,s) u
    have h₁b : ‖V (p,s) u‖ ≤ Mv*‖u‖ :=
      ((V (p,s)).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hV s hs) (norm_nonneg u))
    have h₁ : ‖D₁ (V (p,s) u)‖ ≤ a*(Mv*‖u‖) := ((D₁).le_opNorm (V (p,s) u)).trans
      (mul_le_mul (hOsc q hq hNd s hs).le h₁b (norm_nonneg _) ha.le)
    have h₂ : ‖D₂ (U (p,s))‖ ≤ (a*‖u‖)*Mu := ((D₂).le_opNorm (U (p,s))).trans
      (mul_le_mul (hAR q hq hNe s hs) (hU s hs) (norm_nonneg _) (mul_nonneg ha.le (norm_nonneg _)))
    have h₃ : ‖D₃‖ ≤ a*‖u‖ := hHR q hq hNe' s hs
    change ‖D₁ (V (p,s) u)+D₂ (U (p,s))+D₃‖ ≤ (ε/2)*‖u‖
    have hp' : a*m = ε/2 := div_mul_cancel₀ _ hm.ne'
    calc
      _ ≤ ‖D₁ (V (p,s) u)‖+‖D₂ (U (p,s))‖+‖D₃‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ a*(Mv*‖u‖)+(a*‖u‖)*Mu+a*‖u‖ := add_le_add (add_le_add h₁ h₂) h₃
      _ = (a*m)*‖u‖ := by dsimp only [m]; ring
      _ = (ε/2)*‖u‖ := by rw [hp']
  have h := D.residual_absorption hA' hH' hp hq (mul_nonneg (half_pos hε).le (norm_nonneg u)) hf t ht
  exact h.trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hε]) (norm_nonneg _))

theorem MarkedParametricForcedLinearData.held_clock_hasFDerivAt
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {A' : P × ℝ → P →L[ℝ] (Y →L[ℝ] Y)} {H' : P × ℝ → P →L[ℝ] Y}
    (D : MarkedParametricForcedLinearData S A H) (hS : IsOpen S)
    (hA' : ContinuousOn A' (T(S))) (hH' : ContinuousOn H' (T(S)))
    (hA : ∀ p ∈ S, ∀ t ∈ I, HasFDerivAt (fun q => A (q,t)) (A' (p,t)) p)
    (hH : ∀ p ∈ S, ∀ t ∈ I, HasFDerivAt (fun q => H (q,t)) (H' (p,t)) p)
    {p : P} (hp : p ∈ S) {t : ℝ} (ht : t ∈ I) :
    HasFDerivAt (fun q => markedParametricForcedLinearSolution A H (q,t))
      (markedParametricForcedLinearJacobian A H A' H' (p,t)) p := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨d,hd,hh⟩ := D.jacobian_uniform_remainder hS hA' hH' hA hH hp hε
  filter_upwards [hS.mem_nhds hp,Metric.ball_mem_nhds p hd] with q hq hNear
  exact hh q hq (by simpa only [Metric.mem_ball,dist_eq_norm] using hNear) t ht

end Cannas.ActualCoisotropicAffine
