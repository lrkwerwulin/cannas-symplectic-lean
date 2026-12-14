import CannasHarness.Chapter19ActualTwoMassRigidRod
import Mathlib.Analysis.Calculus.MeanValue

/-! The literal free two-mass example of Cannas §19.2, with the actual
Newton model and a supplied fixed-length path. The only forces are
the equal/opposite pair along the actual nonzero rod. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section
open Set Filter
open scoped BigOperators InnerProductSpace Topology
namespace CannasHarness.Chapter19ActualFreeRodReaction
open Chapter19ActualTwoMassRigidRod

/-- Positive multiplier means the first mass is pulled toward the
second. Both accelerations are the literal Newton force per mass. -/
def axialAccelerations (m₁ m₂ τ : ℝ) (x : Pair) : Pair :=
  ((τ/m₁) • axisVelocity x,(-τ/m₂) • axisVelocity x)

/-- A supplied original path and its true velocity on one clock.
No existence or abstract stationarity assertion is part of this input. -/
structure IsFreeAxialRodOn (m₁ m₂ ℓ : ℝ) (s : Set ℝ)
    (q v : ℝ → Pair) (τ : ℝ → ℝ) : Prop where
  first_pos : 0 < m₁
  second_pos : 0 < m₂
  length_pos : 0 < ℓ
  fixed_length : ∀ t ∈ s, q t ∈ rodConfigurations ℓ
  position_velocity : ∀ t ∈ s, HasDerivAt q (v t) t
  physical_newton : ∀ t ∈ s, HasDerivAt v (axialAccelerations m₁ m₂ (τ t) (q t)) t

private def relativeMap : Pair →L[ℝ] Position :=
  ContinuousLinearMap.snd ℝ Position Position-ContinuousLinearMap.fst ℝ Position Position

private def coord (i : Fin 3) : Position →L[ℝ] ℝ :=
  PiLp.proj (p := (2:ENNReal)) (β := fun _ : Fin 3 ↦ ℝ) i

private theorem actualPairing_hasDerivAt {f g : ℝ → Position} {f' g' : Position} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u ↦ ⟪f u,g u⟫_ℝ) (⟪f',g t⟫_ℝ+⟪f t,g'⟫_ℝ) t := by
  have hF (i : Fin 3) : HasDerivAt (fun u ↦ f u i) (f' i) t :=
    (coord i).hasFDerivAt.comp_hasDerivAt t hf
  have hG (i : Fin 3) : HasDerivAt (fun u ↦ g u i) (g' i) t :=
    (coord i).hasFDerivAt.comp_hasDerivAt t hg
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ (hF i).fun_mul (hG i))
  have hEq : (fun u ↦ ∑ i : Fin 3, f u i*g u i) = (fun u ↦ ⟪f u,g u⟫_ℝ) := by
    funext u
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
  rw [hEq,Finset.sum_add_distrib] at h
  simpa only [PiLp.inner_apply,Real.inner_apply] using h

theorem supplied_rod_axis_hasDerivAt {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ axisVelocity (q u)) (axisVelocity (v t)) t :=
  relativeMap.hasFDerivAt.comp_hasDerivAt t (h.position_velocity t ht)

theorem supplied_rod_axis_velocity_hasDerivAt {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ axisVelocity (v u))
      ((-τ t/reducedMass m₁ m₂) • axisVelocity (q t)) t := by
  have H := relativeMap.hasFDerivAt.comp_hasDerivAt t (h.physical_newton t ht)
  change HasDerivAt (fun u ↦ axisVelocity (v u))
    (((-τ t/m₂) • axisVelocity (q t))-((τ t/m₁) • axisVelocity (q t))) t at H
  refine H.congr_deriv ?_
  rw [← sub_smul]
  congr 1
  unfold reducedMass
  field_simp [h.first_pos.ne',h.second_pos.ne',(add_pos h.first_pos h.second_pos).ne']
  ring

/-- The actual reaction is determined by the true second derivative
of the fixed-length constraint, not put in as a geodesic hypothesis. -/
theorem actual_axial_reaction_multiplier {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    (hs : IsOpen s) {t : ℝ} (ht : t ∈ s) :
    τ t = reducedMass m₁ m₂ * (‖axisVelocity (v t)‖^2/ℓ^2) := by
  have hT (u : ℝ) (hu : u ∈ s) : ⟪axisVelocity (q u),axisVelocity (v u)⟫_ℝ = 0 := by
    have he : ∀ᶠ w in 𝓝 u, w ∈ s := hs.mem_nhds hu
    exact actual_fixed_rod_axis_tangent (h.position_velocity u hu)
      (he.mono (fun w hw ↦ h.fixed_length w hw))
  have hI := actualPairing_hasDerivAt (supplied_rod_axis_hasDerivAt h ht)
    (supplied_rod_axis_velocity_hasDerivAt h ht)
  have he : (fun u ↦ ⟪axisVelocity (q u),axisVelocity (v u)⟫_ℝ) =ᶠ[𝓝 t] (fun _ ↦ 0) := by
    filter_upwards [hs.mem_nhds ht] with u hu
    exact hT u hu
  have hzero := he.deriv_eq
  have hℓ : ‖axisVelocity (q t)‖ = ℓ := h.fixed_length t ht
  rw [hI.deriv,deriv_const,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hℓ] at hzero
  have hμ := (reducedMass_pos h.first_pos h.second_pos).ne'
  field_simp [hμ,h.length_pos.ne']
  field_simp [hμ] at hzero
  linarith

/-- The actual clock's second derivative of the actual relative
position satisfies the radius-ℓ spherical geodesic equation. -/
theorem actual_axis_spherical_geodesic_equation {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    (hs : IsOpen s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ deriv (fun w ↦ axisVelocity (q w)) u)
      ((-(‖axisVelocity (v t)‖^2/ℓ^2)) • axisVelocity (q t)) t := by
  have H := supplied_rod_axis_velocity_hasDerivAt h ht
  have hτ := actual_axial_reaction_multiplier h hs ht
  have hμ := (reducedMass_pos h.first_pos h.second_pos).ne'
  rw [hτ,neg_div,mul_comm (reducedMass m₁ m₂) (‖axisVelocity (v t)‖^2/ℓ^2),
    mul_div_cancel_right₀ _ hμ] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hs.mem_nhds ht] with u hu
  exact (supplied_rod_axis_hasDerivAt h hu).deriv

def physicalCenter (m₁ m₂ : ℝ) (x : Pair) : Position := (centerAxisMap m₁ m₂ x).1

theorem actual_center_first_derivative {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ physicalCenter m₁ m₂ (q u)) (physicalCenter m₁ m₂ (v t)) t :=
  (ContinuousLinearMap.fst ℝ Position Position).hasFDerivAt.comp_hasDerivAt t
    (actual_center_axis_hasDerivAt m₁ m₂ (h.position_velocity t ht))

theorem actual_center_velocity_derivative_zero {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ physicalCenter m₁ m₂ (v u)) 0 t := by
  have H := (ContinuousLinearMap.fst ℝ Position Position).hasFDerivAt.comp_hasDerivAt t
    (actual_center_axis_hasDerivAt m₁ m₂ (h.physical_newton t ht))
  refine H.congr_deriv ?_
  change ((m₁/(m₁+m₂)) • ((τ t/m₁) • axisVelocity (q t))) +
    ((m₂/(m₁+m₂)) • ((-τ t/m₂) • axisVelocity (q t))) = 0
  rw [smul_smul,smul_smul,← add_smul]
  have hc : m₁/(m₁+m₂)*(τ t/m₁)+m₂/(m₁+m₂)*(-τ t/m₂) = 0 := by
    field_simp [h.first_pos.ne',h.second_pos.ne',(add_pos h.first_pos h.second_pos).ne']
    ring
  rw [hc,zero_smul]

/-- The genuine free center has constant actual velocity on the same
given open connected clock, by cancellation of the two internal forces. -/
theorem actual_center_velocity_constant {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    (hs : IsOpen s) (hc : IsPreconnected s) {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    deriv (fun u ↦ physicalCenter m₁ m₂ (q u)) t =
      deriv (fun u ↦ physicalCenter m₁ m₂ (q u)) t₀ := by
  rw [(actual_center_first_derivative h ht).deriv,(actual_center_first_derivative h ht₀).deriv]
  exact hs.is_const_of_deriv_eq_zero hc
    (fun _ hu ↦ (actual_center_velocity_derivative_zero h hu).differentiableAt.differentiableWithinAt)
    (fun _ hu ↦ (actual_center_velocity_derivative_zero h hu).deriv) ht ht₀

#print axioms supplied_rod_axis_velocity_hasDerivAt
#print axioms actual_axial_reaction_multiplier
#print axioms actual_axis_spherical_geodesic_equation
#print axioms actual_center_first_derivative
#print axioms actual_center_velocity_derivative_zero
#print axioms actual_center_velocity_constant
end CannasHarness.Chapter19ActualFreeRodReaction
