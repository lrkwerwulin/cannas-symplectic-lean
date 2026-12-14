import CannasHarness.Chapter19ActualKeplerRadialEnergy

/-! Actual second-order radius equation for a given nonsingular
Kepler trajectory. The quotient rule differentiates the signed
radial speed without ever dividing by that speed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section
open Set Filter
open scoped BigOperators InnerProductSpace Topology
namespace CannasHarness.Chapter19ActualKeplerRadialAcceleration
open Chapter19ActualInverseSquarePotential Chapter19ActualKeplerAngularMomentum
  Chapter19ActualKeplerRadialEnergy

private def coord (i : Fin 3) : Position →L[ℝ] ℝ :=
  PiLp.proj (p := (2:ENNReal)) (β := fun _ : Fin 3 ↦ ℝ) i

/-- True product-rule derivative of the same physical position–momentum
pairing, with the original signed inverse-square coefficient. -/
theorem radial_pairing_hasDerivAt {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ ⟪q u,p u⟫_ℝ) (‖p t‖^2/m + κ/‖q t‖) t := by
  have hphase := h.phase_velocity t ht
  have hq := (ContinuousLinearMap.fst ℝ Position Position).hasFDerivAt.comp_hasDerivAt t hphase
  have hp := (ContinuousLinearMap.snd ℝ Position Position).hasFDerivAt.comp_hasDerivAt t hphase
  change HasDerivAt q (m⁻¹ • p t) t at hq
  change HasDerivAt p (force κ (q t)) t at hp
  have hQ (i : Fin 3) : HasDerivAt (fun u ↦ q u i) (m⁻¹ * p t i) t :=
    (coord i).hasFDerivAt.comp_hasDerivAt t hq
  have hP (i : Fin 3) : HasDerivAt (fun u ↦ p u i) ((κ/‖q t‖^3) * q t i) t :=
    (coord i).hasFDerivAt.comp_hasDerivAt t hp
  have hf (i : Fin 3) : HasDerivAt (fun u ↦ q u i * p u i)
      ((m⁻¹ * p t i)*p t i + q t i*((κ/‖q t‖^3)*q t i)) t :=
    (hQ i).fun_mul (hP i)
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hf i)
  have he : (fun u ↦ ∑ i : Fin 3, q u i * p u i) = (fun u ↦ ⟪q u,p u⟫_ℝ) := by
    funext u
    simp only [PiLp.inner_apply,Real.inner_apply]
  rw [he] at hh
  refine hh.congr_deriv ?_
  have hr := norm_ne_zero_iff.mpr (h.avoids_collision t ht)
  calc
    _ = (∑ i : Fin 3, m⁻¹*(p t i)^2) + ∑ i : Fin 3, (κ/‖q t‖^3)*(q t i)^2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = m⁻¹*‖p t‖^2 + (κ/‖q t‖^3)*‖q t‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq (p t),EuclideanSpace.real_norm_sq_eq (q t),
        Finset.mul_sum,Finset.mul_sum]
    _ = _ := by
      field_simp [h.mass_pos.ne',hr]

/-- Actual centrifugal plus signed gravity acceleration for the radius.
Its two terms have exactly the normalization p=mq̇. -/
def radialAcceleration (m κ : ℝ) (L : Position) (r : ℝ) : ℝ :=
  ‖L‖^2/(m^2*r^3) + κ/(m*r^2)

theorem radial_speed_hasDerivAt {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ radialSpeed m (q u) (p u))
      (radialAcceleration m κ (angularMomentum (q t) (p t)) ‖q t‖) t := by
  have hm := h.mass_pos.ne'
  have hr := norm_ne_zero_iff.mpr (h.avoids_collision t ht)
  have hd := radial_pairing_hasDerivAt h ht
  have hR := actual_radius_hasDerivAt h ht
  have hD := hd.fun_div (hR.const_mul m) (mul_ne_zero hm hr)
  change HasDerivAt (fun u ↦ radialSpeed m (q u) (p u)) _ t at hD
  refine hD.congr_deriv ?_
  rw [radialAcceleration,angularMomentum_norm_sq,radialSpeed]
  field_simp [hm,hr]
  ring

/-- This differentiates the actual native r′, not just a proposed
formula for it. There is no nonzero radial speed assumption. -/
theorem actual_second_radius_hasDerivAt {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ ‖q v‖) u)
      (radialAcceleration m κ (angularMomentum (q t) (p t)) ‖q t‖) t := by
  apply (radial_speed_hasDerivAt h ht).congr_of_eventuallyEq
  filter_upwards [hs.mem_nhds ht] with u hu
  exact (actual_radius_hasDerivAt h hu).deriv

/-- The fixed conserved vector from t₀ gives the acceleration on the
same orbit, including actual points where radial speed is zero. -/
theorem actual_fixed_normal_radius_hasDerivAt {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    HasDerivAt (fun u ↦ deriv (fun v ↦ ‖q v‖) u)
      (radialAcceleration m κ (angularMomentum (q t₀) (p t₀)) ‖q t‖) t := by
  rw [← angularMomentum_constant h hs hc ht ht₀]
  exact actual_second_radius_hasDerivAt h hs ht

/-- At a true radial turning point the literal energy equals the
effective potential, and the same second derivative still exists. -/
theorem actual_turning_point_energy_and_acceleration {m κ : ℝ} {s : Set ℝ}
    {q p : ℝ → Position} (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s)
    (hc : IsPreconnected s) {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s)
    (hzero : deriv (fun u ↦ ‖q u‖) t = 0) :
    let L := angularMomentum (q t₀) (p t₀)
    effectivePotential m κ L ‖q t‖ = phaseEnergy m κ (q t₀,p t₀) ∧
      HasDerivAt (fun u ↦ deriv (fun v ↦ ‖q v‖) u)
        (radialAcceleration m κ L ‖q t‖) t := by
  refine ⟨?_,actual_fixed_normal_radius_hasDerivAt h hs hc ht ht₀⟩
  have he := actual_radial_energy_at h hs hc ht ht₀
  rw [hzero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_div,zero_add] at he
  exact he

#print axioms radial_pairing_hasDerivAt
#print axioms radial_speed_hasDerivAt
#print axioms actual_second_radius_hasDerivAt
#print axioms actual_fixed_normal_radius_hasDerivAt
#print axioms actual_turning_point_energy_and_acceleration
end CannasHarness.Chapter19ActualKeplerRadialAcceleration
