import CannasHarness.Chapter19ActualKeplerAngularMomentum

/-! Native mechanical energy and first-order effective radial energy of
the actual §19.1 inverse-square trajectory. The fixed nonzero angular
momentum and radius come from the same physical path. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section
open Set
open scoped BigOperators InnerProductSpace
namespace CannasHarness.Chapter19ActualKeplerRadialEnergy
open Chapter19ActualInverseSquarePotential Chapter19ActualKeplerAngularMomentum

private def momentumCoordinate (i : Fin 3) : Phase →L[ℝ] ℝ :=
  (PiLp.proj (p := (2:ENNReal)) (β := fun _ : Fin 3 ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ Position Position)

private theorem phaseEnergy_differentiableAt (m κ : ℝ) {x : Phase} (hq : x.1 ≠ 0) :
    DifferentiableAt ℝ (phaseEnergy m κ) x := by
  have ht (i : Fin 3) : DifferentiableAt ℝ (fun z : Phase ↦ (momentumCoordinate i z)^2) x :=
    ((momentumCoordinate i).differentiableAt).pow 2
  have hK : DifferentiableAt ℝ (fun z : Phase ↦ ‖z.2‖^2 / (2*m)) x := by
    have h := (DifferentiableAt.fun_sum (u := Finset.univ) (fun i _ ↦ ht i)).mul
      (differentiableAt_const (c := (2*m)⁻¹))
    have he : (fun z : Phase ↦ ‖z.2‖^2 / (2*m)) =
        (fun z : Phase ↦ (∑ i : Fin 3, (momentumCoordinate i z)^2) * (2*m)⁻¹) := by
      funext z
      rw [div_eq_mul_inv,EuclideanSpace.real_norm_sq_eq]
      rfl
    rw [he]
    exact h
  have hG : DifferentiableAt ℝ (fun z : Phase ↦ potential κ z.1) x :=
    ((true_potential_derivative κ hq).comp x
      (ContinuousLinearMap.fst ℝ Position Position).hasFDerivAt).differentiableAt
  exact hK.add hG

/-- The actual time derivative of the original mechanical Hamiltonian,
not another abstract energy assigned to the path. -/
theorem mechanical_energy_hasDerivAt_zero {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ phaseEnergy m κ (q u,p u)) 0 t := by
  let x : Phase := (q t,p t)
  have hx : x.1 ≠ 0 := h.avoids_collision t ht
  have hh := (phaseEnergy_differentiableAt m κ hx).hasFDerivAt.comp_hasDerivAt t
    (h.phase_velocity t ht)
  have hzero : fderiv ℝ (phaseEnergy m κ) x (physicalPhaseVector m κ x) = 0 := by
    rw [← actual_inverse_square_Hamilton_pairing h.mass_pos.ne' κ hx]
    exact sub_self _
  exact hh.congr_deriv hzero

theorem mechanical_energy_constant {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    phaseEnergy m κ (q t,p t) = phaseEnergy m κ (q t₀,p t₀) :=
  hs.is_const_of_deriv_eq_zero hc
    (fun _ hu ↦ (mechanical_energy_hasDerivAt_zero h hu).differentiableAt.differentiableWithinAt)
    (fun _ hu ↦ (mechanical_energy_hasDerivAt_zero h hu).deriv) ht ht₀

/-- The actual physical radial speed determined by original momentum. -/
def radialSpeed (m : ℝ) (q p : Position) : ℝ := ⟪q,p⟫_ℝ / (m * ‖q‖)

theorem actual_radius_hasDerivAt {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ ‖q u‖) (radialSpeed m (q t) (p t)) t := by
  have hq := (ContinuousLinearMap.fst ℝ Position Position).hasFDerivAt.comp_hasDerivAt t
    (h.phase_velocity t ht)
  change HasDerivAt q (m⁻¹ • p t) t at hq
  have hN := (true_norm_derivative (h.avoids_collision t ht)).comp_hasDerivAt t hq
  exact hN.congr_deriv (by
    rw [smul_apply,dotMap_eq_inner,real_inner_smul_right,radialSpeed]
    change ‖q t‖⁻¹ * (m⁻¹ * ⟪q t,p t⟫_ℝ) = ⟪q t,p t⟫_ℝ / (m * ‖q t‖)
    field_simp [h.mass_pos.ne',norm_ne_zero_iff.mpr (h.avoids_collision t ht)])

theorem angularMomentum_norm_sq (q p : Position) :
    ‖angularMomentum q p‖^2 = ‖q‖^2 * ‖p‖^2 - ⟪q,p⟫_ℝ^2 := by
  rw [EuclideanSpace.real_norm_sq_eq (angularMomentum q p),EuclideanSpace.real_norm_sq_eq q,
    EuclideanSpace.real_norm_sq_eq p,PiLp.inner_apply]
  simp only [Fin.sum_univ_three,angularMomentum_first,angularMomentum_second,
    angularMomentum_third,Real.inner_apply]
  ring

/-- The attractive coefficient remains negative in the original
potential; the centrifugal term has positive sign and uses momentum. -/
def effectivePotential (m κ : ℝ) (L : Position) (r : ℝ) : ℝ :=
  ‖L‖^2 / (2*m*r^2) + κ/r

theorem mechanical_energy_eq_radial_expression {m : ℝ} (hm : m ≠ 0) (κ : ℝ)
    {q : Position} (hq : q ≠ 0) (p : Position) :
    phaseEnergy m κ (q,p) =
      m*(radialSpeed m q p)^2/2 + effectivePotential m κ (angularMomentum q p) ‖q‖ := by
  have hr := norm_ne_zero_iff.mpr hq
  have hl : ‖q‖^2 * ‖p‖^2 = ⟪q,p⟫_ℝ^2 + ‖angularMomentum q p‖^2 := by
    rw [angularMomentum_norm_sq]
    ring
  calc
    phaseEnergy m κ (q,p) = (‖q‖^2 * ‖p‖^2) / (2*m*‖q‖^2) + κ / ‖q‖ := by
      change ‖p‖^2 / (2*m) + κ/‖q‖ = _
      field_simp [hm,hr]
    _ = m*(radialSpeed m q p)^2/2 + effectivePotential m κ (angularMomentum q p) ‖q‖ := by
      rw [hl,radialSpeed,effectivePotential]
      field_simp [hm,hr]
      ring

/-- First-order radial energy equation on the same literal path.
Both the energy and the centrifugal normal come from the chosen time t₀. -/
theorem actual_radial_energy_at {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    m*(deriv (fun u ↦ ‖q u‖) t)^2/2 +
      effectivePotential m κ (angularMomentum (q t₀) (p t₀)) ‖q t‖ =
      phaseEnergy m κ (q t₀,p t₀) := by
  rw [(actual_radius_hasDerivAt h ht).deriv,← angularMomentum_constant h hs hc ht ht₀,
    ← mechanical_energy_eq_radial_expression h.mass_pos.ne' κ (h.avoids_collision t ht),
    mechanical_energy_constant h hs hc ht ht₀]

/-- The radial relation holds on the original trajectory in the very
same fixed two-dimensional angular-momentum plane, not a replaced frame. -/
theorem actual_planar_radial_energy {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s) (hc : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hL : angularMomentum (q t₀) (p t₀) ≠ 0) :
    let L := angularMomentum (q t₀) (p t₀)
    let P := orbitPlane L
    Module.finrank ℝ P = 2 ∧ ∀ t ∈ s, q t ∈ P ∧ p t ∈ P ∧
      m*(deriv (fun u ↦ ‖q u‖) t)^2/2 + effectivePotential m κ L ‖q t‖ =
        phaseEnergy m κ (q t₀,p t₀) := by
  have hP := actual_orbit_lies_in_fixed_plane h hs hc ht₀ hL
  refine ⟨hP.1,?_⟩
  intro t ht
  exact ⟨(hP.2 t ht).1,(hP.2 t ht).2,actual_radial_energy_at h hs hc ht ht₀⟩

#print axioms mechanical_energy_hasDerivAt_zero
#print axioms mechanical_energy_constant
#print axioms actual_radius_hasDerivAt
#print axioms angularMomentum_norm_sq
#print axioms mechanical_energy_eq_radial_expression
#print axioms actual_radial_energy_at
#print axioms actual_planar_radial_energy
end CannasHarness.Chapter19ActualKeplerRadialEnergy
