import CannasHarness.Chapter19ActualKeplerRungeLenzAlgebra

/-! Genuine Runge–Lenz conservation for the original noncollision
Hamiltonian trajectory, and the unsquared focal equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

noncomputable section
open Function Set Filter
open scoped BigOperators InnerProductSpace Topology
namespace CannasHarness.Chapter19ActualKeplerRungeLenz
open Chapter19ActualInverseSquarePotential Chapter19ActualKeplerAngularMomentum
  Chapter19ActualKeplerRadialEnergy

private def keplerCoordinate (i : Fin 3) : Position →L[ℝ] ℝ :=
  PiLp.proj (p := (2:ENNReal)) (β := fun _ : Fin 3 ↦ ℝ) i

private def angularMomentumFixedRight (L : Position) : Position →L[ℝ] Position :=
  ∑ i : Fin 3,
    ((L (i+2) • keplerCoordinate (i+1)) - (L (i+1) • keplerCoordinate (i+2))).smulRight
      (PiLp.single 2 i 1)

private theorem angularMomentumFixedRight_apply (L v : Position) :
    angularMomentumFixedRight L v = angularMomentum v L := by
  rw [angularMomentumFixedRight,_root_.sum_apply,angularMomentum]
  apply Finset.sum_congr rfl
  intro j _
  change (L (j+2)*v (j+1) - L (j+1)*v (j+2)) • (PiLp.single 2 j (1:ℝ) : Position) =
    (v (j+1)*L (j+2) - v (j+2)*L (j+1)) • (PiLp.single 2 j (1:ℝ) : Position)
  congr 1
  ring

/-- Actual derivative of the full conserved vector. The radial unit
direction is differentiated, and exact cancellation uses the original
momentum equation and angular-momentum normal on the same window. -/
theorem actualRungeLenz_hasDerivAt_zero {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s) (hc : IsPreconnected s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u => actualRungeLenz m κ (q u) (p u)) 0 t := by
  let L := angularMomentum (q t) (p t)
  let C := angularMomentumFixedRight L
  have hr := norm_ne_zero_iff.mpr (h.avoids_collision t ht)
  have hphase := h.phase_velocity t ht
  have hq := (ContinuousLinearMap.fst ℝ Position Position).hasFDerivAt.comp_hasDerivAt t hphase
  have hp := (ContinuousLinearMap.snd ℝ Position Position).hasFDerivAt.comp_hasDerivAt t hphase
  change HasDerivAt q (m⁻¹ • p t) t at hq
  change HasDerivAt p (force κ (q t)) t at hp
  have hline : C ∘ p = fun u => angularMomentum (p u) L :=
    funext (fun u => angularMomentumFixedRight_apply L (p u))
  have hCross : HasDerivAt (fun u => angularMomentum (p u) L) (C (force κ (q t))) t := by
    rw [← hline]
    exact C.hasFDerivAt.comp_hasDerivAt t hp
  have hR := actual_radius_hasDerivAt h ht
  have hC : HasDerivAt (fun u => (m*κ)/‖q u‖)
      ((m*κ)*(-radialSpeed m (q t) (p t) / ‖q t‖^2)) t := by
    have hh := (hR.fun_inv hr).const_mul (m*κ)
    simp only [div_eq_mul_inv] at hh ⊢
    exact hh
  have hd := hCross.add (hC.fun_smul hq)
  have hfixed : HasDerivAt
      (fun u => angularMomentum (p u) L + ((m*κ)/‖q u‖) • q u) 0 t := by
    apply hd.congr_deriv
    change C (force κ (q t)) +
      (((m*κ)/‖q t‖) • (m⁻¹ • p t) + ((m*κ)*(-radialSpeed m (q t) (p t)/‖q t‖^2)) • q t) = 0
    rw [force,map_smul]
    change (κ/‖q t‖^3) • angularMomentumFixedRight L (q t) +
      (((m*κ)/‖q t‖) • (m⁻¹ • p t) + ((m*κ)*(-radialSpeed m (q t) (p t)/‖q t‖^2)) • q t) = 0
    rw [angularMomentumFixedRight_apply,show L = angularMomentum (q t) (p t) from rfl,
      actual_q_cross_angularMomentum]
    apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    funext i
    change ((κ/‖q t‖^3) • (⟪q t,p t⟫_ℝ • q t - ‖q t‖^2 • p t) +
      (((m*κ)/‖q t‖) • (m⁻¹ • p t) + ((m*κ)*(-radialSpeed m (q t) (p t)/‖q t‖^2)) • q t)) i = 0
    simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,radialSpeed]
    field_simp [h.mass_pos.ne',hr]
    ring
  apply hfixed.congr_of_eventuallyEq
  filter_upwards [hs.mem_nhds ht] with u hu
  rw [actualRungeLenz,angularMomentum_constant h hs hc hu ht]

theorem actualRungeLenz_constant {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    actualRungeLenz m κ (q t) (p t) = actualRungeLenz m κ (q t₀) (p t₀) :=
  hs.is_const_of_deriv_eq_zero hc
    (fun _ hu => (actualRungeLenz_hasDerivAt_zero h hs hc hu).differentiableAt.differentiableWithinAt)
    (fun _ hu => (actualRungeLenz_hasDerivAt_zero h hs hc hu).deriv) ht ht₀

/-- The eccentricity vector, with actual momentum normalization. -/
def actualKeplerEccentricityVector (m κ : ℝ) (q p : Position) : Position :=
  (-(m*κ))⁻¹ • actualRungeLenz m κ q p

def actualKeplerEccentricity (m κ : ℝ) (q p : Position) : ℝ :=
  ‖actualKeplerEccentricityVector m κ q p‖

def actualKeplerSemilatus (m κ : ℝ) (L : Position) : ℝ :=
  ‖L‖^2/(-(m*κ))

/-- The original position is on the signed focus locus, not just
a root of a squared equation with a spurious extra branch. -/
theorem actualKeplerFocus_relation {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    ‖q t‖ + ⟪actualKeplerEccentricityVector m κ (q t₀) (p t₀),q t⟫_ℝ =
      actualKeplerSemilatus m κ (angularMomentum (q t₀) (p t₀)) := by
  have hK : -(m*κ) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h.mass_pos.ne' hκ.ne)
  rw [actualKeplerEccentricityVector,real_inner_smul_left,← actualRungeLenz_constant h hs hc ht ht₀,
    actualRungeLenz_inner_position m κ (h.avoids_collision t ht) (p t),
    actualKeplerSemilatus,← angularMomentum_constant h hs hc ht ht₀]
  field_simp [hK,h.mass_pos.ne',hκ.ne]
  ring

theorem actualKeplerEccentricity_sq {m κ : ℝ} (hm : m ≠ 0) (hκ : κ ≠ 0)
    {q : Position} (hq : q ≠ 0) (p : Position) :
    actualKeplerEccentricity m κ q p ^ 2 = 1 +
      2*m*phaseEnergy m κ (q,p)*‖angularMomentum q p‖^2/(m*κ)^2 := by
  let c := (-(m*κ))⁻¹
  let A := actualRungeLenz m κ q p
  change ‖c • A‖^2 = _
  rw [← real_inner_self_eq_norm_sq (c • A),real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,show A = actualRungeLenz m κ q p from rfl,actualRungeLenz_norm_sq hm κ hq p]
  dsimp [c]
  field_simp [hm,hκ]

#print axioms actualRungeLenz_hasDerivAt_zero
#print axioms actualRungeLenz_constant
#print axioms actualKeplerFocus_relation
#print axioms actualKeplerEccentricity_sq
end CannasHarness.Chapter19ActualKeplerRungeLenz
