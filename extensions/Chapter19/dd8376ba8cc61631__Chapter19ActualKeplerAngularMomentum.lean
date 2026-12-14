import CannasHarness.Chapter19ActualInverseSquarePotential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Actual angular momentum and planarity for the §19.1 inverse-square
example, on a given noncollision trajectory. No existence hypothesis
is asserted for a trajectory with arbitrary initial conditions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open Function Set
open scoped BigOperators InnerProductSpace
namespace CannasHarness.Chapter19ActualKeplerAngularMomentum
open Chapter19ActualInverseSquarePotential

/-- Actual time law of the already verified native physical phase
vector field, staying off the collision set on the chosen interval. -/
structure IsTrajectoryOn (m κ : ℝ) (s : Set ℝ) (q p : ℝ → Position) : Prop where
  mass_pos : 0 < m
  avoids_collision : ∀ t ∈ s, q t ≠ 0
  phase_velocity : ∀ t ∈ s, HasDerivAt (fun u ↦ (q u,p u))
    (physicalPhaseVector m κ (q t,p t)) t

private def coord (i : Fin 3) : Position →L[ℝ] ℝ :=
  PiLp.proj (p := (2:ENNReal)) (β := fun _ : Fin 3 ↦ ℝ) i

/-- A signed minor of the actual position and momentum coordinates. -/
def orientedMinor (q p : Position) (i j : Fin 3) : ℝ :=
  q i * p j - q j * p i

private def basisVec (i : Fin 3) : Position := PiLp.single 2 i 1
private def angularCoordinate (q p : Position) (i : Fin 3) : ℝ :=
  orientedMinor q p (i+1) (i+2)

/-- The genuine Euclidean cross product q×p with the standard ordered
orientation, assembled from its three signed native coordinate minors. -/
def angularMomentum (q p : Position) : Position :=
  ∑ i : Fin 3, (angularCoordinate q p i) • basisVec i

private theorem coordinate_of_momentum (q p : Position) (i : Fin 3) :
    angularMomentum q p i = angularCoordinate q p i := by
  change (coord i) (∑ j : Fin 3, (angularCoordinate q p j) • basisVec j) = _
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  simp [coord,basisVec]

theorem angularMomentum_first (q p : Position) :
    angularMomentum q p 0 = q 1*p 2-q 2*p 1 := by
  exact coordinate_of_momentum q p 0

theorem angularMomentum_second (q p : Position) :
    angularMomentum q p 1 = q 2*p 0-q 0*p 2 := by
  exact coordinate_of_momentum q p 1

theorem angularMomentum_third (q p : Position) :
    angularMomentum q p 2 = q 0*p 1-q 1*p 0 := by
  exact coordinate_of_momentum q p 2

/-- A true time derivative for the original signed angular momentum
minors, by the product rule and the actual radial force law. -/
theorem orientedMinor_hasDerivAt_zero {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) {t : ℝ} (ht : t ∈ s) (i j : Fin 3) :
    HasDerivAt (fun u ↦ orientedMinor (q u) (p u) i j) 0 t := by
  have hphase := h.phase_velocity t ht
  have hq := (ContinuousLinearMap.fst ℝ Position Position).hasFDerivAt.comp_hasDerivAt t hphase
  have hp := (ContinuousLinearMap.snd ℝ Position Position).hasFDerivAt.comp_hasDerivAt t hphase
  change HasDerivAt q (m⁻¹ • p t) t at hq
  change HasDerivAt p (force κ (q t)) t at hp
  have hQ (l : Fin 3) : HasDerivAt (fun u ↦ q u l) (m⁻¹ * p t l) t :=
    (coord l).hasFDerivAt.comp_hasDerivAt t hq
  have hP (l : Fin 3) : HasDerivAt (fun u ↦ p u l) ((κ / ‖q t‖^3) * q t l) t :=
    (coord l).hasFDerivAt.comp_hasDerivAt t hp
  have hh := ((hQ i).mul (hP j)).sub ((hQ j).mul (hP i))
  change HasDerivAt (fun u ↦ q u i * p u j - q u j * p u i) 0 t
  exact hh.congr_deriv (by ring)

theorem angularMomentum_hasDerivAt_zero {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ angularMomentum (q u) (p u)) 0 t := by
  have hi (i : Fin 3) : HasDerivAt (fun u ↦ angularCoordinate (q u) (p u) i) 0 t :=
    orientedMinor_hasDerivAt_zero h ht (i+1) (i+2)
  simpa [angularMomentum] using (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ ↦ (hi i).smul_const (basisVec i)))

/-- The actual oriented Euclidean angular momentum is constant on a
connected open time window of any such trajectory. -/
theorem angularMomentum_constant {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    angularMomentum (q t) (p t) = angularMomentum (q t₀) (p t₀) :=
  hs.is_const_of_deriv_eq_zero hc
    (fun _ hu ↦ (angularMomentum_hasDerivAt_zero h hu).differentiableAt.differentiableWithinAt)
    (fun _ hu ↦ (angularMomentum_hasDerivAt_zero h hu).deriv) ht ht₀

theorem angularMomentum_perpendicular_position (q p : Position) :
    ⟪angularMomentum q p,q⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,angularMomentum_first,
    angularMomentum_second,angularMomentum_third]
  ring

theorem angularMomentum_perpendicular_momentum (q p : Position) :
    ⟪angularMomentum q p,p⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply,angularMomentum_first,
    angularMomentum_second,angularMomentum_third]
  ring

/-- The actual linear plane orthogonal to the fixed conserved normal. -/
def orbitPlane (L : Position) : Submodule ℝ Position :=
  (dotMap L).toLinearMap.ker

theorem orbitPlane_membership (L x : Position) :
    x ∈ orbitPlane L ↔ ⟪L,x⟫_ℝ = 0 := by
  change dotMap L x = 0 ↔ _
  rw [dotMap_eq_inner]

theorem orbitPlane_finrank_two {L : Position} (hL : L ≠ 0) :
    Module.finrank ℝ (orbitPlane L) = 2 := by
  have hr : ‖L‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hL)
  have hsurj : Surjective (dotMap L).toLinearMap := by
    intro t
    refine ⟨(t/‖L‖^2) • L,?_⟩
    change dotMap L ((t/‖L‖^2) • L) = t
    rw [dotMap_eq_inner,real_inner_smul_right,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ hr]
  have h := LinearMap.finrank_range_add_finrank_ker (dotMap L).toLinearMap
  rw [LinearMap.range_eq_top.2 hsurj,finrank_top,Module.finrank_self,
    finrank_euclideanSpace_fin] at h
  change 1 + Module.finrank ℝ (orbitPlane L) = 3 at h
  omega

/-- Nonzero angular momentum gives one fixed two-dimensional
subspace containing the entire original position and momentum paths. -/
theorem actual_orbit_lies_in_fixed_plane {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s) (hc : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hL : angularMomentum (q t₀) (p t₀) ≠ 0) :
    let P := orbitPlane (angularMomentum (q t₀) (p t₀))
    Module.finrank ℝ P = 2 ∧ ∀ t ∈ s, q t ∈ P ∧ p t ∈ P := by
  refine ⟨orbitPlane_finrank_two hL,?_⟩
  intro t ht
  rw [← angularMomentum_constant h hs hc ht ht₀]
  exact ⟨(orbitPlane_membership _ _).2 (angularMomentum_perpendicular_position _ _),
    (orbitPlane_membership _ _).2 (angularMomentum_perpendicular_momentum _ _)⟩

#print axioms orientedMinor_hasDerivAt_zero
#print axioms angularMomentum_hasDerivAt_zero
#print axioms angularMomentum_constant
#print axioms angularMomentum_perpendicular_position
#print axioms orbitPlane_finrank_two
#print axioms actual_orbit_lies_in_fixed_plane
end CannasHarness.Chapter19ActualKeplerAngularMomentum
