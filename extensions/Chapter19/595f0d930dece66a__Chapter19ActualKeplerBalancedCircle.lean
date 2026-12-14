import CannasHarness.Chapter19ActualKeplerTurningExtrema

/-! For a given original collision-free Kepler path, sharp effective
energy at balance forces both true radial squares to vanish. This is
a conditional fixed-circle containment statement, not existence
or uniqueness of a circular path. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section
open Set
namespace CannasHarness.Chapter19ActualKeplerBalancedCircle
open Chapter19ActualInverseSquarePotential Chapter19ActualKeplerAngularMomentum
  Chapter19ActualKeplerRadialEnergy Chapter19ActualKeplerTurningExtrema

/-- In the attractive case, this is the sharp floor of the original
effective potential on the positive radii. -/
def effectivePotentialFloor (m κ : ℝ) (L : Position) : ℝ :=
  -(m*κ^2)/(2*‖L‖^2)

private theorem inverse_balance_value (m κ : ℝ) (L : Position) :
    (circularBalanceRadius m κ L)⁻¹ = -(m*κ)/‖L‖^2 := by
  rw [circularBalanceRadius,inv_div,div_neg_eq_neg_div']

/-- Exact square completion with the original signed κ and literal
angular momentum, not an approximation around the balance radius. -/
theorem effectivePotential_completedSquare {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (κ : ℝ) {L : Position} (hL : L ≠ 0) :
    effectivePotential m κ L r = effectivePotentialFloor m κ L +
      (‖L‖^2/(2*m))*(r⁻¹-(circularBalanceRadius m κ L)⁻¹)^2 := by
  rw [effectivePotential,effectivePotentialFloor,inverse_balance_value]
  field_simp [hm.ne',hr.ne',norm_ne_zero_iff.mpr hL]
  ring

theorem effectivePotential_floor_sharp {m κ : ℝ} (hm : 0 < m) (hκ : κ < 0)
    {L : Position} (hL : L ≠ 0) :
    effectivePotential m κ L (circularBalanceRadius m κ L) = effectivePotentialFloor m κ L := by
  rw [effectivePotential_completedSquare hm (circularBalanceRadius_pos hm hκ hL) κ hL,
    sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,add_zero]

theorem effectivePotential_atLeastFloor {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (κ : ℝ)
    {L : Position} (hL : L ≠ 0) :
    effectivePotentialFloor m κ L ≤ effectivePotential m κ L r := by
  rw [effectivePotential_completedSquare hm hr κ hL]
  have hW : 0 ≤ (‖L‖^2/(2*m))*(r⁻¹-(circularBalanceRadius m κ L)⁻¹)^2 := by positivity
  linarith

theorem effectivePotential_floor_equality_iff {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (κ : ℝ)
    {L : Position} (hL : L ≠ 0) :
    effectivePotential m κ L r = effectivePotentialFloor m κ L ↔ r = circularBalanceRadius m κ L := by
  have hA : 0 < ‖L‖^2/(2*m) :=
    div_pos (pow_pos (norm_pos_iff.mpr hL) 2) (by positivity)
  rw [effectivePotential_completedSquare hm hr κ hL]
  constructor
  · intro hv
    have hmulsq : (‖L‖^2/(2*m))*(r⁻¹-(circularBalanceRadius m κ L)⁻¹)^2 = 0 := by
      linarith
    have hsq := (mul_eq_zero.mp hmulsq).resolve_left hA.ne'
    exact inv_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · intro hv
    rw [hv,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,add_zero]

/-- With zero actual radial speed at the balance radius, conservation
in the very same clock forces both the radial kinetic square and the
potential difference square to vanish at every time in the window. -/
theorem actual_balanced_radial_squares_vanish {m κ : ℝ} {s : Set ℝ}
    {q p : ℝ → Position} (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0)
    (hs : IsOpen s) (hc : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (hbal : ‖q t₀‖ = circularBalanceRadius m κ (angularMomentum (q t₀) (p t₀)))
    (hzero : deriv (fun u ↦ ‖q u‖) t₀ = 0) :
    ∀ t ∈ s, ‖q t‖ = circularBalanceRadius m κ (angularMomentum (q t₀) (p t₀)) ∧
      deriv (fun u ↦ ‖q u‖) t = 0 := by
  let L := angularMomentum (q t₀) (p t₀)
  let R := circularBalanceRadius m κ L
  have hA : 0 < ‖L‖^2/(2*m) :=
    div_pos (pow_pos (norm_pos_iff.mpr hL) 2) (by have := h.mass_pos; positivity)
  have he₀ := actual_radial_energy_at h hs hc ht₀ ht₀
  rw [hzero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_div,zero_add,hbal,
    effectivePotential_floor_sharp h.mass_pos hκ hL] at he₀
  intro t ht
  have hr := norm_pos_iff.mpr (h.avoids_collision t ht)
  have he := actual_radial_energy_at h hs hc ht ht₀
  rw [← he₀,effectivePotential_completedSquare h.mass_pos hr κ hL] at he
  let v := deriv (fun u ↦ ‖q u‖) t
  have hsum : m*v^2/2 + (‖L‖^2/(2*m))*(‖q t‖⁻¹-R⁻¹)^2 = 0 := by
    change m*v^2/2 + (effectivePotentialFloor m κ L +
      (‖L‖^2/(2*m))*(‖q t‖⁻¹-R⁻¹)^2) = effectivePotentialFloor m κ L at he
    linarith
  have hK : 0 ≤ m*v^2/2 := by have := h.mass_pos; positivity
  have hW : 0 ≤ (‖L‖^2/(2*m))*(‖q t‖⁻¹-R⁻¹)^2 :=
    mul_nonneg hA.le (sq_nonneg _)
  have hz := (add_eq_zero_iff_of_nonneg hK hW).mp hsum
  have hradius : ‖q t‖ = R :=
    inv_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz.2).resolve_left hA.ne')))
  have hk : m*v^2 = 0 := (div_eq_zero_iff.mp hz.1).resolve_right (by norm_num)
  exact ⟨hradius,sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left h.mass_pos.ne')⟩

/-- Literal subset of the ambient Euclidean space: sphere about the
force center intersected with the actual conserved orthogonal plane. -/
def actualCircleInOrbitPlane (L : Position) (r : ℝ) : Set Position :=
  (orbitPlane L : Set Position) ∩ Metric.sphere (0 : Position) r

/-- The original supplied position path lies in a nonempty
fixed circle of positive radius in a genuine two-dimensional plane.
No coverage, flow-period, or existence claim is made. -/
theorem actual_balanced_position_contained_in_fixed_circle {m κ : ℝ} {s : Set ℝ}
    {q p : ℝ → Position} (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0)
    (hs : IsOpen s) (hc : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (hbal : ‖q t₀‖ = circularBalanceRadius m κ (angularMomentum (q t₀) (p t₀)))
    (hzero : deriv (fun u ↦ ‖q u‖) t₀ = 0) :
    let L := angularMomentum (q t₀) (p t₀)
    let R := circularBalanceRadius m κ L
    let C := actualCircleInOrbitPlane L R
    0 < R ∧ Module.finrank ℝ (orbitPlane L) = 2 ∧ C.Nonempty ∧ MapsTo q s C := by
  let L := angularMomentum (q t₀) (p t₀)
  let R := circularBalanceRadius m κ L
  let C := actualCircleInOrbitPlane L R
  have hP := actual_orbit_lies_in_fixed_plane h hs hc ht₀ hL
  have hR := actual_balanced_radial_squares_vanish h hκ hs hc ht₀ hL hbal hzero
  have hm : MapsTo q s C := by
    intro t ht
    refine ⟨(hP.2 t ht).1,?_⟩
    rw [Metric.mem_sphere,dist_eq_norm,sub_zero]
    exact (hR t ht).1
  exact ⟨circularBalanceRadius_pos h.mass_pos hκ hL,hP.1,⟨q t₀,hm ht₀⟩,hm⟩

#print axioms effectivePotential_completedSquare
#print axioms effectivePotential_floor_sharp
#print axioms effectivePotential_atLeastFloor
#print axioms effectivePotential_floor_equality_iff
#print axioms actual_balanced_radial_squares_vanish
#print axioms actual_balanced_position_contained_in_fixed_circle
end CannasHarness.Chapter19ActualKeplerBalancedCircle
