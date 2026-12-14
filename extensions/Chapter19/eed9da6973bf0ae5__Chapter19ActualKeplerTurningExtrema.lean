import CannasHarness.Chapter19ActualKeplerRadialAcceleration
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Isolated true radial turning extrema of the original §19.1
noncollision Kepler path, and the unique positive balance radius.
The balanced instantaneous equation is not an orbit-existence or
uniqueness statement. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section
open Set Filter
open scoped Topology
namespace CannasHarness.Chapter19ActualKeplerTurningExtrema
open Chapter19ActualInverseSquarePotential Chapter19ActualKeplerAngularMomentum
  Chapter19ActualKeplerRadialAcceleration

/-- Relative to the given open clock window, the central radius is
strictly ordered against every distinct nearby time, and no such
nearby time is another radial turning point. The usual strict
minimum uses r(t)<r(u); the maximum reverses that order. -/
def StrictIsolatedTurning (r : ℝ → ℝ) (s : Set ℝ) (t : ℝ)
    (order : ℝ → ℝ → Prop) : Prop :=
  ∃ a b : ℝ, t ∈ Ioo a b ∧ Ioo a b ⊆ s ∧
    ∀ u ∈ Ioo a b, u ≠ t → order (r t) (r u) ∧ deriv r u ≠ 0

private theorem strictly_min_from_positive_second {f : ℝ → ℝ} {s : Set ℝ} {t A : ℝ}
    (hs : IsOpen s) (ht : t ∈ s) (hdf : ∀ u ∈ s, DifferentiableAt ℝ f u)
    (hzero : deriv f t = 0) (hd : HasDerivAt (deriv f) A t) (hA : 0 < A) :
    StrictIsolatedTurning f s t (· < ·) := by
  have he : ∀ᶠ u in 𝓝[≠] t, 0 < slope (deriv f) t u :=
    hd.tendsto_slope.eventually (Ioi_mem_nhds hA)
  have hp : ∀ᶠ u in 𝓝 t, u ≠ t → 0 < slope (deriv f) t u := by
    simpa using (eventually_nhdsWithin_iff.mp he)
  have hs' : ∀ᶠ u in 𝓝 t, u ∈ s := hs.mem_nhds ht
  have hw : {u | u ∈ s ∧ (u ≠ t → 0 < slope (deriv f) t u)} ∈ 𝓝 t :=
    hs'.and hp
  obtain ⟨a,b,hab,hJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp hw
  have hF {u : ℝ} (hu : u ∈ Ioo a b) (hut : u ≠ t) :
      0 < deriv f u / (u-t) := by
    have H := (hJ hu).2 hut
    rwa [slope_def_field,hzero,sub_zero] at H
  have hneg {u : ℝ} (hu : u ∈ Ioo a b) (hut : u < t) : deriv f u < 0 := by
    have H := (lt_div_iff_of_neg (sub_neg.mpr hut)).mp (hF hu hut.ne)
    simpa using H
  have hpos {u : ℝ} (hu : u ∈ Ioo a b) (htu : t < u) : 0 < deriv f u := by
    have H := (lt_div_iff₀ (sub_pos.mpr htu)).mp (hF hu htu.ne')
    simpa using H
  refine ⟨a,b,hab,fun _ hu ↦ (hJ hu).1,?_⟩
  intro u hu hut
  rcases lt_or_gt_of_ne hut with hlt|hgt
  · have hsub : Icc u t ⊆ Ioo a b :=
      fun _ hx ↦ ⟨hu.1.trans_le hx.1,hx.2.trans_lt hab.2⟩
    have hC : ContinuousOn f (Icc u t) :=
      fun _ hx ↦ (hdf _ (hJ (hsub hx)).1).continuousAt.continuousWithinAt
    have hD : DifferentiableOn ℝ f (Ioo u t) :=
      fun _ hx ↦ (hdf _ (hJ (hsub (Ioo_subset_Icc_self hx))).1).differentiableWithinAt
    obtain ⟨c,hc,heq⟩ := exists_deriv_eq_slope f hlt hC hD
    have hNc := hneg (hsub (Ioo_subset_Icc_self hc)) hc.2
    rw [heq] at hNc
    have hNu := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hNc
    exact ⟨by linarith, (hneg hu hlt).ne⟩
  · have hsub : Icc t u ⊆ Ioo a b :=
      fun _ hx ↦ ⟨hab.1.trans_le hx.1,hx.2.trans_lt hu.2⟩
    have hC : ContinuousOn f (Icc t u) :=
      fun _ hx ↦ (hdf _ (hJ (hsub hx)).1).continuousAt.continuousWithinAt
    have hD : DifferentiableOn ℝ f (Ioo t u) :=
      fun _ hx ↦ (hdf _ (hJ (hsub (Ioo_subset_Icc_self hx))).1).differentiableWithinAt
    obtain ⟨c,hc,heq⟩ := exists_deriv_eq_slope f hgt hC hD
    have hPc := hpos (hsub (Ioo_subset_Icc_self hc)) hc.1
    rw [heq] at hPc
    have hPu := (lt_div_iff₀ (sub_pos.mpr hgt)).mp hPc
    exact ⟨by linarith, (hpos hu hgt).ne'⟩

private theorem strictly_max_from_negative_second {f : ℝ → ℝ} {s : Set ℝ} {t A : ℝ}
    (hs : IsOpen s) (ht : t ∈ s) (hdf : ∀ u ∈ s, DifferentiableAt ℝ f u)
    (hzero : deriv f t = 0) (hd : HasDerivAt (deriv f) A t) (hA : A < 0) :
    StrictIsolatedTurning f s t (· > ·) := by
  have hz : deriv (-f) t = 0 := by rw [deriv.neg,hzero,neg_zero]
  have hh : HasDerivAt (deriv (-f)) (-A) t := by
    rw [deriv.neg']
    exact hd.neg
  obtain ⟨a,b,hab,hsub,hJ⟩ := strictly_min_from_positive_second hs ht
    (fun u hu ↦ (hdf u hu).neg) hz hh (neg_pos.mpr hA)
  refine ⟨a,b,hab,hsub,?_⟩
  intro u hu hut
  have he := hJ u hu hut
  refine ⟨neg_lt_neg_iff.mp he.1,?_⟩
  intro hu0
  apply he.2
  rw [deriv.neg,hu0,neg_zero]

/-- For the actual path, positive radial acceleration classifies a
zero-speed state as a strict, isolated local minimum of physical radius. -/
theorem actual_positive_turning_acceleration_is_min {m κ : ℝ} {s : Set ℝ}
    {q p : ℝ → Position} (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s)
    (hc : IsPreconnected s) {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s)
    (hz : deriv (fun u ↦ ‖q u‖) t = 0)
    (hA : 0 < radialAcceleration m κ (angularMomentum (q t₀) (p t₀)) ‖q t‖) :
    StrictIsolatedTurning (fun u ↦ ‖q u‖) s t (· < ·) :=
  strictly_min_from_positive_second hs ht
    (fun _ hu ↦ (Chapter19ActualKeplerRadialEnergy.actual_radius_hasDerivAt h hu).differentiableAt)
    hz (actual_fixed_normal_radius_hasDerivAt h hs hc ht ht₀) hA

/-- Negative acceleration classifies the original point as a strict,
isolated local maximum, again in the actual unchanged clock. -/
theorem actual_negative_turning_acceleration_is_max {m κ : ℝ} {s : Set ℝ}
    {q p : ℝ → Position} (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s)
    (hc : IsPreconnected s) {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s)
    (hz : deriv (fun u ↦ ‖q u‖) t = 0)
    (hA : radialAcceleration m κ (angularMomentum (q t₀) (p t₀)) ‖q t‖ < 0) :
    StrictIsolatedTurning (fun u ↦ ‖q u‖) s t (· > ·) :=
  strictly_max_from_negative_second hs ht
    (fun _ hu ↦ (Chapter19ActualKeplerRadialEnergy.actual_radius_hasDerivAt h hu).differentiableAt)
    hz (actual_fixed_normal_radius_hasDerivAt h hs hc ht ht₀) hA

theorem actual_nonzero_turning_classification {m κ : ℝ} {s : Set ℝ}
    {q p : ℝ → Position} (h : IsTrajectoryOn m κ s q p) (hs : IsOpen s)
    (hc : IsPreconnected s) {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s)
    (hz : deriv (fun u ↦ ‖q u‖) t = 0)
    (hA : radialAcceleration m κ (angularMomentum (q t₀) (p t₀)) ‖q t‖ ≠ 0) :
    let A := radialAcceleration m κ (angularMomentum (q t₀) (p t₀)) ‖q t‖
    (0 < A ∧ StrictIsolatedTurning (fun u ↦ ‖q u‖) s t (· < ·)) ∨
      (A < 0 ∧ StrictIsolatedTurning (fun u ↦ ‖q u‖) s t (· > ·)) := by
  rcases lt_or_gt_of_ne hA with hn|hp
  · exact Or.inr ⟨hn,actual_negative_turning_acceleration_is_max h hs hc ht ht₀ hz hn⟩
  · exact Or.inl ⟨hp,actual_positive_turning_acceleration_is_min h hs hc ht ht₀ hz hp⟩

/-- Unique positive zero-acceleration radius in the attractive,
nonzero-angular-momentum case; this defines a radius, not an orbit. -/
def circularBalanceRadius (m κ : ℝ) (L : Position) : ℝ := -‖L‖^2/(m*κ)

theorem circularBalanceRadius_pos {m κ : ℝ} (hm : 0 < m) (hκ : κ < 0)
    {L : Position} (hL : L ≠ 0) : 0 < circularBalanceRadius m κ L := by
  unfold circularBalanceRadius
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos (norm_pos_iff.mpr hL) 2))
    (mul_neg_of_pos_of_neg hm hκ)

theorem radial_sign_cut {m κ r : ℝ} (hm : 0 < m) (hκ : κ < 0)
    (hr : 0 < r) (L : Position) :
    (0 < radialAcceleration m κ L r ↔ r < circularBalanceRadius m κ L) ∧
    (radialAcceleration m κ L r = 0 ↔ r = circularBalanceRadius m κ L) ∧
    (radialAcceleration m κ L r < 0 ↔ circularBalanceRadius m κ L < r) := by
  let c : ℝ := -(m*κ)/(m^2*r^3)
  have hc : 0 < c := div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hm hκ))
    (mul_pos (pow_pos hm 2) (pow_pos hr 3))
  have hf : radialAcceleration m κ L r = c*(circularBalanceRadius m κ L-r) := by
    unfold radialAcceleration circularBalanceRadius c
    field_simp [hm.ne',hκ.ne,hr.ne']
    ring
  rw [hf]
  refine ⟨(mul_pos_iff_of_pos_left hc).trans sub_pos,?_⟩
  constructor
  · rw [mul_eq_zero,or_iff_right hc.ne',sub_eq_zero,eq_comm]
  · have he : c*(circularBalanceRadius m κ L-r) < c*0 ↔ circularBalanceRadius m κ L-r < 0 :=
      mul_lt_mul_iff_right₀ hc
    rwa [mul_zero,sub_neg] at he

theorem unique_positive_circular_balance {m κ : ℝ} (hm : 0 < m) (hκ : κ < 0)
    {L : Position} (hL : L ≠ 0) : ∃! r : ℝ, 0 < r ∧ radialAcceleration m κ L r = 0 := by
  have hb := circularBalanceRadius_pos hm hκ hL
  exact ⟨circularBalanceRadius m κ L,⟨hb,(radial_sign_cut hm hκ hb L).2.1.mpr rfl⟩,
    fun r hr ↦ (radial_sign_cut hm hκ hr.1 L).2.1.mp hr.2⟩

/-- Attractive turning cutoff on the original path and clock:
strict minimum below balance and strict maximum above. At equality
this asserts only instantaneous zero acceleration, not a circular orbit. -/
theorem actual_attractive_turning_cut {m κ : ℝ} {s : Set ℝ}
    {q p : ℝ → Position} (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s)
    (hc : IsPreconnected s) {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s)
    (hz : deriv (fun u ↦ ‖q u‖) t = 0) :
    let L := angularMomentum (q t₀) (p t₀)
    let rstar := circularBalanceRadius m κ L
    (‖q t‖ < rstar → StrictIsolatedTurning (fun u ↦ ‖q u‖) s t (· < ·)) ∧
    (rstar < ‖q t‖ → StrictIsolatedTurning (fun u ↦ ‖q u‖) s t (· > ·)) ∧
    (radialAcceleration m κ L ‖q t‖ = 0 ↔ ‖q t‖ = rstar) := by
  have he := radial_sign_cut h.mass_pos hκ (norm_pos_iff.mpr (h.avoids_collision t ht))
    (angularMomentum (q t₀) (p t₀))
  exact ⟨fun hu ↦ actual_positive_turning_acceleration_is_min h hs hc ht ht₀ hz (he.1.mpr hu),
    fun hu ↦ actual_negative_turning_acceleration_is_max h hs hc ht ht₀ hz (he.2.2.mpr hu),he.2.1⟩

#print axioms actual_positive_turning_acceleration_is_min
#print axioms actual_negative_turning_acceleration_is_max
#print axioms actual_nonzero_turning_classification
#print axioms radial_sign_cut
#print axioms unique_positive_circular_balance
#print axioms actual_attractive_turning_cut
end CannasHarness.Chapter19ActualKeplerTurningExtrema
