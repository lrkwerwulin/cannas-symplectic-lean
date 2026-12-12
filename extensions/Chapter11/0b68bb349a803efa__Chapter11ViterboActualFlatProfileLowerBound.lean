import CannasHarness.Chapter11ViterboActualFlatGaugeHamiltonian

/-! A genuine positive radial gauge on the compact unit sphere gives
an actual quadratic lower Hamiltonian bound, with coefficient growing
without bound as the profile slope grows. The exact plateau minimum
is zero. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology Metric Module
open scoped NNReal ContDiff Manifold RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualFlatProfileLowerBound
open Ch11ViterboActualSphereGauge Ch11ViterboActualSmoothPlateauProfile
  Ch11ViterboActualFlatGaugeHamiltonian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E=n+1)]
local notation "S" => Metric.sphere (0:E) 1
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

omit [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E=n+1)] in
theorem actual_viterbo_flat_gauge_minimum_zero (r : S→ℝ) (a : ℝ) (ha : 0<a) :
    actualViterboFlatGaugeHamiltonian r a 0=0 ∧
      ∀x,0≤actualViterboFlatGaugeHamiltonian r a x := by
  constructor
  · exact actual_viterbo_flat_profile_zero a (by simp [actualViterboSphereGauge])
  · intro x
    by_cases hx : actualViterboSphereGauge r x≤1
    · change 0≤actualViterboFlatRadialProfile a (actualViterboSphereGauge r x)
      rw [actual_viterbo_flat_profile_zero a hx]
    · exact (actual_viterbo_flat_profile_pos a ha (lt_of_not_ge hx)).le

theorem actual_viterbo_flat_gauge_quadratic_lower_bound
    (r : S→ℝ) (hr : ∀p,0<r p) (hR : ContMDiff IV IR ∞ r) :
    ∃ M : ℝ,0<M ∧ ∀a : ℝ,0<a→∀x,
      (a/M^2)*‖x‖^2-2*a≤actualViterboFlatGaugeHamiltonian r a x := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨b,hb⟩ := (isCompact_univ : IsCompact (univ : Set S)).bddAbove_image
    hR.continuous.continuousOn
  let M := max 1 b
  have hM : 0<M := zero_lt_one.trans_le (le_max_left _ _)
  have hRmax (p : S) : r p≤M := (hb (mem_image_of_mem r (mem_univ p))).trans (le_max_right _ _)
  have hG (x : E) : ‖x‖^2/M^2≤actualViterboSphereGauge r x := by
    by_cases hx : x=0
    · subst x
      simp [actualViterboSphereGauge]
    · rw [actualViterboSphereGauge,dif_pos hx,←div_pow]
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hM.le)
        (div_le_div_of_nonneg_left (norm_nonneg _) (hr _) (hRmax _)) _
  refine ⟨M,hM,?_⟩
  intro a ha x
  let g := actualViterboSphereGauge r x
  have hh : a*g-2*a≤actualViterboFlatRadialProfile a g := by
    by_cases hx : 2≤g
    · rw [actual_viterbo_flat_profile_exact_tail a hx]
      have h2 : 0<actualViterboFlatRadialProfile a 2 := actual_viterbo_flat_profile_pos a ha (by norm_num)
      linarith only [h2]
    · have h2 := mul_le_mul_of_nonneg_left (le_of_not_ge hx) ha.le
      have h0 := (actual_viterbo_flat_gauge_minimum_zero r a ha).2 x
      change 0≤actualViterboFlatRadialProfile a g at h0
      linarith only [h2,h0]
  calc
    (a/M^2)*‖x‖^2-2*a=a*(‖x‖^2/M^2)-2*a := by ring
    _ ≤ a*g-2*a := sub_le_sub_right (mul_le_mul_of_nonneg_left (hG x) ha.le) _
    _ ≤ actualViterboFlatGaugeHamiltonian r a x := hh

#print axioms actual_viterbo_flat_gauge_quadratic_lower_bound
end CannasHarness.Smooth.Ch11ViterboActualFlatProfileLowerBound
