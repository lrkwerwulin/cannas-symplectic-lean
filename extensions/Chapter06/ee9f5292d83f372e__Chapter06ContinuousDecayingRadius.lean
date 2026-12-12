import CannasHarness.Chapter06PositiveLipschitzTubeRadius
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Metrizable.Uniformity

/-! A positive continuous radius subordinate to an arbitrary open
cover with local positive radius bounds, vanishing at infinity.
The decay uses a true compact exhaustion rather than a Euclidean norm
or a proper ambient distance, neither of which is assumed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology TopologicalSpace
open CannasHarness.Ch06PositiveLipschitzTubeRadius
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

theorem minorant_positive_of_locally_positive_budget {X : Type*} [MetricSpace X] (a : X → ℝ)
    (ha : ∀ x,0 ≤ a x) (x : X) {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ y in 𝓝 x, b ≤ a y) :
    0 < lipschitzMinorant a x := by
  obtain ⟨δ,hδ,hNear⟩ := Metric.eventually_nhds_iff.1 h
  refine (lt_min hb hδ).trans_le (le_csInf (coneBudget_nonempty a x) ?_)
  rintro _ ⟨y,rfl⟩
  by_cases hxy : dist y x < δ
  · exact (min_le_left _ _).trans ((hNear hxy).trans (le_add_of_nonneg_right dist_nonneg))
  · have hfar : δ ≤ dist x y := by
      rw [dist_comm]
      exact le_of_not_gt hxy
    exact (min_le_right _ _).trans (hfar.trans (le_add_of_nonneg_left (ha y)))

theorem exists_continuous_decaying_open_cover_radius {X ι : Type*}
    [TopologicalSpace X] [MetrizableSpace X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (U : ι → Set X) (r : ι → ℝ) (hU : ∀ j, IsOpen (U j))
    (hr : ∀ j, 0 < r j) (hC : ∀ x, ∃ j, x ∈ U j) :
    ∃ ε : X → ℝ, Continuous ε ∧ (∀ x, 0 < ε x) ∧
      Tendsto ε (cocompact X) (𝓝 0) ∧ ∀ x, ∃ j, x ∈ U j ∧ ε x < r j := by
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let K := CompactExhaustion.choice X
  let B (j : ι) (n : ℕ) : ℝ := min (min (r j) 1) (1 / ((n : ℝ) + 1))
  let A (x : X) : Set ℝ := {b | ∃ j n, x ∈ U j ∧ x ∈ interior (K n) ∧ b = B j n}
  let a (x : X) : ℝ := sSup (A x)
  have hB (j : ι) (n : ℕ) : 0 < B j n := lt_min (lt_min (hr j) zero_lt_one) (by positivity)
  have hB₁ (j : ι) (n : ℕ) : B j n ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hBᵣ (j : ι) (n : ℕ) : B j n ≤ r j := (min_le_left _ _).trans (min_le_left _ _)
  have hBₙ (j : ι) (n : ℕ) : B j n ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
  have hW (x : X) : ∃ j n, x ∈ U j ∧ x ∈ interior (K n) := by
    obtain ⟨j,hj⟩ := hC x
    obtain ⟨m,hm⟩ := K.exists_mem x
    exact ⟨j,m+1,hj,K.subset_interior_succ m hm⟩
  have hA (x : X) : (A x).Nonempty := by
    obtain ⟨j,n,hj,hn⟩ := hW x
    exact ⟨B j n,j,n,hj,hn,rfl⟩
  have hAb (x : X) : BddAbove (A x) := by
    refine ⟨1,?_⟩
    rintro b ⟨j,n,_,_,rfl⟩
    exact hB₁ j n
  have hBelow {x : X} {j : ι} {n : ℕ} (hx : x ∈ U j) (hn : x ∈ interior (K n)) :
      B j n ≤ a x := le_csSup (hAb x) ⟨j,n,hx,hn,rfl⟩
  have hLB (x : X) : ∃ b : ℝ, 0 < b ∧ ∀ᶠ y in 𝓝 x, b ≤ a y := by
    obtain ⟨j,n,hj,hn⟩ := hW x
    refine ⟨B j n,hB j n,?_⟩
    filter_upwards [(hU j).mem_nhds hj,isOpen_interior.mem_nhds hn] with y hy hym
    exact hBelow hy hym
  have ha (x : X) : 0 ≤ a x := by
    obtain ⟨j,n,hj,hn⟩ := hW x
    exact (hB j n).le.trans (hBelow hj hn)
  let ε (x : X) := lipschitzMinorant a x / 2
  have hε (x : X) : 0 < ε x := by
    obtain ⟨b,hb,hNear⟩ := hLB x
    exact half_pos (minorant_positive_of_locally_positive_budget a ha x hb hNear)
  have hεa (x : X) : ε x < a x := by
    have hp : 0 < lipschitzMinorant a x := (div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2)).1 (hε x)
    exact (half_lt_self hp).trans_le (minorant_le_budget a ha x)
  refine ⟨ε,(minorant_lipschitz a ha).continuous.div_const 2,hε,?_,?_⟩
  · apply tendsto_order.2
    constructor
    · intro b hb
      exact Eventually.of_forall fun x => hb.trans (hε x)
    · intro b hb
      obtain ⟨m,hm⟩ := exists_nat_one_div_lt hb
      have hmem : (K m)ᶜ ∈ cocompact X := mem_cocompact.2 ⟨K m,K.isCompact m,subset_rfl⟩
      filter_upwards [hmem] with x hx
      have hbound : a x ≤ 1 / ((m : ℝ) + 1) := by
        apply csSup_le (hA x)
        rintro _ ⟨j,n,_,hn,rfl⟩
        have hmn : m ≤ n := by
          by_contra hN
          exact hx (K.subset (le_of_lt (lt_of_not_ge hN)) (interior_subset hn))
        have hR : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (Nat.succ_le_succ hmn)
        exact (hBₙ j n).trans (one_div_le_one_div_of_le (by positivity) hR)
      exact ((hεa x).trans_le hbound).trans hm
  · intro x
    obtain ⟨b,⟨j,n,hj,_,rfl⟩,hb⟩ := exists_lt_of_lt_csSup (hA x) (hεa x)
    exact ⟨j,hj,hb.trans_le (hBᵣ j n)⟩

#print axioms minorant_positive_of_locally_positive_budget
#print axioms exists_continuous_decaying_open_cover_radius
end CannasHarness.Smooth.Ch06RiemannianCoordinates
