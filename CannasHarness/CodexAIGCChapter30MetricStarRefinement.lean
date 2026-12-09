import CannasHarness.CodexAIGCChapter30GlobalCechAddGroup

/-! Point-indexed star refinements of open covers in pseudometric spaces. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Metric

namespace CannasHarness.Smooth.Ch30Chern
variable {B I : Type*} [PseudoMetricSpace B]

def starRadii (U : I → Set B) (x : B) : Set ℝ :=
  {s | 0 ≤ s ∧ s ≤ 1 ∧ ∃ i, ball x s ⊆ U i}

def starRadius (U : I → Set B) (x : B) : ℝ := sSup (starRadii U x)

private theorem starRadii_bdd (U : I → Set B) (x : B) : BddAbove (starRadii U x) :=
  ⟨1, fun _ hs => hs.2.1⟩

private theorem starRadii_pos (U : I → Set B) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (x : B) :
    ∃ s ∈ starRadii U x, 0 < s := by
  obtain ⟨i, hi⟩ := hcover x
  obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.mp (hU i) x hi
  refine ⟨min e 1, ⟨le_of_lt (lt_min he zero_lt_one), min_le_right _ _, i, ?_⟩,
    lt_min he zero_lt_one⟩
  exact (ball_subset_ball (min_le_left _ _)).trans hs

theorem starRadius_pos (U : I → Set B) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (x : B) : 0 < starRadius U x := by
  obtain ⟨s, hs, hp⟩ := starRadii_pos U hU hcover x
  exact hp.trans_le (le_csSup (starRadii_bdd U x) hs)

theorem starRadius_le_add_dist (U : I → Set B) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (y z : B) :
    starRadius U y ≤ starRadius U z + dist y z := by
  obtain ⟨s, hs, _⟩ := starRadii_pos U hU hcover y
  apply csSup_le ⟨s,hs⟩
  intro t ht
  by_cases htd : t ≤ dist y z
  · have := starRadius_pos U hU hcover z
    linarith
  · have hz : t - dist y z ∈ starRadii U z := by
      obtain ⟨_, hle, i, hi⟩ := ht
      refine ⟨by linarith, by linarith [dist_nonneg (x := y) (y := z)], i, fun w hw => ?_⟩
      apply hi
      rw [mem_ball] at hw ⊢
      have htri := dist_triangle w z y
      rw [dist_comm z y] at htri
      linarith
    have hl := le_csSup (starRadii_bdd U z) hz
    change t - dist y z ≤ starRadius U z at hl
    linarith

theorem starRadius_lipschitz (U : I → Set B) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) : LipschitzWith 1 (starRadius U) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have h₁ := starRadius_le_add_dist U hU hcover y z
  have h₂ := starRadius_le_add_dist U hU hcover z y
  rw [dist_comm z y] at h₂
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Point-indexed star refinement, with radius r/8, of any given open cover. -/
theorem exists_pointOpenCover_starRefinement (U : I → Set B) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ V : PointOpenCover B, V.opens = (fun y => ball y (starRadius U y / 8)) ∧
      ∀ y, ∃ i, ∀ z, (V.opens y ∩ V.opens z).Nonempty → V.opens z ⊆ U i := by
  let V : PointOpenCover B := ⟨fun y => ball y (starRadius U y / 8), fun _ => isOpen_ball,
    fun y => mem_ball_self (div_pos (starRadius_pos U hU hcover y) (by norm_num))⟩
  refine ⟨V,rfl,fun y => ?_⟩
  have hy := starRadius_pos U hU hcover y
  have hsmall : starRadius U y / 2 < sSup (starRadii U y) := by
    change starRadius U y / 2 < starRadius U y
    linarith
  obtain ⟨p, hp, _⟩ := starRadii_pos U hU hcover y
  obtain ⟨t, ht, hyt⟩ := exists_lt_of_lt_csSup ⟨p, hp⟩ hsmall
  obtain ⟨_, _, i, hi⟩ := ht
  refine ⟨i,fun z hz w hw => hi ?_⟩
  obtain ⟨v,hvy,hvz⟩ := hz
  change dist v y < starRadius U y / 8 at hvy
  change dist v z < starRadius U z / 8 at hvz
  change dist w z < starRadius U z / 8 at hw
  have h₁ := dist_triangle y v z
  rw [dist_comm y v] at h₁
  have hl := starRadius_le_add_dist U hU hcover z y
  rw [dist_comm z y] at hl
  have h₂ : dist y z < 2 * starRadius U y / 7 := by linarith
  have h₃ := dist_triangle w z y
  rw [dist_comm z y] at h₃
  change dist w y < t
  linarith

#print axioms starRadius_pos
#print axioms starRadius_lipschitz
#print axioms exists_pointOpenCover_starRefinement
end CannasHarness.Smooth.Ch30Chern
