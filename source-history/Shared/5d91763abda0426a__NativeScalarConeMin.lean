import CannasHarness.NativeDiagonalConvexity

noncomputable section
open Set Filter Topology
namespace CannasHarness.NativeScalarConeMin
open NativeConicSparse NativeWeightedTransfer NativeWeightedSingularChart NativeWeightedRadialGerm

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A centered exact cone germ detects local minima of a linear component.
The converse extracts arbitrarily small positive multiples of every
cone vector, so the conclusion concerns the whole cone. -/
theorem localMinimum_iff_nonnegative_on_cone
    {f : X → E} (hf : Continuous f) (x : X) (C : Set E)
    (hscale : ∀ (t : ℝ), 0 ≤ t → ∀ y ∈ C, t • y ∈ C)
    (hChart : ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧
        ∀ᶠ y in 𝓝 (0 : E), f x + y ∈ f '' B ↔ y ∈ C)
    (l : E →L[ℝ] ℝ) :
    (∀ᶠ y in 𝓝 x, l (f x) ≤ l (f y)) ↔ ∀ v ∈ C, 0 ≤ l v := by
  constructor
  · intro hmin v hv
    obtain ⟨U,hU,hUo,hxU⟩ := mem_nhds_iff.mp hmin
    obtain ⟨B,_,_,hBU,hg⟩ := hChart U hUo hxU
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 (0 : ℝ)) (𝓝 (0 : E)) := by
      simpa only [id_eq,zero_smul] using
        (continuous_id.smul continuous_const : Continuous (fun t : ℝ => t • v)).continuousAt.tendsto
          (x := (0 : ℝ))
    have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • v ∈ C → f x + t • v ∈ f '' B :=
      (ht.eventually (hg.mono fun _ p => p.mpr)).filter_mono nhdsWithin_le_nhds
    have htpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t,hm,ht'⟩ := (hp.and htpos).exists
    obtain ⟨z,hz,he⟩ := hm (hscale t ht'.le v hv)
    have hh : l (f x) ≤ l (f z) := hU (hBU hz)
    rw [he,map_add,map_smul,smul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * l v) ht'
  · intro hpos
    obtain ⟨B,hBo,hxB,_,hg⟩ := hChart univ isOpen_univ (mem_univ x)
    have ht : Tendsto (fun y => f y - f x) (𝓝 x) (𝓝 (0 : E)) := by
      simpa only [sub_self] using (hf.sub (continuous_const (y := f x))).continuousAt.tendsto
        (x := x)
    filter_upwards [ht.eventually hg,hBo.mem_nhds hxB] with y hy hB
    have hv : f y - f x ∈ C := hy.mp <| by
      have hh : f x + (f y - f x) = f y := by abel
      rw [hh]
      exact mem_image_of_mem _ hB
    have hh := hpos _ hv
    rwa [map_sub,sub_nonneg] at hh

/-- Linear positivity on the finitely generated cone is equivalent to
positivity on its actual list of weights. -/
theorem nonnegative_on_finiteWeightCone_iff {ι : Type*} [Fintype ι]
    (w : ι → E) (l : E →L[ℝ] ℝ) :
    (∀ y ∈ finiteWeightCone w, 0 ≤ l y) ↔ ∀ i, 0 ≤ l (w i) := by
  classical
  constructor
  · intro h i
    apply h (w i)
    refine ⟨fun j => if j = i then 1 else 0,fun j => by by_cases hji : j = i <;> simp [hji],?_⟩
    simp [Finset.sum_ite_eq']
  · intro h y hy
    obtain ⟨a,ha,rfl⟩ := hy
    rw [map_sum]
    exact Finset.sum_nonneg fun i _ => by
      rw [map_smul,smul_eq_mul]
      exact mul_nonneg (ha i) (h i)

/-- In an actual diagonal chart the scalar criterion reads: all visible
linear coefficients vanish, and all zero-coordinate weights are nonnegative. -/
theorem localMinimum_iff_signed_chart_weights [FiniteDimensional ℝ E]
    {f : X → E} (hf : Continuous f) {x : X} (d : DiagonalChartAt f x)
    (l : E →L[ℝ] ℝ) :
    (∀ᶠ y in 𝓝 x, l (f x) ≤ l (f y)) ↔
      (∀ i, l (visibleWeights (d.coord x) d.weight i) = 0) ∧
      (∀ j, 0 ≤ l (vanishingWeights (d.coord x) d.weight j)) := by
  let u := visibleWeights (d.coord x) d.weight
  let w := vanishingWeights (d.coord x) d.weight
  have hh := localMinimum_iff_nonnegative_on_cone hf x d.cone
    (fun _ ht _ hv => NativeDiagonalConvexity.finiteWeightCone_smul _ ht hv)
    (fun U hU hx => by
      obtain ⟨B,hBo,hxB,hBU,_,hg⟩ := d.neighborhoods hU hx
      exact ⟨B,hBo,hxB,hBU,hg⟩) l
  rw [hh]
  change (∀ y ∈ finiteWeightCone (signedWeights u w), 0 ≤ l y) ↔
    (∀ i, l (u i) = 0) ∧ (∀ j, 0 ≤ l (w j))
  rw [nonnegative_on_finiteWeightCone_iff]
  constructor
  · intro h
    refine ⟨fun i => le_antisymm ?_ (h (Sum.inl (Sum.inl i))), fun j => h (Sum.inr j)⟩
    have hn := h (Sum.inl (Sum.inr i))
    change 0 ≤ l (-u i) at hn
    rwa [map_neg,neg_nonneg] at hn
  · rintro ⟨hu,hw⟩ (ij | j)
    · rcases ij with i | i
      · change 0 ≤ l (u i)
        rw [hu]
      · change 0 ≤ l (-u i)
        rw [map_neg,hu,neg_zero]
    · exact hw j

end CannasHarness.NativeScalarConeMin
