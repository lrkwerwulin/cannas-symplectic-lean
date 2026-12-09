import CannasHarness.CodexAIGCUnnumbered29SmoothAtlas
import CannasHarness.CodexAIGCUnnumbered29ResidualChart
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The moment boundary in the actual Delzant vertex atlas

Cannas da Silva §30. The actual frontier preimage in each vertex chart
is the union of the retained coordinate zero hyperplanes intersected
with the open target, so it is null for coordinate Lebesgue volume.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Set Filter Topology MeasureTheory ChartedSpace
open scoped BigOperators

variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

/-- A point with every defining slack strictly positive is interior. -/
theorem ch30StrictSlacks_mem_interior (x : Fin n → ℝ)
    (hx : ∀ i, dualProjection v x i < bounds i) :
    x ∈ interior (halfspacePolytope v bounds) := by
  let S : Set (Fin n → ℝ) := ⋂ i : Fin d, {y | dualProjection v y i < bounds i}
  have hS : IsOpen S := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt _ continuous_const
    unfold dualProjection
    exact continuous_finset_sum _ (fun j _ ↦ (continuous_apply j).mul continuous_const)
  have hsub : S ⊆ halfspacePolytope v bounds := by
    intro y hy i
    have hh : dualProjection v y i < bounds i := Set.mem_iInter.mp hy i
    exact hh.le
  exact interior_maximal hsub hS (Set.mem_iInter.mpr hx)

/-- The primitive normals of the literal facet presentation are nonzero. -/
theorem ch30FacetNormal_ne_zero (hF : IsFacetPresentation v bounds) (i : Fin d) :
    v i ≠ 0 := by
  intro hi
  have h := hF.2.2 i 0 ⟨0, by simpa using hi⟩
  omega

/-- An active row with a nonzero normal prevents interior membership. -/
theorem ch30ActiveRow_not_mem_interior (x : Fin n → ℝ) (i : Fin d)
    (hv : v i ≠ 0) (hx : dualProjection v x i = bounds i) :
    x ∉ interior (halfspacePolytope v bounds) := by
  let z : Fin n → ℝ := fun j ↦ (v i j : ℝ)
  have hz : ∃ j, z j ≠ 0 := by
    by_contra! hh
    apply hv
    funext j
    have h := hh j
    change (v i j : ℝ) = 0 at h
    exact_mod_cast h
  have hpos : 0 < dualProjection v z i := by
    obtain ⟨j, hj⟩ := hz
    unfold dualProjection
    apply Finset.sum_pos' _ ⟨j, Finset.mem_univ j, ?_⟩
    · intro k _
      change 0 ≤ z k * z k
      exact mul_self_nonneg _
    · change 0 < z j * z j
      exact mul_self_pos.mpr hj
  intro hu
  let line : ℝ → (Fin n → ℝ) := fun t ↦ x + t • z
  have hline : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), line t ∈ interior (halfspacePolytope v bounds) := by
    apply hline.continuousAt
    simpa [line] using isOpen_interior.mem_nhds hu
  have hlt : ∀ᶠ t : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htP⟩ := (hlt.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have hle := (interior_subset htP : line t ∈ halfspacePolytope v bounds) i
  have hsum : dualProjection v (line t) i =
      dualProjection v x i + t * dualProjection v z i := by
    simp only [line, dualProjection, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  change dualProjection v (line t) i ≤ bounds i at hle
  rw [hsum, hx] at hle
  linarith [mul_pos ht hpos]

/-- At a feasible moment value, boundary means that some actual facet
equation is active. -/
theorem ch30MomentPolytope_frontier_iff (hF : IsFacetPresentation v bounds)
    (x : Fin n → ℝ) (hx : x ∈ halfspacePolytope v bounds) :
    x ∈ frontier (halfspacePolytope v bounds) ↔ ∃ i, dualProjection v x i = bounds i := by
  constructor
  · intro hfr
    by_contra! hn
    have hs : ∀ i, dualProjection v x i < bounds i := fun i ↦ lt_of_le_of_ne (hx i) (hn i)
    exact hfr.2 (ch30StrictSlacks_mem_interior x hs)
  · rintro ⟨i,hi⟩
    exact ⟨subset_closure hx, ch30ActiveRow_not_mem_interior x i (ch30FacetNormal_ne_zero hF i) hi⟩

/-- The boundary moment condition in an actual vertex chart is exactly the
vanishing of at least one retained complex coordinate. -/
theorem ch30MomentBoundary_vertexChart_iff
    (hF : IsFacetPresentation v bounds) (hs : Function.Surjective (ch28RealProjection v))
    (c : Ch29VertexChartData v bounds) (p : ch29KernelOrbitQuotient v bounds)
    (hp : p ∈ (ch29VertexPartialHomeomorph c).source) :
    ch29OrbitQuotientMoment v bounds hs p ∈ frontier (halfspacePolytope v bounds) ↔
      ∃ i, ch29VertexPartialHomeomorph c p i = 0 := by
  have hp' : p ∈ ch29VertexQuotientPatch v bounds c.face := by
    rw [ch29VertexPartialHomeomorph_source] at hp
    exact hp
  let e := ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec
  let w := e ⟨p,hp'⟩
  have ewp : (e.symm w).1 = p := congrArg Subtype.val (e.symm_apply_apply ⟨p,hp'⟩)
  have hx := ch29OrbitQuotientMoment_fillClass v bounds c.face c.basis c.basis_spec hs w
  change ch29OrbitQuotientMoment v bounds hs (e.symm w).1 =
    ch29SliceMomentPoint v bounds c.face c.basis c.basis_spec w.1 at hx
  rw [ewp] at hx
  have hm : ch29OrbitQuotientMoment v bounds hs p ∈ halfspacePolytope v bounds := by
    rw [← ch29OrbitQuotientMoment_range v bounds hs]
    exact ⟨p,rfl⟩
  rw [ch30MomentPolytope_frontier_iff hF _ hm, hx,
    ch29VertexPartialHomeomorph_apply c p hp']
  constructor
  · rintro ⟨j,hj⟩
    have hjR : j ∈ range c.face := by
      by_contra h
      exact (w.2 j h).ne hj
    obtain ⟨i,rfl⟩ := hjR
    rw [ch29SliceMomentPoint_spec] at hj
    have hz : ‖w.1 i‖ ^ 2 = 0 := by
      have hmul : Real.pi * ‖w.1 i‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left Real.pi_ne_zero
    exact ⟨i, norm_eq_zero.mp (sq_eq_zero_iff.mp hz)⟩
  · rintro ⟨i,hi⟩
    refine ⟨c.face i, ?_⟩
    rw [ch29SliceMomentPoint_spec]
    change w.1 i = 0 at hi
    simp [hi]

/-- Exact equality of the boundary chart locus and the retained zero
hyperplanes restricted to the chart's actual open target. -/
theorem ch30MomentBoundary_vertexChart_eq_zeroHyperplanes
    (hF : IsFacetPresentation v bounds) (hs : Function.Surjective (ch28RealProjection v))
    (c : Ch29VertexChartData v bounds) :
    {w : Fin n → ℂ | w ∈ (ch29VertexPartialHomeomorph c).target ∧
      ch29OrbitQuotientMoment v bounds hs ((ch29VertexPartialHomeomorph c).symm w) ∈
        frontier (halfspacePolytope v bounds)} =
      (ch29VertexPartialHomeomorph c).target ∩ ⋃ i : Fin n, {w | w i = 0} := by
  let C := ch29VertexPartialHomeomorph c
  ext w
  change (w ∈ C.target ∧ _) ↔ w ∈ C.target ∧ _
  constructor
  · rintro ⟨hw,hp⟩
    obtain ⟨i,hi⟩ := (ch30MomentBoundary_vertexChart_iff hF hs c
      (C.symm w) (C.map_target hw)).mp hp
    change C (C.symm w) i = 0 at hi
    rw [C.right_inv hw] at hi
    exact ⟨hw, Set.mem_iUnion.mpr ⟨i,hi⟩⟩
  · rintro ⟨hw,hp⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    refine ⟨hw, (ch30MomentBoundary_vertexChart_iff hF hs c
      (C.symm w) (C.map_target hw)).mpr ⟨i,?_⟩⟩
    change C (C.symm w) i = 0
    rw [C.right_inv hw]
    exact hi

/-- The genuine boundary preimage is covered by the zero-coordinate
loci in the actual vertex atlas. -/
theorem ch30MomentBoundary_vertexAtlas_cover
    (hD : IsDelzant (halfspacePolytope v bounds))
    (hF : IsFacetPresentation v bounds) (hs : Function.Surjective (ch28RealProjection v))
    (p : ch29KernelOrbitQuotient v bounds) :
    ch29OrbitQuotientMoment v bounds hs p ∈ frontier (halfspacePolytope v bounds) ↔
      ∃ c : Ch29VertexChartData v bounds,
        p ∈ (ch29VertexPartialHomeomorph c).source ∧
          ∃ i, ch29VertexPartialHomeomorph c p i = 0 := by
  letI := ch29VertexChartedSpace hD hF
  constructor
  · intro hp
    have h := chart_mem_atlas (Fin n → ℂ) p
    obtain ⟨c,hc⟩ := h
    have hpC : p ∈ (ch29VertexPartialHomeomorph c).source := by
      rw [hc]
      exact mem_chart_source _ _
    exact ⟨c,hpC,(ch30MomentBoundary_vertexChart_iff hF hs c p hpC).mp hp⟩
  · rintro ⟨c,hpC,hi⟩
    exact (ch30MomentBoundary_vertexChart_iff hF hs c p hpC).mpr hi

/-- Coordinate hyperplanes are null for actual product Lebesgue volume on
the complex coordinate vector space. -/
theorem ch30RetainedZeroHyperplanes_volume_zero :
    volume (⋃ i : Fin n, {w : Fin n → ℂ | w i = 0}) = 0 := by
  apply measure_iUnion_null
  intro i
  exact MeasureTheory.Measure.pi_hyperplane (fun _ : Fin n ↦ (volume : Measure ℂ)) i 0

/-- The actual boundary preimage, expressed in every vertex chart, is
Lebesgue null in that retained complex coordinate space. -/
theorem ch30MomentBoundary_vertexChart_volume_zero
    (hF : IsFacetPresentation v bounds) (hs : Function.Surjective (ch28RealProjection v))
    (c : Ch29VertexChartData v bounds) :
    volume {w : Fin n → ℂ | w ∈ (ch29VertexPartialHomeomorph c).target ∧
      ch29OrbitQuotientMoment v bounds hs ((ch29VertexPartialHomeomorph c).symm w) ∈
        frontier (halfspacePolytope v bounds)} = 0 := by
  rw [ch30MomentBoundary_vertexChart_eq_zeroHyperplanes hF hs c]
  exact measure_mono_null Set.inter_subset_right ch30RetainedZeroHyperplanes_volume_zero

#print axioms ch30MomentPolytope_frontier_iff
#print axioms ch30MomentBoundary_vertexChart_iff
#print axioms ch30MomentBoundary_vertexChart_eq_zeroHyperplanes
#print axioms ch30MomentBoundary_vertexAtlas_cover
#print axioms ch30RetainedZeroHyperplanes_volume_zero
#print axioms ch30MomentBoundary_vertexChart_volume_zero

end CannasHarness.Delzant
