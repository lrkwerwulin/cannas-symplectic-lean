import CannasHarness.NativeScalarConeMin
import CannasHarness.NativeGlobalScalarMinimum

noncomputable section
open Set Filter Topology
namespace CannasHarness.NativeScalarGlobalCharts
open NativeDelzant NativeWeightedSingularChart NativeWeightedTransfer NativeScalarConeMin
open NativeLocalConeGlobal NativeGlobalScalarMinimum NativeDiagonalConvexity
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Recenter the same actual chart at a different point of its source.
The minima there are exactly the points with no negative weight and
zero coordinate for every scalar weight that is nonzero. -/
theorem localMinimum_iff_chart_coordinates {f : X → E} (hf : Continuous f)
    {x y : X} (d : DiagonalChartAt f x) (hy : y ∈ d.coord.source) (l : E →L[ℝ] ℝ) :
    (∀ᶠ z in 𝓝 y, l (f y) ≤ l (f z)) ↔
      ∀ i, 0 ≤ l (d.weight i) ∧ (l (d.weight i) = 0 ∨ d.coord y i = 0) := by
  let dy : DiagonalChartAt f y := ⟨d.n,d.coord,hy,d.weight,d.shift,d.readout⟩
  rw [localMinimum_iff_signed_chart_weights hf dy l]
  constructor
  · rintro ⟨hv,hz⟩ i
    by_cases h : d.coord y i = 0
    · have hi := hz ⟨i,h⟩
      change 0 ≤ l (Real.pi • d.weight i) at hi
      rw [map_smul,smul_eq_mul] at hi
      exact ⟨nonneg_of_mul_nonneg_right hi Real.pi_pos,Or.inr h⟩
    · let j := (visibleEnumeration (d.coord y)).symm ⟨i,h⟩
      have hi := hv j
      change l (d.weight (visibleEnumeration (d.coord y) j).val) = 0 at hi
      have hj : visibleEnumeration (d.coord y) j = ⟨i,h⟩ :=
        (visibleEnumeration (d.coord y)).apply_symm_apply _
      rw [hj] at hi
      exact ⟨by rw [hi],Or.inl hi⟩
  · intro h
    refine ⟨fun j => ?_,fun j => ?_⟩
    · let i := visibleEnumeration (d.coord y) j
      exact (h i.val).2.resolve_right i.property
    · change 0 ≤ l (Real.pi • d.weight j.val)
      rw [map_smul,smul_eq_mul]
      exact mul_nonneg Real.pi_pos.le (h j.val).1

/-- The coordinate description proves closedness of the global local
minimum locus by testing inside one chart about each point. -/
theorem isClosed_scalarLocalMinima_of_diagonalCharts {f : X → E} (hf : Continuous f)
    (d : ∀ x, DiagonalChartAt f x) (l : E →L[ℝ] ℝ) :
    IsClosed {x : X | ∀ᶠ y in 𝓝 x, l (f x) ≤ l (f y)} := by
  classical
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let c := d x
  let S := {z : Fin c.n → ℂ | ∀ i, 0 ≤ l (c.weight i) ∧
    (l (c.weight i) = 0 ∨ z i = 0)}
  have hS : IsClosed S := by
    have he : S = ⋂ i : Fin c.n, ({z | 0 ≤ l (c.weight i)} ∩
        ({z | l (c.weight i) = 0} ∪ {z : Fin c.n → ℂ | z i = 0})) := by
      ext z
      simp [S]
    rw [he]
    exact isClosed_iInter fun i => isClosed_const.inter
      (isClosed_const.union (isClosed_eq (continuous_apply i) continuous_const))
  have hxS : c.coord x ∉ S := fun h =>
    hx ((localMinimum_iff_chart_coordinates hf c c.at_source l).2 h)
  have hw := c.coord.isOpen_inter_preimage hS.isOpen_compl
  apply mem_of_superset (hw.mem_nhds ⟨c.at_source,hxS⟩)
  rintro y ⟨hy,hnot⟩ hmin
  exact hnot ((localMinimum_iff_chart_coordinates hf c hy l).1 hmin)

/-- Connected scalar levels now suffice; the previous independent
globality-of-minima assumption is derived rather than supplied. -/
theorem localMinimumGlobal_of_diagonalCharts_of_connected_levels [PreconnectedSpace X]
    {f : X → E} (hf : Continuous f) (d : ∀ x, DiagonalChartAt f x)
    (hconn : ∀ (l : E →L[ℝ] ℝ) a, IsPreconnected ((l ∘ f) ⁻¹' ({a} : Set ℝ))) :
    localMinimumGlobal f := by
  apply localMinimumGlobal_of_connected_levels f hf hconn
  intro l a
  have he : minLocusOnLevel (l ∘ f) a =
      Subtype.val ⁻¹' {x : X | ∀ᶠ y in 𝓝 x, l (f x) ≤ l (f y)} := by
    ext x
    have hx : l (f x.val) = a := x.property
    simp only [minLocusOnLevel,mem_preimage,mem_setOf_eq,mem_interior_iff_mem_nhds,hx]
    rfl
  rw [he]
  exact (isClosed_scalarLocalMinima_of_diagonalCharts hf d l).preimage continuous_subtype_val

theorem convex_range_and_connected_fibers_of_charts_of_connected_levels
    [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {f : X → E} (hf : Continuous f) (d : ∀ x, DiagonalChartAt f x)
    (hconn : ∀ (l : E →L[ℝ] ℝ) a, IsPreconnected ((l ∘ f) ⁻¹' ({a} : Set ℝ))) :
    Convex ℝ (range f) ∧ ∀ y, (f ⁻¹' {y}).Nonempty → IsConnected (f ⁻¹' {y}) :=
  convex_range_and_connected_fibers_of_diagonalCharts hf d
    (localMinimumGlobal_of_diagonalCharts_of_connected_levels hf d hconn)

end CannasHarness.NativeScalarGlobalCharts
