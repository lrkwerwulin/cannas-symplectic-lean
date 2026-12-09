import CannasHarness.NativeWeightedChartBasis
import CannasHarness.NativeRefinedPatches
import CannasHarness.NativeLocalConeGlobal

noncomputable section
open Set Filter Topology
namespace CannasHarness.NativeWeightedTransfer
open NativeWeightedChartBasis NativeWeightedSingularChart NativeWeightedRadialGerm NativeConicSparse
open NativeRefinedPatches

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A genuine local diagonal model in a chart, not merely a moment-image
formula. The dimension and weights are those of the given chart. -/
structure DiagonalChartAt (f : X → E) (x : X) where
  n : ℕ
  coord : OpenPartialHomeomorph X (Fin n → ℂ)
  at_source : x ∈ coord.source
  weight : Fin n → E
  shift : E
  readout : ∀ z ∈ coord.source, f z = shift + weightedMoment weight (coord z)

abbrev DiagonalChartAt.cone {f : X → E} {x : X} (d : DiagonalChartAt f x) : Set E :=
  finiteWeightCone (signedWeights (visibleWeights (d.coord x) d.weight)
    (vanishingWeights (d.coord x) d.weight))

/-- Transport both the fiber slices and the centered cone germ through
the actual coordinate map, preserving arbitrary source neighborhoods. -/
theorem DiagonalChartAt.neighborhoods [FiniteDimensional ℝ E]
    {f : X → E} {x : X} (d : DiagonalChartAt f x)
    {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧
      (∀ v : E, (f ⁻¹' {v} ∩ B).Nonempty → IsPathConnected (f ⁻¹' {v} ∩ B)) ∧
      ∀ᶠ y in 𝓝 (0 : E), f x + y ∈ f '' B ↔ y ∈ d.cone := by
  let e := d.coord
  let D := e.target ∩ e.symm ⁻¹' U
  have hD : IsOpen D := e.isOpen_inter_preimage_symm hU
  have hxD : e x ∈ D := ⟨e.map_source d.at_source, show e.symm (e x) ∈ U from by
    rwa [e.left_inv d.at_source]⟩
  obtain ⟨A,hAo,hxA,hAD,hpath,hgerm⟩ :=
    weightedMoment_chart_neighborhoods (e x) d.weight D hD hxD
  let B := e.source ∩ e ⁻¹' A
  have hAt : A ⊆ e.target := hAD.trans inter_subset_left
  have heB : e.symm '' A = B := by
    ext u
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨e.map_target (hAt hz), show e (e.symm z) ∈ A from by rwa [e.right_inv (hAt hz)]⟩
    · intro hu
      exact ⟨e u,hu.2,e.left_inv hu.1⟩
  refine ⟨B,e.isOpen_inter_preimage hAo,⟨d.at_source,hxA⟩,?_,?_,?_⟩
  · intro u hu
    have hv := (hAD hu.2).2
    change e.symm (e u) ∈ U at hv
    rwa [e.left_inv hu.1] at hv
  · intro v hv
    let S := {z ∈ A | weightedMoment d.weight z = v - d.shift}
    have hS : e.symm '' S = f ⁻¹' {v} ∩ B := by
      ext u
      constructor
      · rintro ⟨z,hz,rfl⟩
        have hzu := e.right_inv (hAt hz.1)
        have hb : e.symm z ∈ B := heB ▸ (mem_image_of_mem _ hz.1)
        have hf := d.readout (e.symm z) hb.1
        rw [hzu,hz.2,add_sub_cancel] at hf
        exact ⟨hf,hb⟩
      · intro hu
        have hf : f u = v := hu.1
        rw [d.readout u hu.2.1, add_comm, ← eq_sub_iff_add_eq] at hf
        exact ⟨e u,⟨hu.2.2,hf⟩,e.left_inv hu.2.1⟩
    have hn : S.Nonempty := by
      rw [← hS] at hv
      exact hv.of_image
    exact hS ▸ ((hpath _ hn).image' (e.continuousOn_symm.mono fun _ hz => hAt hz.1))
  · have hI (y : E) :
        f x + y ∈ f '' B ↔ weightedMoment d.weight (e x) + y ∈ weightedMoment d.weight '' A := by
      rw [d.readout x d.at_source,add_assoc]
      constructor
      · rintro ⟨u,hu,he⟩
        rw [d.readout u hu.1,add_left_cancel_iff] at he
        exact ⟨e u,hu.2,he⟩
      · rintro ⟨z,hz,he⟩
        have hu : e.symm z ∈ B := heB ▸ (mem_image_of_mem _ hz)
        refine ⟨e.symm z,hu,?_⟩
        rw [d.readout (e.symm z) hu.1,e.right_inv (hAt hz),he]
    exact hgerm.mono fun y hy => (hI y).trans hy

/-- The actual image subtype, rather than the whole ambient vector space,
is the base in the fiber-component covering construction. -/
theorem hasFiberChartBasis_range_of_diagonalCharts [FiniteDimensional ℝ E]
    {f : X → E} (d : ∀ x, DiagonalChartAt f x) :
    HasFiberChartBasis (rangeFactorization f) := by
  intro x U hU hx
  obtain ⟨B,hBo,hxB,hBU,hpath,_⟩ := (d x).neighborhoods hU hx
  refine ⟨B,hBo,hxB,hBU,Eventually.of_forall fun v hv => ?_⟩
  have he : rangeFactorization f ⁻¹' {v} = f ⁻¹' {v.val} := by
    ext a
    change rangeFactorization f a = v ↔ f a = v.val
    exact Subtype.ext_iff
  rw [he] at hv ⊢
  exact hpath _ hv

/-- The transported chart germ has the exact neighborhood quantifiers
of the previously verified local-to-global convexity argument. -/
theorem coneNeighborhoodImage_of_diagonalCharts [FiniteDimensional ℝ E]
    {f : X → E} (d : ∀ x, DiagonalChartAt f x) :
    NativeLocalConeGlobal.coneNeighborhoodImage f (fun x => (d x).cone) := by
  intro x U hU
  obtain ⟨A,hAU,hAo,hxA⟩ := mem_nhds_iff.mp hU
  obtain ⟨B,_,_,hBA,_,hg⟩ := (d x).neighborhoods hAo hxA
  let W : Set E := {v | f x + (v - f x) ∈ f '' B ↔ v - f x ∈ (d x).cone}
  have ht : Tendsto (fun v : E => v - f x) (𝓝 (f x)) (𝓝 (0 : E)) := by
    simpa only [id_eq,sub_self] using (continuous_id.sub continuous_const :
      Continuous (fun v : E => v - f x)).continuousAt.tendsto (x := f x)
  refine ⟨W, ht.eventually hg, ?_⟩
  intro v hv
  have h : f x + (v - f x) = v := by abel
  have hm := (show f x + (v - f x) ∈ f '' B ↔ v - f x ∈ (d x).cone from hv.1).2 hv.2
  rw [h] at hm
  exact image_mono (hBA.trans hAU) hm

/-- Nearby actual values also lie in the translated local cone, rather
than merely containing a cone-shaped subset of their image. -/
theorem eventually_mem_cone_of_diagonalCharts [FiniteDimensional ℝ E]
    {f : X → E} (hf : Continuous f) {x : X} (d : DiagonalChartAt f x) :
    ∀ᶠ u in 𝓝 x, f u - f x ∈ d.cone := by
  obtain ⟨B,hBo,hxB,_,_,hg⟩ := d.neighborhoods isOpen_univ (mem_univ x)
  have ht : Tendsto (fun u => f u - f x) (𝓝 x) (𝓝 (0 : E)) := by
    simpa only [sub_self] using (hf.sub (continuous_const (y := f x))).continuousAt.tendsto (x := x)
  filter_upwards [ht.eventually hg,hBo.mem_nhds hxB] with u hu hB
  apply hu.1
  have h : f x + (f u - f x) = f u := by abel
  rw [h]
  exact mem_image_of_mem _ hB

end CannasHarness.NativeWeightedTransfer
