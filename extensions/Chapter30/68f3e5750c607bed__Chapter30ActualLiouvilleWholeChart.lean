import CannasHarness.Chapter30ActualLiouvilleOverlapMeasure
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.Topology.Compactness.Lindelof

/-! Change of coordinates on an entire genuine additional
Euclidean chart. The chart can cross many native chartAt sources;
a countable restriction cover is constructed and glued. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Manifold Topology
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "V" => RealCoordinates (2*n)
local notation "IV" => 𝓘(ℝ,V)

omit [ChartedSpace V M] [IsManifold IV ∞ M] in
/-- A genuine native inverse-chart map, restricted to its true
open source, is a measurable embedding for the original Borel
structures. -/
theorem book_liouville_chart_measurable_embedding (e : OpenPartialHomeomorph V M) :
    MeasurableEmbedding (fun x : e.source => e x) :=
  (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).comp
    e.toHomeomorphSourceTarget.measurableEmbedding

/-- The whole actual inverse chart, not merely one overlap,
transports the actual bundled measure. The cover is obtained
from the second-countable Euclidean source, so no independent
target countable-atlas or local measure premise is required. -/
theorem actual_book_liouville_whole_chart_comap
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n) w)
    (e : OpenPartialHomeomorph V M) (he : ContMDiffOn IV IV ∞ e e.source) :
    Measure.comap (fun x : e.source => e x) η.measure =
      Measure.comap (Subtype.val : e.source→V)
        ((volume : Measure V).withDensity (fun y => ENNReal.ofReal (bookLiouvilleOnActualChart w e y))) := by
  let f : e.source→M := fun x => e x
  let v : e.source→V := Subtype.val
  let ρ : V→ℝ≥0∞ := fun y => ENNReal.ofReal (bookLiouvilleOnActualChart w e y)
  let μ₁ : Measure e.source := Measure.comap f η.measure
  let μ₂ : Measure e.source := Measure.comap v ((volume : Measure V).withDensity ρ)
  have hf : MeasurableEmbedding f := book_liouville_chart_measurable_embedding e
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe e.open_source.measurableSet
  have hfc : Continuous f := continuous_subtype_val.comp e.toHomeomorphSourceTarget.continuous
  let Q : M→Set e.source := fun p => f ⁻¹' (chartAt V p).source
  have hQ (p : M) : IsOpen (Q p) := (chartAt V p).open_source.preimage hfc
  have hQu : (univ : Set e.source)⊆⋃ p, Q p := by
    intro y _
    exact mem_iUnion.mpr ⟨f y,mem_chart_source V (f y)⟩
  have hLin : IsLindelof (univ : Set e.source) := isLindelof_univ
  obtain ⟨C,hC,hCov⟩ := hLin.elim_countable_subcover Q hQ hQu
  have hCover : ⋃ p ∈ C, Q p = (univ : Set e.source) := subset_antisymm (subset_univ _) hCov
  change μ₁=μ₂
  apply Measure.ext_of_biUnion_eq_univ hC hCover
  intro p _
  refine Measure.ext fun T hT => ?_
  have hA : MeasurableSet (T∩Q p) := hT.inter (hQ p).measurableSet
  let U : Set V := v '' (T∩Q p)
  have hU : MeasurableSet U := hv.measurableSet_image.mpr hA
  have hUS : U⊆e.source := by
    rintro _ ⟨x,_,rfl⟩
    exact x.2
  have hUc : U⊆e ⁻¹' (chartAt V p).source := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  have hI : InjOn e U := fun x hx y hy h => e.injOn (hUS hx) (hUS hy) h
  have hE (y : V) (hy : y∈U) : ContMDiffAt IV IV ∞ e y :=
    he.contMDiffAt (e.open_source.mem_nhds (hUS hy))
  have hImage : f '' (T∩Q p)=e '' U :=
    (image_image e v (T∩Q p)).symm
  rw [Measure.restrict_apply hT,Measure.restrict_apply hT]
  change Measure.comap f η.measure (T∩Q p)=Measure.comap v ((volume : Measure V).withDensity ρ) (T∩Q p)
  rw [Measure.comap_apply f hf.injective (fun _ hs => hf.measurableSet_image.mpr hs) _ hA,
    Measure.comap_apply v hv.injective (fun _ hs => hv.measurableSet_image.mpr hs) _ hA,hImage]
  change η.measure (e '' U)=((volume : Measure V).withDensity ρ) U
  rw [withDensity_apply ρ hU]
  exact actual_book_liouville_overlap_measure w η p e U hU hE hI hUc

/-- For every measurable subset of the true domain, the
Liouville measure of the genuine image is the integral of the
actual coefficient, with no chartAt-overlap side condition. -/
theorem actual_book_liouville_whole_chart_measure
    (w : SymplecticForm V M) (η : LiouvilleMeasure (n:=n) w)
    (e : OpenPartialHomeomorph V M) (he : ContMDiffOn IV IV ∞ e e.source)
    (U : Set V) (hU : MeasurableSet U) (hUS : U⊆e.source) :
    η.measure (e '' U)=∫⁻ y in U, ENNReal.ofReal (bookLiouvilleOnActualChart w e y) ∂volume := by
  let f : e.source→M := fun x => e x
  let v : e.source→V := Subtype.val
  let T : Set e.source := v ⁻¹' U
  let ρ : V→ℝ≥0∞ := fun y => ENNReal.ofReal (bookLiouvilleOnActualChart w e y)
  have hf : MeasurableEmbedding f := book_liouville_chart_measurable_embedding e
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe e.open_source.measurableSet
  have hT : MeasurableSet T := hv.measurable hU
  have hV : v '' T=U := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y,hUS hy⟩,hy,rfl⟩
  have hF : f '' T=e '' U := calc
    f '' T=e '' (v '' T) := (image_image e v T).symm
    _=e '' U := congrArg (fun W : Set V => e '' W) hV
  have h := congrArg (fun μ : Measure e.source => μ T) (actual_book_liouville_whole_chart_comap w η e he)
  change (Measure.comap f η.measure) T=(Measure.comap v ((volume : Measure V).withDensity ρ)) T at h
  rw [Measure.comap_apply f hf.injective (fun _ hs => hf.measurableSet_image.mpr hs) _ hT,
    Measure.comap_apply v hv.injective (fun _ hs => hv.measurableSet_image.mpr hs) _ hT,hF,hV,
    withDensity_apply ρ hU] at h
  exact h

#print axioms book_liouville_chart_measurable_embedding
#print axioms actual_book_liouville_whole_chart_comap
#print axioms actual_book_liouville_whole_chart_measure
end CannasHarness.Smooth.Ch30BookCircle
