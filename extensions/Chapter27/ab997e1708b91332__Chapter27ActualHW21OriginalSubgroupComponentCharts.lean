import CannasHarness.Chapter27ActualHW21OriginalSubgroupRank
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.LocPathConnected

/-!
# Inherited component charts for the original fixed locus

Each connected component is open in the actual fixed locus, not in
the ambient manifold. The component atlas retains the inherited
topology. Its common model is the true derivative-fixed space.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21OriginalFixed
open Ch27HW21ArbitraryFixed
open CannasHarness.Chapter29StandardCircleProductManifold

private def hw21OpenInheritedChart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (a : U) :
    OpenPartialHomeomorph X Y := by
  letI : Nonempty U := ⟨a⟩
  letI : Nonempty V := ⟨e a⟩
  let f := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  let g := hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : V → Y)
  exact f.symm.trans (e.toOpenPartialHomeomorph.trans g)

private theorem hw21OpenInheritedChart_source {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (a : U) :
    (hw21OpenInheritedChart U V hU hV e a).source = U := by
  simp [hw21OpenInheritedChart]

private theorem hw21OpenInheritedChart_target {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (a : U) :
    (hw21OpenInheritedChart U V hU hV e a).target = V := by
  simp [hw21OpenInheritedChart]

private theorem hw21OpenInheritedChart_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (a x : U) :
    hw21OpenInheritedChart U V hU hV e a x = (e x : Y) := by
  simp only [hw21OpenInheritedChart,OpenPartialHomeomorph.trans_apply,
    Homeomorph.toOpenPartialHomeomorph_apply,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompleteSpace E] [T2Space M]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := standardCircleProductChartedSpace K
variable (ψ : SmoothAction (CircleProductModel K) (K → Circle) E M) (G : Subgroup (K → Circle))

structure HW21OriginalFixedCoordinates (p : (HW21OriginalFix ψ G)) where
  ambient : PartialDiffeomorph IM IM M E ∞
  mem : p.val ∈ ambient.source
  zero : ambient p.val = 0
  centerJet : HasMFDerivAt IM IM ambient p.val (ContinuousLinearMap.id ℝ E)
  fixedIff : ∀ q ∈ ambient.source, q ∈ hw21SubgroupFix ψ G ↔ ambient q ∈ (HW21FixedSpace ψ G p.val)

/-- A result of the proved arbitrary-subgroup local theorem, not a
chart or tangent witness supplied as an additional hypothesis. -/
def hw21OriginalFixedCoordinates (p : (HW21OriginalFix ψ G)) : HW21OriginalFixedCoordinates ψ G p :=
  Classical.choice (show Nonempty (HW21OriginalFixedCoordinates ψ G p) from by
    obtain ⟨C,hp,h0,hD,hC⟩ := hw21ActualArbitrarySubgroupFixedChart ψ G p.val p.property
    exact ⟨⟨C,hp,h0,hD,hC⟩⟩)

private def hw21FixedNestedHy (p : (HW21OriginalFix ψ G)) :
    {r : (HW21OriginalFix ψ G) // r.val ∈ (hw21OriginalFixedCoordinates ψ G p).ambient.source} ≃ₜ
    {v : (HW21FixedSpace ψ G p.val) // v.val ∈ (hw21OriginalFixedCoordinates ψ G p).ambient.target} := by
  let S := hw21OriginalFixedCoordinates ψ G p
  let A := {r : (HW21OriginalFix ψ G) // r.val ∈ S.ambient.source}
  let B := {r : M // r ∈ S.ambient.source ∧ r ∈ hw21SubgroupFix ψ G}
  let f : A ≃ₜ B :=
    { toFun := fun r => ⟨r.val.val,r.property,r.val.property⟩
      invFun := fun r => ⟨⟨r.val,r.property.2⟩,r.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact f.trans (hw21FixedChartHomeomorph ψ G p.val S.ambient S.fixedIff)

/-- The inherited fixed-locus open chart in its actual local tangent
model. Its formula is valid on precisely the real chart source. -/
def hw21FixedLocalChart (p : (HW21OriginalFix ψ G)) : OpenPartialHomeomorph (HW21OriginalFix ψ G) ((HW21FixedSpace ψ G p.val)) := by
  let C := (hw21OriginalFixedCoordinates ψ G p).ambient
  let U : Set (HW21OriginalFix ψ G) := Subtype.val ⁻¹' C.source
  let V : Set ((HW21FixedSpace ψ G p.val)) := Subtype.val ⁻¹' C.target
  exact hw21OpenInheritedChart U V
    (C.open_source.preimage continuous_subtype_val)
    (C.open_target.preimage continuous_subtype_val)
    (hw21FixedNestedHy ψ G p) ⟨p,(hw21OriginalFixedCoordinates ψ G p).mem⟩

theorem hw21FixedLocalChart_source (p : (HW21OriginalFix ψ G)) :
    (hw21FixedLocalChart ψ G p).source =
      Subtype.val ⁻¹' (hw21OriginalFixedCoordinates ψ G p).ambient.source := by
  simp only [hw21FixedLocalChart,hw21OpenInheritedChart_source]

theorem hw21FixedLocalChart_target (p : (HW21OriginalFix ψ G)) :
    (hw21FixedLocalChart ψ G p).target =
      Subtype.val ⁻¹' (hw21OriginalFixedCoordinates ψ G p).ambient.target := by
  simp only [hw21FixedLocalChart,hw21OpenInheritedChart_target]

theorem hw21FixedLocalChart_mem (p : (HW21OriginalFix ψ G)) : p ∈ (hw21FixedLocalChart ψ G p).source := by
  rw [hw21FixedLocalChart_source]
  exact (hw21OriginalFixedCoordinates ψ G p).mem

theorem hw21FixedLocalChart_forward (p r : (HW21OriginalFix ψ G)) (hr : r ∈ (hw21FixedLocalChart ψ G p).source) :
    (hw21FixedLocalChart ψ G p r).val = (hw21OriginalFixedCoordinates ψ G p).ambient r.val := by
  rw [hw21FixedLocalChart_source] at hr
  let C := (hw21OriginalFixedCoordinates ψ G p).ambient
  have he := hw21OpenInheritedChart_apply
    (Subtype.val ⁻¹' C.source : Set (HW21OriginalFix ψ G))
    (Subtype.val ⁻¹' C.target : Set ((HW21FixedSpace ψ G p.val)))
    (C.open_source.preimage continuous_subtype_val)
    (C.open_target.preimage continuous_subtype_val) (hw21FixedNestedHy ψ G p)
    ⟨p,(hw21OriginalFixedCoordinates ψ G p).mem⟩ ⟨r,hr⟩
  exact congrArg (fun v : (HW21FixedSpace ψ G p.val) => v.val) he

/-- Local connectedness of the literal fixed locus, using its actual
open linear local models, not a chosen manifold topology. -/
theorem hw21OriginalFix_locallyConnected : LocallyConnectedSpace (HW21OriginalFix ψ G) := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro p U hU
  let S := hw21OriginalFixedCoordinates ψ G p
  let A : Set (HW21OriginalFix ψ G) := Subtype.val ⁻¹' S.ambient.source
  let B : Set ((HW21FixedSpace ψ G p.val)) := Subtype.val ⁻¹' S.ambient.target
  have hA : IsOpen A := S.ambient.open_source.preimage continuous_subtype_val
  have hB : IsOpen B := S.ambient.open_target.preimage continuous_subtype_val
  letI : LocallyConnectedSpace B := hB.locallyConnectedSpace
  let F : A ≃ₜ B := hw21FixedNestedHy ψ G p
  letI : LocallyConnectedSpace A := F.isOpenEmbedding.locallyConnectedSpace
  let a : A := ⟨p,S.mem⟩
  have hUa : (Subtype.val ⁻¹' U : Set A) ∈ 𝓝 a :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨V,hVU,hV,haV,hVC⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance a _ hUa
  refine ⟨Subtype.val '' V,?_,hA.isOpenEmbedding_subtypeVal.isOpenMap _ hV,?_,
    hVC.image _ continuous_subtype_val.continuousOn⟩
  · rintro q ⟨v,hv,rfl⟩
    exact hVU hv
  · exact ⟨a,haV,rfl⟩

abbrev HW21FixedComponent (p : (HW21OriginalFix ψ G)) := connectedComponent p

theorem hw21FixedComponent_open (p : (HW21OriginalFix ψ G)) : IsOpen (connectedComponent p) := by
  letI := hw21OriginalFix_locallyConnected ψ G
  exact isOpen_connectedComponent

variable [FiniteDimensional ℝ E]

/-- A single model per actual connected component is justified by
proved rank constancy, including rank zero. -/
def hw21ComponentModelEquiv (p : (HW21OriginalFix ψ G)) (q : HW21FixedComponent ψ G p) :
    (HW21FixedSpace ψ G q.val.val) ≃L[ℝ] (HW21FixedSpace ψ G p.val) :=
  ContinuousLinearEquiv.ofFinrankEq (hw21FixedRank_on_component ψ G p q.val q.property)

/-- Chart of the actual component, via its open inclusion in the
unchanged fixed-locus topology. -/
def hw21ComponentChart (p : (HW21OriginalFix ψ G)) (q : HW21FixedComponent ψ G p) :
    OpenPartialHomeomorph (HW21FixedComponent ψ G p) ((HW21FixedSpace ψ G p.val)) := by
  letI : Nonempty (HW21FixedComponent ψ G p) := ⟨q⟩
  let c := (hw21FixedComponent_open ψ G p).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : HW21FixedComponent ψ G p → (HW21OriginalFix ψ G))
  exact c.trans ((hw21FixedLocalChart ψ G q.val).trans
    (hw21ComponentModelEquiv ψ G p q).toHomeomorph.toOpenPartialHomeomorph)

theorem hw21ComponentChart_source (p : (HW21OriginalFix ψ G)) (q : HW21FixedComponent ψ G p) :
    (hw21ComponentChart ψ G p q).source = Subtype.val ⁻¹' (hw21FixedLocalChart ψ G q.val).source := by
  simp [hw21ComponentChart]

theorem hw21ComponentChart_mem (p : (HW21OriginalFix ψ G)) (q : HW21FixedComponent ψ G p) :
    q ∈ (hw21ComponentChart ψ G p q).source := by
  rw [hw21ComponentChart_source]
  exact hw21FixedLocalChart_mem ψ G q.val

theorem hw21ComponentChart_forward (p : (HW21OriginalFix ψ G)) (q r : HW21FixedComponent ψ G p) :
    hw21ComponentChart ψ G p q r = hw21ComponentModelEquiv ψ G p q (hw21FixedLocalChart ψ G q.val r.val) := rfl

/-- The actual model inclusion into the original tangent model. -/
def hw21ComponentCoordinateInclusion (p : (HW21OriginalFix ψ G)) (q : HW21FixedComponent ψ G p) : (HW21FixedSpace ψ G p.val) →L[ℝ] E :=
  ((HW21FixedSpace ψ G q.val.val)).subtypeL.comp (hw21ComponentModelEquiv ψ G p q).symm.toContinuousLinearMap

theorem hw21ComponentChart_forward_val (p : (HW21OriginalFix ψ G)) (q r : HW21FixedComponent ψ G p)
    (hr : r ∈ (hw21ComponentChart ψ G p q).source) :
    hw21ComponentCoordinateInclusion ψ G p q (hw21ComponentChart ψ G p q r) =
      (hw21OriginalFixedCoordinates ψ G q.val).ambient r.val.val := by
  rw [hw21ComponentChart_source] at hr
  change r.val ∈ (hw21FixedLocalChart ψ G q.val).source at hr
  unfold hw21ComponentCoordinateInclusion
  rw [ContinuousLinearMap.comp_apply,hw21ComponentChart_forward]
  change ((hw21ComponentModelEquiv ψ G p q).symm
    (hw21ComponentModelEquiv ψ G p q (hw21FixedLocalChart ψ G q.val r.val))).val = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact hw21FixedLocalChart_forward ψ G q.val r.val hr

/-- The ambient inverse is evaluated inside its genuine smooth target. -/
theorem hw21ComponentChart_target_ambient (p : (HW21OriginalFix ψ G)) (q : HW21FixedComponent ψ G p)
    (x : (HW21FixedSpace ψ G p.val)) (hx : x ∈ (hw21ComponentChart ψ G p q).target) :
    hw21ComponentCoordinateInclusion ψ G p q x ∈ (hw21OriginalFixedCoordinates ψ G q.val).ambient.target := by
  let c := hw21ComponentChart ψ G p q
  let C := (hw21OriginalFixedCoordinates ψ G q.val).ambient
  have hy : c.symm x ∈ c.source := c.map_target hx
  have hC : (c.symm x).val.val ∈ C.source := by
    simpa only [c,C,hw21ComponentChart_source,hw21FixedLocalChart_source,mem_preimage] using hy
  have hf := hw21ComponentChart_forward_val ψ G p q (c.symm x) hy
  change hw21ComponentCoordinateInclusion ψ G p q (c (c.symm x)) = C (c.symm x).val.val at hf
  rw [c.right_inv hx] at hf
  exact hf.symm ▸ C.map_source hC

theorem hw21ComponentChart_inverse (p : (HW21OriginalFix ψ G)) (q : HW21FixedComponent ψ G p)
    (x : (HW21FixedSpace ψ G p.val)) (hx : x ∈ (hw21ComponentChart ψ G p q).target) :
    ((hw21ComponentChart ψ G p q).symm x).val.val =
      (hw21OriginalFixedCoordinates ψ G q.val).ambient.symm (hw21ComponentCoordinateInclusion ψ G p q x) := by
  let c := hw21ComponentChart ψ G p q
  let C := (hw21OriginalFixedCoordinates ψ G q.val).ambient
  have hy : c.symm x ∈ c.source := c.map_target hx
  have hC : (c.symm x).val.val ∈ C.source := by
    simpa only [c,C,hw21ComponentChart_source,hw21FixedLocalChart_source,mem_preimage] using hy
  have hf := hw21ComponentChart_forward_val ψ G p q (c.symm x) hy
  change hw21ComponentCoordinateInclusion ψ G p q (c (c.symm x)) = C (c.symm x).val.val at hf
  rw [c.right_inv hx] at hf
  exact (C.left_inv hC).symm.trans (congrArg C.symm hf.symm)

/-- Stock ChartedSpace built on the actual inherited component type. -/
@[reducible] def hw21ComponentChartedSpace (p : (HW21OriginalFix ψ G)) :
    ChartedSpace ((HW21FixedSpace ψ G p.val)) (HW21FixedComponent ψ G p) where
  atlas := Set.range (hw21ComponentChart ψ G p)
  chartAt := hw21ComponentChart ψ G p
  mem_chart_source := hw21ComponentChart_mem ψ G p
  chart_mem_atlas q := mem_range_self q

#print axioms hw21OriginalFixedCoordinates
#print axioms hw21FixedLocalChart_forward
#print axioms hw21OriginalFix_locallyConnected
#print axioms hw21FixedComponent_open
#print axioms hw21ComponentModelEquiv
#print axioms hw21ComponentChart_forward_val
#print axioms hw21ComponentChart_target_ambient
#print axioms hw21ComponentChart_inverse
#print axioms hw21ComponentChartedSpace
end CannasHarness.Smooth.Ch27HW21OriginalFixed
