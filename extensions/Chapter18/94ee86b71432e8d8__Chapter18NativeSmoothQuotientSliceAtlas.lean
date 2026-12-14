import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Maps.OpenQuotient

/-! Construct a native smooth atlas from genuine local parameter
slices of the canonical projection. Inverse charts are restrictions
of the projection itself. Changes of chart are actual real smooth
inverse slices in the target manifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000
noncomputable section
open Set Filter Function Topology ChartedSpace Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch18JointRegular

variable {V Q N : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Q] [TopologicalSpace N] [ChartedSpace V N]
local notation "IV" => 𝓘(ℝ,V)

/-- Local slice has an actual partial smooth inverse in the original
target and represents some neighborhood of its quotient point.
The quotient topology has not been changed. -/
structure NativeOrbitSliceData
    (V Q N : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace Q] [TopologicalSpace N] [ChartedSpace V N] where
  proj : V → Q
  readout : Q → N
  projOpen : IsOpenQuotientMap proj
  readoutContinuous : Continuous readout
  rep : Q → V
  proj_rep : ∀ z, proj (rep z) = z
  slice : Q → PartialDiffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) V N ∞
  rep_source : ∀ z, rep z ∈ (slice z).source
  on_slice : ∀ z u, u ∈ (slice z).source → readout (proj u) = slice z u

namespace NativeOrbitSliceData
variable (B : NativeOrbitSliceData V Q N)

theorem readout_mem_any_slice_target (F : PartialDiffeomorph IV IV V N ∞)
    (hF : EqOn (B.readout ∘ B.proj) F F.source) :
    MapsTo B.readout (B.proj '' F.source) F.target := by
  rintro _ ⟨u,hu,rfl⟩
  change (B.readout ∘ B.proj) u ∈ F.target
  rw [hF hu]
  exact F.toPartialEquiv.map_source hu

theorem readout_mem_target (z : Q) :
    MapsTo B.readout (B.proj '' (B.slice z).source) (B.slice z).target :=
  B.readout_mem_any_slice_target (B.slice z) (fun u hu => B.on_slice z u hu)

/-- Source is the literal quotient image of a real parameter slice,
and the inverse chart is the literal projection on that slice. -/
def chartFromSlice (F : PartialDiffeomorph IV IV V N ∞)
    (hF : EqOn (B.readout ∘ B.proj) F F.source) : OpenPartialHomeomorph Q V := by
  refine {
    toFun := F.symm ∘ B.readout
    invFun := B.proj
    source := B.proj '' F.source
    target := F.source
    map_source' := ?_
    map_target' := fun u hu => mem_image_of_mem _ hu
    left_inv' := ?_
    right_inv' := ?_
    open_source := B.projOpen.isOpenMap _ F.open_source
    open_target := F.open_source
    continuousOn_toFun := ?_
    continuousOn_invFun := B.projOpen.continuous.continuousOn }
  · rintro _ ⟨u,hu,rfl⟩
    change F.symm ((B.readout ∘ B.proj) u) ∈ F.source
    rw [hF hu]
    exact F.toPartialEquiv.map_target (F.toPartialEquiv.map_source hu)
  · rintro _ ⟨u,hu,rfl⟩
    change B.proj (F.symm ((B.readout ∘ B.proj) u)) = B.proj u
    rw [hF hu]
    exact congrArg B.proj (F.toPartialEquiv.left_inv hu)
  · intro u hu
    change F.symm ((B.readout ∘ B.proj) u) = u
    rw [hF hu]
    exact F.toPartialEquiv.left_inv hu
  · exact F.toOpenPartialHomeomorph.continuousOn_symm.comp
      B.readoutContinuous.continuousOn (B.readout_mem_any_slice_target F hF)

def chart (z : Q) : OpenPartialHomeomorph Q V :=
  B.chartFromSlice (B.slice z) (fun u hu => B.on_slice z u hu)

theorem mem_chart_source (z : Q) : z ∈ (B.chart z).source :=
  ⟨B.rep z,B.rep_source z,B.proj_rep z⟩

theorem chart_source_eq (z : Q) : (B.chart z).source = B.proj '' (B.slice z).source := rfl
theorem chart_target_eq (z : Q) : (B.chart z).target = (B.slice z).source := rfl
theorem chart_apply (z x : Q) : B.chart z x = (B.slice z).symm (B.readout x) := rfl
theorem chart_symm_apply (z : Q) (x : V) : (B.chart z).symm x = B.proj x := rfl

@[implicit_reducible]
def chartedSpace : ChartedSpace V Q where
  atlas := range B.chart
  chartAt := B.chart
  mem_chart_source := B.mem_chart_source
  chart_mem_atlas z := mem_range_self z

theorem native_isManifold :
    letI := B.chartedSpace
    IsManifold IV ∞ Q := by
  letI := B.chartedSpace
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨z,rfl⟩ ⟨z',rfl⟩
  let C := B.chart z
  let D := B.chart z'
  let F := B.slice z
  let G := B.slice z'
  let U := (C.symm.trans D).source
  suffices h : ContDiffOn ℝ ∞ (C.symm.trans D : V → V) U by
    simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Set.range_id,
      Function.comp_id,Function.id_comp,preimage_id,inter_univ] using h
  have hF : MapsTo id U F.source := fun _ hu => hu.1
  have hG : MapsTo F U G.target := by
    intro u hu
    have ha : B.proj u ∈ B.proj '' G.source := hu.2
    have hb := B.readout_mem_target z' ha
    rwa [B.on_slice z u (hF hu)] at hb
  apply (G.symm.contMDiffOn.comp (F.contMDiffOn.mono (fun _ hu => hF hu)) hG).contDiffOn.congr
  intro u hu
  change G.symm (B.readout (B.proj u)) = G.symm (F u)
  rw [B.on_slice z u (hF hu)]

/-- Smoothness into the original target, not merely a topology comparison. -/
theorem readout_contMDiff :
    letI := B.chartedSpace
    ContMDiff IV IV ∞ B.readout := by
  letI := B.chartedSpace
  letI := B.native_isManifold
  intro z
  let e := B.chart z
  let F := B.slice z
  have hz : z ∈ e.source := B.mem_chart_source z
  have hE : ContMDiffAt IV IV ∞ e z := contMDiffAt_extChartAt (I := IV) (x := z)
  have hEz : e z ∈ F.source := e.map_source hz
  have hF := (F.contMDiffOn _ hEz).contMDiffAt (F.open_source.mem_nhds hEz)
  apply (hF.comp z hE).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hz] with x hx
  have hxF : e x ∈ F.source := e.map_source hx
  have he : B.proj (e x) = x := e.left_inv hx
  exact (congrArg B.readout he).symm.trans (B.on_slice z _ hxF)

/-- A genuine source slice at any representative, not just a
chosen atlas index, proves the canonical projection locally
diffeomorphic when it is smooth in the constructed atlas. -/
theorem proj_localDiffeomorphAt_of_readout
    (hs : letI := B.chartedSpace; ContMDiff IV IV ∞ B.proj) (x : V)
    (h : IsLocalDiffeomorphAt IV IV ∞ (B.readout ∘ B.proj) x) :
    letI := B.chartedSpace
    IsLocalDiffeomorphAt IV IV ∞ B.proj x := by
  letI := B.chartedSpace
  letI := B.native_isManifold
  obtain ⟨F,hx,hF⟩ := h
  let e := B.chartFromSlice F hF
  let P : PartialDiffeomorph IV IV V Q ∞ := {
    toPartialEquiv := e.symm.toPartialEquiv
    open_source := e.open_target
    open_target := e.open_source
    contMDiffOn_toFun := hs.contMDiffOn
    contMDiffOn_invFun := F.symm.contMDiffOn.comp B.readout_contMDiff.contMDiffOn
      (B.readout_mem_any_slice_target F hF) }
  exact ⟨P,hx,Set.eqOn_refl _ _⟩

/-- A continuous map into the quotient is smooth if its genuine
original target readout is smooth. The proof is local in the chosen
covers, with the actual inverse slice. -/
theorem contMDiffAt_lift_readout
    {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace X] [ChartedSpace P X] (g : X → Q) (x : X)
    (hg : ContinuousAt g x) (h : ContMDiffAt 𝓘(ℝ,P) IV ∞ (B.readout ∘ g) x) :
    letI := B.chartedSpace
    ContMDiffAt 𝓘(ℝ,P) IV ∞ g x := by
  letI := B.chartedSpace
  letI := B.native_isManifold
  apply contMDiffAt_iff_target.mpr
  refine ⟨hg,?_⟩
  let F := B.slice (g x)
  have hx : B.readout (g x) ∈ F.target := B.readout_mem_target (g x) (B.mem_chart_source (g x))
  have hF := (F.symm.contMDiffOn _ hx).contMDiffAt (F.open_target.mem_nhds hx)
  change ContMDiffAt 𝓘(ℝ,P) IV ∞ (F.symm ∘ B.readout ∘ g) x
  exact hF.comp x h

end NativeOrbitSliceData
#print axioms NativeOrbitSliceData.native_isManifold
#print axioms NativeOrbitSliceData.readout_contMDiff
#print axioms NativeOrbitSliceData.contMDiffAt_lift_readout
#print axioms NativeOrbitSliceData.proj_localDiffeomorphAt_of_readout
end CannasHarness.Smooth.Ch18JointRegular
