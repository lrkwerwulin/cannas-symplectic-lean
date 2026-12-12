import CannasHarness.Chapter28ActualClosedStabilizerIdentityGerm

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualClosedStabilizerIdentityPropagation
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualClosedStabilizerIdentityGerm
open CannasHarness.Chapter28ActualClosedStabilizerParameterWindow
open CannasHarness.Chapter28ActualClosedStabilizerHaarGermData
open CannasHarness.Chapter28ActualSourceActionCoordinateWindow

variable {N E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₘ" => 𝓘(ℝ,E)

variable [Fintype N] [CompleteSpace E]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The interior of the actual original fixed locus is closed.
At a limit point the arbitrary closed stabilizer supplies the
actual Haar coordinate. An open image of fixed points forces
its literal linear fixed space to be the whole model. -/
theorem actualOriginalStockFixedInterior_clopen
    (ψ:SmoothAction Dɢ G E M) (g:G) :
    IsClopen (interior {q:M|ψ.action g q=q}) := by
  refine ⟨isClosed_of_closure_subset ?_,isOpen_interior⟩
  intro p hp
  let F : Set M := {q|ψ.action g q=q}
  have hFc : ContMDiff Iₘ Iₘ ∞ (ψ.action g) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hF : IsClosed F := isClosed_eq hFc.continuous continuous_id
  have hpF : p∈F := closure_minimal interior_subset hF hp
  let h : ψ.stabilizer p := ⟨g,hpF⟩
  obtain ⟨U,hU,h0,hA,hD,hIntegrable⟩ := exists_actualClosedStockAveragedCoordinate_regular ψ p
  let A := actualClosedStockAveragedCoordinate ψ p
  let Id := ContinuousLinearEquiv.refl ℝ E
  have hC : ContDiffAt ℝ ∞ A (0:E) := hA.contDiffAt (hU.mem_nhds h0)
  have hId : HasFDerivAt A Id.toContinuousLinearMap (0:E) := hD
  let e := hC.toOpenPartialHomeomorph A hId (by simp)
  have hE : (0:E)∈e.source := hC.mem_toOpenPartialHomeomorph_source hId (by simp)
  let c := actualSourceCenteredChart (E:=E) p
  let N₀ := (chartAt E p).source∩c⁻¹'(U∩e.source)
  let W := N₀∩interior F
  have hCo : ContinuousOn c (chartAt E p).source := (actualSourceCenteredChart_contMDiffOn p).continuousOn
  have hN : IsOpen N₀ := hCo.isOpen_inter_preimage (chartAt E p).open_source (hU.inter e.open_source)
  have hpN : p∈N₀ := by
    refine ⟨mem_chart_source E p,?_⟩
    change c p∈U∩e.source
    rw [show c p=0 from sub_self _]
    exact ⟨h0,hE⟩
  have hW : IsOpen W := hN.inter isOpen_interior
  have hWn : W.Nonempty := (mem_closure_iff_nhds.mp hp) N₀ (hN.mem_nhds hpN)
  have hChart : W⊆(chartAt E p).source := fun _ hx↦hx.1.1
  have hImChart : IsOpen ((chartAt E p) '' W) :=
    ((chartAt E p).isOpen_image_iff_of_subset_source hChart).mpr hW
  have hImC : IsOpen (c '' W) := by
    have he : IsOpen ((fun x:E↦x-chartAt E p p) '' ((chartAt E p) '' W)) :=
      (isOpenMap_sub_right _) _ hImChart
    rw [Set.image_image] at he
    exact he
  have hImSrc : c '' W⊆e.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx.1.2.2
  have hIm : IsOpen (e '' (c '' W)) := (e.isOpen_image_iff_of_subset_source hImSrc).mpr hImC
  let R : E→L[ℝ]E := actualClosedStockStabilizerOperator ψ p h
  let Z : Submodule ℝ E := (R.toLinearMap-LinearMap.id).ker
  have hSub : e '' (c '' W)⊆Z := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hxF : x∈F := interior_subset hx.2
    have he : ψ.action h.val x=x := hxF
    have hSrc : ψ.action h.val x∈(chartAt E p).source := he.symm ▸ hx.1.1
    have he' := actualClosedStockAveragedCoordinate_equivariant ψ p h x hx.1.1 hSrc
      (hIntegrable (c x) hx.1.2.1)
    rw [he] at he'
    change R (A (c x))-A (c x)=0
    exact sub_eq_zero.mpr he'.symm
  have hTop : Z=⊤ := Z.eq_top_of_nonempty_interior'
    (((hWn.image c).image e).mono (interior_maximal hSub hIm))
  have hJet : (mfderiv Iₘ Iₘ (ψ.action g) p:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := by
    change R=ContinuousLinearMap.id ℝ E
    apply ContinuousLinearMap.ext
    intro z
    have hz : z∈Z := hTop.symm ▸ Submodule.mem_top
    change R z-z=0 at hz
    exact sub_eq_zero.mp hz
  exact mem_interior_iff_mem_nhds.mpr (actualClosedStockIdentityJet_eventuallyEq ψ p h hJet)

/-- Actual propagation on the original preconnected manifold.
The fixed point and ambient identity jet are genuine native
data; no local linearization or smooth subgroup atlas is an input. -/
theorem actualOriginalStockIdentityJet_global [PreconnectedSpace M]
    (ψ:SmoothAction Dɢ G E M) (g:G) (p:M) (hp:ψ.action g p=p)
    (hJet:(mfderiv Iₘ Iₘ (ψ.action g) p:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E) :
    ψ.action g=id := by
  let F : Set M := {q|ψ.action g q=q}
  have hN : p∈interior F := mem_interior_iff_mem_nhds.mpr
    (actualClosedStockIdentityJet_eventuallyEq ψ p ⟨g,hp⟩ hJet)
  have hall : interior F=univ := (actualOriginalStockFixedInterior_clopen ψ g).eq_univ ⟨p,hN⟩
  funext q
  have hq : q∈interior F := hall.symm ▸ mem_univ q
  exact (show q∈F from interior_subset hq)

#print axioms actualOriginalStockIdentityJet_global
end CannasHarness.Chapter28ActualClosedStabilizerIdentityPropagation
