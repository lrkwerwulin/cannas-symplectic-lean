import CannasHarness.Chapter28RawInvariantOrbitMoserData
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.LocallyCompact

/-! Actual countable compact exhaustion of the genuine associated tube
and compact-parameter open controls. Neither sigma-compact ambient M
nor a compact/sigma-compact quotient witness is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualTubeCompactControls
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube

section CompactParameters
variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
/-- Uniform membership over an ACTUAL compact parameter set. -/
def compactParameterCore (K : Set A) (f : A×X → Y) (O : Set Y) : Set X :=
  {x | ∀ a∈K,f (a,x)∈O}
/-- Actual compact-parameter tube shrinking, not arbitrary infinite
intersection of opens. Covers clock and full original compact G jointly. -/
theorem compactParameterCore_open (K : Set A) (hK : IsCompact K)
    (f : A×X → Y) (hf : Continuous f) (O : Set Y) (hO : IsOpen O) :
    IsOpen (compactParameterCore K f O) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hprod : K×ˢ({x} : Set X) ⊆ f⁻¹' O := by
    rintro ⟨a,y⟩ ⟨ha,hy⟩
    have hyx : y=x := mem_singleton_iff.mp hy
    subst y
    exact hx a ha
  obtain ⟨U,V,_,hV,_,hxV,hUV⟩ := generalized_tube_lemma hK isCompact_singleton (hO.preimage hf) hprod
  apply Filter.mem_of_superset (hV.mem_nhds (hxV (mem_singleton x)))
  intro y hy a ha
  exact hUV (show (a,y)∈U×ˢV from ⟨by exact ‹K ⊆ U› ha,hy⟩)
end CompactParameters

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N} (T : ActualTopologicalAssociatedTube ψ p C)
local instance quotientCharts : ChartedSpace E (TubeQuotient T) := tubeChartedSpace T

/-- Genuine sigma compactness comes from compact original G and the
actual open finite-dimensional normal source via the real quotient
projection; no global countability assumption on original M is added. -/
theorem actualTube_sigmaCompact : SigmaCompactSpace (TubeQuotient T) := by
  letI : LocallyCompactSpace (normalOpen T) := (normalOpen T).isOpen.locallyCompactSpace
  letI : SigmaCompactSpace (normalOpen T) := inferInstance
  have hC : Continuous (tubeProjection T) := (tubeProjection_smooth T).continuous
  have hsur : Function.Surjective (tubeProjection T) := fun q ↦ Quotient.exists_rep q
  have h := isSigmaCompact_range hC
  rw [Set.range_eq_univ.mpr hsur] at h
  exact isSigmaCompact_univ_iff.mp h

omit [FiniteDimensional ℝ E] [CompactSpace G] in
/-- The original Hausdorff manifold supplies the genuine quotient T2
property through the actual associated tube homeomorphism. -/
theorem actualTube_t2 [T2Space M] : T2Space (TubeQuotient T) :=
  (actualTubeHomeomorph T).isEmbedding.t2Space

end CannasHarness.Chapter28ActualTubeCompactControls
