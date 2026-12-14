import CannasHarness.Chapter29LiteralBookAdditiveCubeTransitions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1350000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
open CannasHarness.Chapter29LiteralBookAdditiveCubeCharts
open CannasHarness.Chapter29LiteralBookAdditiveCubeTransitions

variable {K F : Type}
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q

/-- A chart center is a representative for the actual same ρ. The
center is not extra manifold data supplied by the caller. -/
def literalBookAdditiveNativeCenter (x : Qt) : Qr :=
  Classical.choose ((literalBookRealFacePeriodization_isOpenQuotientMap normal bound rows q).surjective x)

local notation "c" => literalBookAdditiveNativeCenter normal bound rows q

theorem literalBookAdditiveNativeCenter_period (x : Qt) : ρ (c x) = x :=
  Classical.choose_spec ((literalBookRealFacePeriodization_isOpenQuotientMap normal bound rows q).surjective x)

variable [Fintype K]
variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "E" => (J → ℝ)
local notation "IE" => modelWithCornersSelf ℝ E
local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "Chart" => literalBookAdditiveCubeChart normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookAdditiveNativeCenter_mem (x : Qt) : x ∈ (Chart (c x)).source := by
  have h := literalBookAdditiveCubeChart_center_mem normal bound rows q B idx hIdx hRow hActive hCover (c x)
  rw [literalBookAdditiveNativeCenter_period] at h
  exact h

include B hIdx hRow hActive hCover in
/-- The given native quotient topology is Hausdorff, via the closed
actual period kernel and the already verified quotient map. -/
theorem literalBookAdditiveNativeT2 : T2Space Qt := by
  apply IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr
  apply (literalBookRealFacePeriodization_isOpenQuotientMap normal bound rows q).isQuotientMap.isCoinducing.isClosed_preimage.mp
  have h : (ρ : Qr → Qt) ⁻¹' ({0} : Set Qt) = ((ρ).ker : Set Qr) := by
    ext x
    rfl
  rw [h]
  exact (literalBookAdditivePeriodKernel_closed_discrete normal bound rows q B idx hIdx hRow hActive hCover).1

include B hIdx hRow hActive hCover in
theorem literalBookAdditiveNativeSecondCountable : SecondCountableTopology Qt := by
  letI : SecondCountableTopology Qr := (EH).toHomeomorph.isEmbedding.secondCountableTopology
  let h := literalBookRealFacePeriodization_isOpenQuotientMap normal bound rows q
  exact h.isQuotientMap.secondCountableTopology h.isOpenMap

/-- Same original additive quotient and inherited quotient topology,
now with all the actual fixed-mark cube charts as a native atlas. -/
@[implicit_reducible]
def literalBookAdditiveNativeChartedSpace : ChartedSpace E Qt where
  atlas := range Chart
  chartAt x := Chart (c x)
  mem_chart_source := literalBookAdditiveNativeCenter_mem normal bound rows q B idx hIdx hRow hActive hCover
  chart_mem_atlas x := ⟨c x,rfl⟩

local notation "Atlas" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookAdditiveNative_chartAt (x : Qt) :
    letI := Atlas
    chartAt E x = Chart (c x) := rfl

theorem literalBookAdditiveCubeChart_mem_atlas (a : Qr) :
    letI := Atlas
    Chart a ∈ atlas E Qt :=
  ⟨a,rfl⟩

/-- Actual native smooth manifold on the original additive phase
quotient. Smooth compatibility is proved for exactly these charts
by the local genuine period translations. -/
theorem literalBookAdditiveNative_isManifold :
    letI := Atlas
    IsManifold IE ∞ Qt := by
  letI := Atlas
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ range Chart at he
  change e' ∈ range Chart at he'
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
    Set.range_id,Set.inter_univ,Set.preimage_id_eq,id_eq,literalBookAdditiveCubeChange] using
    literalBookAdditiveCubeChange_contDiffOn normal bound rows q B idx hIdx hRow hActive hCover a b

theorem literalBookAdditiveCubeChart_contMDiffOn (a : Qr) :
    letI := Atlas
    ContMDiffOn IE IE ∞ (Chart a) (Chart a).source := by
  letI := Atlas
  letI := literalBookAdditiveNative_isManifold normal bound rows q B idx hIdx hRow hActive hCover
  exact contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (literalBookAdditiveCubeChart_mem_atlas normal bound rows q B idx hIdx hRow hActive hCover a))

theorem literalBookAdditiveCubeChart_symm_contMDiffOn (a : Qr) :
    letI := Atlas
    ContMDiffOn IE IE ∞ (Chart a).symm (Chart a).target := by
  letI := Atlas
  letI := literalBookAdditiveNative_isManifold normal bound rows q B idx hIdx hRow hActive hCover
  exact contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (literalBookAdditiveCubeChart_mem_atlas normal bound rows q B idx hIdx hRow hActive hCover a))

#print axioms literalBookAdditiveNativeCenter_period
#print axioms literalBookAdditiveNativeCenter_mem
#print axioms literalBookAdditiveNativeT2
#print axioms literalBookAdditiveNativeSecondCountable
#print axioms literalBookAdditiveNativeChartedSpace
#print axioms literalBookAdditiveNative_chartAt
#print axioms literalBookAdditiveCubeChart_mem_atlas
#print axioms literalBookAdditiveNative_isManifold
#print axioms literalBookAdditiveCubeChart_contMDiffOn
#print axioms literalBookAdditiveCubeChart_symm_contMDiffOn
end CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
