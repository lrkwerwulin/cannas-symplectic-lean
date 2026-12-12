import CannasHarness.Chapter30ActualFreeOriginalQuotientSignedTransition

/-! The original free regular level orbit quotient now carries
an ordinary C∞ atlas on its existing topology. The covering
charts are actual free slice patches; their compatibility was
proved from native smooth lifts, and their slice anchors are
actual local diffeomorphisms into this very atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Set Function Topology TopologicalSpace Manifold IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open Ch30ActualBetaBorelGluing Ch30ActualPhaseCoarea
open CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IF" => 𝓘(ℝ,EF)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "IS" => 𝓘(ℝ,ES)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "L" => ActualNativeFixedLevel μ c

/-- Hausdorffness of the actual quotient topology follows from
the compact original action and closedness of the orbit relation.
No alternate topological quotient is used. -/
theorem actual_free_original_quotient_t2 : T2Space Q := by
  rw [t2_iff_isClosed_diagonal]
  let q : L→Q := actualOriginalLiteralFixedLevelOrbitClass μ hμ c
  let F : L×L→Q×Q := Prod.map q q
  have hq := actual_coarea_original_level_class_isOpenQuotientMap hμ c
  have hF : IsOpenQuotientMap F := hq.prodMap hq
  rw [←hF.isQuotientMap.isClosed_preimage]
  let C : Set (G×(L×L)) := {v | ψ.action v.1 v.2.1.val=v.2.2.val}
  have hC : IsClosed C := isClosed_eq
    (ψ.smooth.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hE : F ⁻¹' diagonal Q=(Prod.snd : G×(L×L)→L×L) '' C := by
    ext v
    constructor
    · intro hv
      have h : q v.1=q v.2 := hv
      obtain ⟨g,hg⟩ := (actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c v.1 v.2).mp h
      exact ⟨(g,v),hg,rfl⟩
    · rintro ⟨⟨g,v⟩,hg,rfl⟩
      exact (actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c v.1 v.2).mpr ⟨g,hg⟩
  rw [hE]
  exact isClosedMap_snd_of_compactSpace _ hC

variable (hω : ψ.IsSymplectic w)
  (hR : ∀ x : ActualNativeFixedLevel μ c,Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n))
    𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val : RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)

def actualFreeOriginalQuotientPatchAt (q : Q) : ActualFreeOriginalQuotientPatch hμ c :=
  Classical.choose (exists_actual_free_original_quotient_patch hμ c hω hR hFree q)

theorem actual_free_original_quotient_patchAt_mem (q : Q) :
    q∈(actualFreeOriginalQuotientPatchAt hμ c hω hR hFree q).chart.source :=
  Classical.choose_spec (exists_actual_free_original_quotient_patch hμ c hω hR hFree q)

/-- Atlas on the literal original topological orbit quotient,
using all actual free patches, not only the chosen chartAt. -/
@[reducible]
def actualFreeOriginalQuotientChartedSpace : ChartedSpace EF Q where
  atlas := range (fun P : ActualFreeOriginalQuotientPatch hμ c=>P.chart)
  chartAt q := (actualFreeOriginalQuotientPatchAt hμ c hω hR hFree q).chart
  mem_chart_source := actual_free_original_quotient_patchAt_mem hμ c hω hR hFree
  chart_mem_atlas q := mem_range_self (actualFreeOriginalQuotientPatchAt hμ c hω hR hFree q)

theorem actual_free_original_quotient_isManifold :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    IsManifold IF ∞ Q := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨P,rfl⟩ ⟨R,rfl⟩
  change ContDiffOn ℝ ∞ (P.chart.symm.trans R.chart)
    ((P.chart.symm.trans R.chart).source∩range (id : EF→EF))
  rw [range_id,inter_univ]
  exact P.transition_contDiffOn R hω

namespace ActualFreeOriginalQuotientPatch
variable (P : ActualFreeOriginalQuotientPatch hμ c)
local notation "LP" => P.val.window.Level μ c
local notation "EP" => ActualStandardLevelCoordinates P.val.model TD
local notation "IP" => 𝓘(ℝ,EP)

/-- Every native original quotient chart, not just the
chosen chartAt, is a partial diffeomorphism in the new atlas. -/
def ordinaryChart :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    PartialDiffeomorph IF IF Q EF ∞ := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI : IsManifold IF ∞ Q := actual_free_original_quotient_isManifold hμ c hω hR hFree
  have h : P.chart∈maximalAtlas IF ∞ Q :=
    IsManifold.subset_maximalAtlas (I:=IF) (n:=∞) (show P.chart∈atlas EF Q from mem_range_self P)
  exact {
    toPartialEquiv := P.chart.toPartialEquiv
    open_source := P.chart.open_source
    open_target := P.chart.open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas h
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas h }

def nativeOrbitBranch :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := P.val.window.levelChart μ c hμ hᵐ
    PartialDiffeomorph IP IF LP Q ∞ :=
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := P.val.window.levelChart μ c hμ hᵐ
  P.coordinate.trans (P.ordinaryChart hμ c hω hR hFree).symm

theorem nativeOrbitBranch_source :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := P.val.window.levelChart μ c hμ hᵐ
    (P.nativeOrbitBranch hμ c hω hR hFree).source=(P.val.carrier:Set LP) := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := P.val.window.levelChart μ c hμ hᵐ
  let d := P.nativeOrbitBranch hμ c hω hR hFree
  let p := P.val.window.originalOrbitAnchor μ hμ c
  ext z
  constructor
  · intro hz
    have ht : P.coordinate z∈P.chart.target := hz.2
    have hh : p z∈P.chart.source := by
      have h := P.chart.map_target ht
      have he : P.chart.symm (P.coordinate z)=p z :=
        (P.chart_symm_apply (P.coordinate z)).trans (congrArg p (P.coordinate.left_inv hz.1))
      exact (congrArg (fun v : Q=>v∈P.chart.source) he).mp h
    rw [P.chart_source] at hh
    obtain ⟨y,hy,he⟩ := hh
    exact (P.anchor_injective he) ▸ hy
  · intro hz
    have hP : p z∈P.chart.source := by
      rw [P.chart_source]
      exact ⟨z,hz,rfl⟩
    have hC : z∈P.coordinate.source := by
      rw [P.coordinate_source]
      exact P.val.chart_in hz
    have ht : P.coordinate z∈P.chart.target := by
      have h := P.chart.map_source hP
      rwa [P.chart_apply_on_anchor] at h
    exact ⟨hC,ht⟩

theorem nativeOrbitBranch_agrees :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := P.val.window.levelChart μ c hμ hᵐ
    EqOn (P.val.window.originalOrbitAnchor μ hμ c) (P.nativeOrbitBranch hμ c hω hR hFree)
      (P.nativeOrbitBranch hμ c hω hR hFree).source := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := P.val.window.levelChart μ c hμ hᵐ
  intro z hz
  change P.val.window.originalOrbitAnchor μ hμ c z=P.chart.symm (P.coordinate z)
  exact ((P.chart_symm_apply (P.coordinate z)).trans
    (congrArg (P.val.window.originalOrbitAnchor μ hμ c) (P.coordinate.left_inv hz.1))).symm

theorem orbitAnchor_localDiffAt_of_mem (x : LP) (hx : x∈P.val.carrier) :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := P.val.window.levelChart μ c hμ hᵐ
    IsLocalDiffeomorphAt IP IF ∞ (P.val.window.originalOrbitAnchor μ hμ c) x := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := P.val.window.levelChart μ c hμ hᵐ
  have he := P.nativeOrbitBranch_source hμ c hω hR hFree
  exact ⟨P.nativeOrbitBranch hμ c hω hR hFree,he ▸ hx,P.nativeOrbitBranch_agrees hμ c hω hR hFree⟩

end ActualFreeOriginalQuotientPatch

#print axioms actual_free_original_quotient_t2
#print axioms actualFreeOriginalQuotientChartedSpace
#print axioms actual_free_original_quotient_isManifold
#print axioms ActualFreeOriginalQuotientPatch.nativeOrbitBranch_source
#print axioms ActualFreeOriginalQuotientPatch.orbitAnchor_localDiffAt_of_mem
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
