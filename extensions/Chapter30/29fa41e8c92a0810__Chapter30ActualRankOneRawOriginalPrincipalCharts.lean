import CannasHarness.Chapter30ActualRankOneOriginalPeriodMark
import CannasHarness.Chapter30ActualNativeOriginalPrincipalSections
import CannasHarness.Chapter30ActualOriginalRegularLevelClosedEmbedding

/-! The actual original rank-one projection now supplies the raw
principal charts required by the narrow 30.6/30.7 adapter. The same
group action is recharted, the covers/sections/coordinates are the
actual original ones, and the scalar Hamiltonian convention agrees
with the original period-one generator. No coupling tube is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5550000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualRankOneRechart Ch30BookCircle Ch30NativeChern Ch30ActualPhaseHaar
open Ch30ActualSliceLevelAtlas Ch30ActualCrossWindow Ch30ActualBetaBorelGluing
open Ch30ActualCoarseBetaAgreement
open CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

variable {I : Type} [Fintype I] [Unique I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IF" => 𝓘(ℝ,EF)
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "B" => (actualStockMarkedPhaseBasis (I:=I))
local instance actualRankOneRawNativeProductCharts : ChartedSpace D G := standardCircleProductChartedSpace I
local instance actualRankOneRawNativeProductManifold : IsManifold ID ∞ G := standardCircleProductIsManifold I
variable (ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M)

/-- Rechart the very same original ambient phase action. -/
def actualRankOneOriginalRealAmbientAction :
    letI := actualRankOneOriginalRealCharts (I:=I)
    SmoothAction ℝ G ES M := by
  letI := actualRankOneOriginalRealCharts (I:=I)
  let d := actualRankOneRealRechart (I:=I)
  exact { action := ψ.action
          one := ψ.one
          mul := ψ.mul
          smooth := ψ.smooth.comp ((d.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) }

omit [IsManifold IS ∞ M] in
theorem actual_rank_one_real_ambient_direction_one (x : M) :
    letI := actualRankOneOriginalRealCharts (I:=I)
    letI := actual_rank_one_original_real_isManifold (I:=I)
    (actualRankOneOriginalRealAmbientAction ψ).fundamental (1:ℝ) x=ψ.fundamental (B default) x := by
  letI := actualRankOneOriginalRealCharts (I:=I)
  letI := actual_rank_one_original_real_isManifold (I:=I)
  let A := actualRankOneOriginalRealAmbientAction ψ
  let j := actualRankOneOriginalBookMark (I:=I)
  let e : ℝ→G := fun t=>actualRankOneStockProductMark (I:=I) (actualBookCircleExp t)
  let f : G→M := fun a=>ψ.action a x
  have he : ContMDiff IR ID ∞ e :=
    (actualRankOneStockProductMark (I:=I)).contMDiff.comp actual_book_circle_exp_smooth
  have hf : ContMDiff ID IS ∞ f := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have he₀ : e 0=(1:G) := by
    change actualRankOneStockProductMark (I:=I) (actualBookCircleExp 0)=_
    rw [actual_book_circle_exp_zero]
    rfl
  have hg : bookNativeMarkGain j=1 := actual_rank_one_original_book_mark_gain_one
  have hReal := book_native_marked_real_orbit_jet j
    actual_rank_one_original_book_mark_mul A x
  rw [hg,one_smul] at hReal
  have hTrajectory : (mfderiv IR IS (f∘e) 0 : ℝ→L[ℝ]ES) (1:ℝ)=A.fundamental (1:ℝ) x := hReal
  have h := congrArg (fun T : ℝ→L[ℝ]ES=>T (1:ℝ))
    (mfderiv_comp (0:ℝ) (hf.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)))
  change (mfderiv IR IS (f∘e) 0 : ℝ→L[ℝ]ES) (1:ℝ)=
    (mfderiv ID IS f (e 0) : D→L[ℝ]ES) ((mfderiv IR ID e 0 : ℝ→L[ℝ]D) (1:ℝ)) at h
  have hJet : (mfderiv IR ID e 0 : ℝ→L[ℝ]D) (1:ℝ)=B default :=
    actual_rank_one_stock_mark_period_jet
  let F : G→(D→L[ℝ]ES) := fun g=>by
    change TangentSpace ID g→L[ℝ]TangentSpace IS (f g)
    exact mfderiv ID IS f g
  have hAt := congrArg F he₀
  have hEval := congrArg₂ (fun (T : D→L[ℝ]ES) (v : D)=>T v) hAt hJet
  exact hTrajectory.symm.trans (h.trans hEval)

variable {ψ}
variable {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c

include hμ in
theorem actual_rank_one_original_physical_moment_smooth :
    ContMDiff IS IR ∞ (actualRankOneOriginalPhysicalMoment μ) :=
  (ContinuousLinearMap.apply ℝ ℝ (B default)).contDiff.contMDiff.comp hμ.smooth

include hμ in
theorem actual_rank_one_original_physical_moment_hamiltonian (x : M) (v : ES) :
    letI := actualRankOneOriginalRealCharts (I:=I)
    letI := actual_rank_one_original_real_isManifold (I:=I)
    (mfderiv IS IR (actualRankOneOriginalPhysicalMoment μ) x : ES→L[ℝ]ℝ) v=
      Form.eval₂ w.form x ((actualRankOneOriginalRealAmbientAction ψ).fundamental (1:ℝ) x) v := by
  letI := actualRankOneOriginalRealCharts (I:=I)
  letI := actual_rank_one_original_real_isManifold (I:=I)
  rw [actual_rank_one_real_ambient_direction_one]
  exact hμ.hamiltonian (B default) x v

variable (hR : ∀ x : ActualNativeFixedLevel μ c,
  Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
    RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))

/-- Same original free level action, in the marked real phase model. -/
def actualRankOneOriginalRealLevelAction :
    letI := actualRankOneOriginalRealCharts (I:=I)
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    SmoothAction ℝ G EL L := by
  letI := actualRankOneOriginalRealCharts (I:=I)
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  let d := actualRankOneRealRechart (I:=I)
  exact {
    action := fun g z=>actualOriginalFreeLevelAction hμ c (g,z)
    one := fun z=>Subtype.ext (ψ.one z.val)
    mul := fun g h z=>Subtype.ext (ψ.mul g h z.val)
    smooth := (actual_original_free_level_action_smooth hμ c hR).comp
      ((d.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) }

theorem actual_rank_one_original_real_level_action_inclusion (g : G) (z : L) :
    letI := actualRankOneOriginalRealCharts (I:=I)
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    ((actualRankOneOriginalRealLevelAction hμ c hR).action g z).val=
      (actualRankOneOriginalRealAmbientAction ψ).action g z.val := rfl

variable [T2Space M] (hω : ψ.IsSymplectic w)
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)
local notation "patchAt" => actualFreeOriginalQuotientPatchAt hμ c hω hR hFree

omit [Unique I] in
def actualOriginalPrincipalCechCover : BookNativeCechOpenCover Q where
  Index := Q
  opens q := ((patchAt q).val.openImage:Set Q)
  open_opens q := (patchAt q).val.openImage.isOpen
  covers q := ⟨q,
    (congrArg (fun U : Set Q=>q∈U) (patchAt q).chart_source).mp
      (actual_free_original_quotient_patchAt_mem hμ c hω hR hFree q)⟩

/-- Actual input of the old-format real principal chart adapter.
The quotient is exactly the original literal orbit space. -/
def actualRankOneRawOriginalPrincipalCharts :
    letI := actualRankOneOriginalRealCharts (I:=I)
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    BookNativeRawRealPrincipalCharts (H:=EF) p (actualRankOneOriginalRealLevelAction hμ c hR) := by
  letI := actualRankOneOriginalRealCharts (I:=I)
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  let d := actualRankOneRealRechart (I:=I)
  refine {
    projectionSmooth := actual_original_free_principal_projection_smooth hμ c hω hR hFree
    projectionInvariant := fun g z=>actual_original_free_level_action_class hμ c (g,z)
    free := ?_
    cover := actualOriginalPrincipalCechCover hμ c hR hω hFree
    sec := fun q=>(patchAt q).originalPrincipalSection hω hR hFree
    secProject := fun q=>(patchAt q).originalPrincipalSection_project hω hR hFree
    secSmooth := fun q=>(patchAt q).originalPrincipalSection_smoothOn hω hR hFree
    coord := fun q=>(patchAt q).originalPrincipalPhase hω hR hFree
    coordSmooth := fun q=>d.contMDiff.comp_contMDiffOn ((patchAt q).originalPrincipalPhase_smoothOn hω hR hFree)
    coordRecovers := fun q=>(patchAt q).originalPrincipalPhase_recovers hω hR hFree }
  intro z g a he
  letI := actualOriginalLiteralFixedLevelAction μ hμ c
  have hEq : g•z=a•z := he
  have hFix : actualOriginalFreeLevelAction hμ c (a⁻¹*g,z)=z := by
    change (a⁻¹*g)•z=z
    rw [mul_smul,hEq,inv_smul_smul]
  have hOne := (actual_original_free_level_action_free hμ c hFree (a⁻¹*g) z).mp hFix
  exact mul_left_cancel (hOne.trans (inv_mul_cancel a).symm)

#print axioms actualRankOneOriginalRealAmbientAction
#print axioms actual_rank_one_real_ambient_direction_one
#print axioms actual_rank_one_original_physical_moment_hamiltonian
#print axioms actualRankOneOriginalRealLevelAction
#print axioms actualRankOneRawOriginalPrincipalCharts
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
