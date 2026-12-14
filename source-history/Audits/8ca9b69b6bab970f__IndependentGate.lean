import CannasHarness.Chapter30ActualRankOneRawOriginalPrincipalCharts

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4650000
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualRankOneRaw
open Ch30ActualFreeOriginalReduction Ch30ActualRankOneRechart Ch30ActualCrossWindow
open Ch30ActualSliceLevelAtlas Ch30NativeChern Ch30BookCircle Ch30ActualPhaseHaar
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] [Unique I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "ID" => 𝓘(ℝ,D)
local notation "B" => (actualStockMarkedPhaseBasis (I:=I))
local instance actualRankOneIndependentProductCharts : ChartedSpace D G := standardCircleProductChartedSpace I
local instance actualRankOneIndependentProductManifold : IsManifold ID ∞ G := standardCircleProductIsManifold I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
variable (hR : ∀ x : ActualNativeFixedLevel μ c,
  Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
    RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))

theorem raw_actual_rank_one_original_closed_level :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actual_original_regular_level_isManifold hμ c hR
    ∃ i : ClosedSubmanifold EL L ES M,
      i.inclusion=(Subtype.val : L→M) ∧
      range i.inclusion=(actualRankOneOriginalPhysicalMoment μ)⁻¹' {c (B default)} ∧
      ∀ z : L,(mfderiv IL IS i.inclusion z : EL→L[ℝ]ES).toLinearMap.range=
        (mfderiv IS Iμ μ z.val : ES→L[ℝ]TD).toLinearMap.ker := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  let i := actualOriginalRegularLevelClosedSubmanifold hμ c hR
  refine ⟨i,rfl,?_,fun z=>(actual_original_regular_level_inclusion_jet_kernel hμ c hR z).2⟩
  change range (Subtype.val : L→M)=(actualRankOneOriginalPhysicalMoment μ)⁻¹' {c (B default)}
  rw [actual_original_literal_level_range (μ:=μ) c]
  ext x
  exact actual_rank_one_original_physical_level_iff μ c x

include hμ in
theorem raw_actual_rank_one_original_scalar_hamiltonian :
    letI := actualRankOneOriginalRealCharts (I:=I)
    letI := actual_rank_one_original_real_isManifold (I:=I)
    ContMDiff IS IR ∞ (actualRankOneOriginalPhysicalMoment μ) ∧
    ∀ (x : M) (v : ES),
      (mfderiv IS IR (actualRankOneOriginalPhysicalMoment μ) x : ES→L[ℝ]ℝ) v=
        Form.eval₂ w.form x ((actualRankOneOriginalRealAmbientAction ψ).fundamental (1:ℝ) x) v :=
  ⟨actual_rank_one_original_physical_moment_smooth hμ,actual_rank_one_original_physical_moment_hamiltonian hμ⟩

variable [T2Space M] (hω : ψ.IsSymplectic w)
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)

theorem raw_actual_rank_one_original_principal_charts :
    letI := actualRankOneOriginalRealCharts (I:=I)
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∃ (j : Diffeomorph IC IR Circle G ∞)
      (A : BookNativeRawRealPrincipalCharts (H:=EF) p (actualRankOneOriginalRealLevelAction hμ c hR)),
      (∀ (g : Circle) (i : I),j g i=g) ∧ (∀ a b,j (a*b)=j a*j b) ∧ bookNativeMarkGain j=1 ∧
      ∀ q : Q,∃ i : A.cover.Index,q∈A.cover.opens i ∧ p (A.sec i q)=q ∧
        ∀ z : L,p z∈A.cover.opens i →
          (actualRankOneOriginalRealLevelAction hμ c hR).action (A.coord i z) (A.sec i (p z))=z := by
  letI := actualRankOneOriginalRealCharts (I:=I)
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  let j := actualRankOneOriginalBookMark (I:=I)
  let A := actualRankOneRawOriginalPrincipalCharts hμ c hR hω hFree
  refine ⟨j,A,fun _ _=>rfl,actual_rank_one_original_book_mark_mul,
    actual_rank_one_original_book_mark_gain_one,?_⟩
  intro q
  obtain ⟨i,hi⟩ := A.cover.covers q
  exact ⟨i,hi,A.secProject i q hi,A.coordRecovers i⟩

#print axioms raw_actual_rank_one_original_closed_level
#print axioms raw_actual_rank_one_original_scalar_hamiltonian
#print axioms raw_actual_rank_one_original_principal_charts
end CannasHarness.Smooth.Ch30ActualRankOneRaw
