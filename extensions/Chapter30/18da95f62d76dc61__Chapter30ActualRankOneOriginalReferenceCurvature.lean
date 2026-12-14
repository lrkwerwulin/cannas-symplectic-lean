import CannasHarness.Chapter30ActualRankOneRawOriginalPrincipalCharts
import CannasHarness.Chapter30ActualNativeWeightedPrincipalConnection

/-! Apply the constructed connection to the original compact
free regular level and the same literal native Q. It is
normalized by the actual positive original rank-one
generator, and its basic curvature has the verified Chern
sign. Nothing here supplies a Moser coupling tube. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualRankOneRechart Ch30BookCircle Ch30NativeChern Ch30ActualPhaseHaar
open Ch30ActualSliceLevelAtlas Ch30ActualCrossWindow Ch30ActualPhaseCoarea
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] [Unique I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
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
local instance actualRankOneReferenceProductCharts : ChartedSpace D G := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c

omit [Unique I] [T2Space M] in
theorem actual_rank_one_original_reference_base_compact
    (hCompact : IsCompact {x : M | μ x=c}) : CompactSpace Q := by
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hCompact
  have hq := actual_coarea_original_level_class_isOpenQuotientMap hμ c
  apply isCompact_univ_iff.mp
  simpa only [image_univ,hq.surjective.range_eq] using
    (isCompact_univ (X:=L)).image hq.continuous

variable (hR : ∀ x : ActualNativeFixedLevel μ c,
  Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
    RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))

def actualRankOneOriginalReferenceStockAction :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    SmoothAction StockCircleModel Circle EL L := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualRankOneOriginalRealCharts (I:=I)
  exact bookNativeMarkedStockAction (actualRankOneOriginalBookMark (I:=I))
    actual_rank_one_original_book_mark_mul (actualRankOneOriginalRealLevelAction hμ c hR)

omit [T2Space M] in
theorem actual_rank_one_original_reference_stock_action (g : Circle) (z : L) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    (actualRankOneOriginalReferenceStockAction hμ c hR).action g z=
      actualOriginalFreeLevelAction hμ c ((fun _ : I=>g),z) := rfl

variable (hω : ψ.IsSymplectic w)
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c hR

def actualRankOneOriginalReferenceStockAtlas :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    BookNativeStockCircleAtlas (E:=EF) p Act := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actualRankOneOriginalRealCharts (I:=I)
  exact (actualRankOneRawOriginalPrincipalCharts hμ c hR hω hFree).markedAtlas
    (actualRankOneOriginalBookMark (I:=I)) actual_rank_one_original_book_mark_mul

local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c hR hω hFree
local notation "Curvature" => BookNativeStockWeightedReferenceCurvature Atlas

theorem actual_rank_one_original_reference_weighted_curvature
    (hCompact : IsCompact {x : M | μ x=c}) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    Nonempty Curvature := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI := actual_free_original_quotient_t2 hμ c
  letI := actual_rank_one_original_reference_base_compact hμ c hCompact
  letI := actualRankOneOriginalRealCharts (I:=I)
  let A := actualRankOneRawOriginalPrincipalCharts hμ c hR hω hFree
  have hπ : ∀ g z,p ((Act).action g z)=p z :=
    fun g z=>A.projectionInvariant ((actualRankOneOriginalBookMark (I:=I)) g) z
  exact exists_book_native_stock_weighted_reference_curvature Atlas hπ

theorem actual_rank_one_original_proper_reference_weighted_curvature
    (hProper : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    Nonempty Curvature :=
  actual_rank_one_original_reference_weighted_curvature hμ c hR hω hFree
    (hProper.isCompact_preimage (isCompact_singleton (x:=c)))

theorem actual_rank_one_original_reference_connection_unit_generator :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actualRankOneOriginalRealCharts (I:=I)
    ∀ (K : Curvature) (z : L),
      Form.eval₁ (bookNativeWeightedPrincipalConnection Atlas K.weights) z
        ((actualRankOneOriginalRealLevelAction hμ c hR).fundamental (1:ℝ) z)=1 := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actualRankOneOriginalRealCharts (I:=I)
  intro K z
  have h := book_native_marked_real_orbit_jet (actualRankOneOriginalBookMark (I:=I))
    actual_rank_one_original_book_mark_mul (actualRankOneOriginalRealLevelAction hμ c hR) z
  rw [actual_rank_one_original_book_mark_gain_one,one_smul] at h
  have he : (show ℝ→L[ℝ]EL from mfderiv IR IL (fun t : ℝ=>(Act).action (actualBookCircleExp t) z) 0) 1=
      (actualRankOneOriginalRealLevelAction hμ c hR).fundamental (1:ℝ) z := h
  rw [←he]
  exact K.alpha_period_one z

theorem actual_rank_one_original_reference_connection_all_original_phases :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∀ (K : Curvature) (g : G) (z : L) (v : EL),
      Form.eval₁ (bookNativeWeightedPrincipalConnection Atlas K.weights)
        (actualOriginalFreeLevelAction hμ c (g,z))
        ((show EL→L[ℝ]EL from mfderiv IL IL (fun y=>actualOriginalFreeLevelAction hμ c (g,y)) z) v)=
      Form.eval₁ (bookNativeWeightedPrincipalConnection Atlas K.weights) z v := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actualRankOneOriginalRealCharts (I:=I)
  intro K g z v
  let j := actualRankOneOriginalBookMark (I:=I)
  have he : (Act).action (j.symm g)=(fun y : L=>actualOriginalFreeLevelAction hμ c (g,y)) := by
    funext y
    change actualOriginalFreeLevelAction hμ c (j (j.symm g),y)=_
    rw [j.apply_symm_apply]
  have h := K.alpha_invariant (j.symm g) z v
  change Form.eval₁ (bookNativeWeightedPrincipalConnection Atlas K.weights)
    ((Act).action (j.symm g) z)
    ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action (j.symm g)) z) v)=_ at h
  rw [he] at h
  exact h

#print axioms actual_rank_one_original_reference_stock_action
#print axioms actualRankOneOriginalReferenceStockAtlas
#print axioms actual_rank_one_original_reference_weighted_curvature
#print axioms actual_rank_one_original_proper_reference_weighted_curvature
#print axioms actual_rank_one_original_reference_connection_unit_generator
#print axioms actual_rank_one_original_reference_connection_all_original_phases
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
