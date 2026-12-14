import CannasHarness.Chapter30ActualOriginalFlowLayerCanonicalChern

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 95000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30OriginalCylinderClassIndependent
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube Ch30ActualBasicBand
open CannasHarness.Chapter29StandardCircleProductManifold
open Ch26InvariantExtension
variable {K : Type} [Fintype K] [Unique K] {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension K n)
local instance auditCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K

variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hR : ∀ x : ActualNativeFixedLevel μ c,Surjective (show RealCoordinates (2*n)→L[ℝ]
    (CircleProductModel K→L[ℝ]ℝ) from
      mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel K→L[ℝ]ℝ) μ x.val))
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c hR hω hFree
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c hR
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "Band(" C ")" => L×Clock(C)
local notation:max "BaseBand(" C ")" => Q×Clock(C)
local notation "Curv" => BookNativeStockWeightedReferenceCurvature Atlas

local notation "IF" => 𝓘(ℝ,EF)
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

/-- Literal Bochner integral along the actual closed-form cylinder,
including the exact affine form identity before taking cohomology. -/
theorem literal_original_clock_exact_curvature_difference (C : CFlow) (t : Clock(C)) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    letI := bookNativeBandProductChartedSpace (F:=EF) (Z:=Q) C.bump.rIn
    letI := bookNativeBandProductChartedSpace (F:=EL) (Z:=L) C.bump.rIn
    ∀ (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2),Γ.IsSmooth → Γ.IsClosed →
      Form.pullback (E:=EL×ℝ) (fun x : Band(C)=>(π x.1,x.2)) Γ=
        actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0 →
      let a := level(t.val)
      letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
      letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
      let θ : Form EF Q 1 := fun q=>
        (show EF [⋀^Fin 1]→L[ℝ]ℝ from ∫ s in (0:ℝ)..1,
          manifoldCylinderVertical (E:=EF)
            (fun z : ℝ×Q=>(z.2,bookNativeIsotopyClock t z.1)) Γ s q)
      θ.IsSmooth ∧
      Form.pullback (E:=EF) (actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t)
        (actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)).form=
          (actualFreeOriginalReducedSymplectic hμ c hω hR hFree).form-
            t.val • K0.beta+Form.exteriorDerivative θ :=
  actual_rank_one_original_flow_layer_exact_difference hμ c hR hω hFree C t

/-- With no supplied reference Γ or coupling identification, there is
one true band with the book sign in actual ordinary real cohomology
on all of its actual fixed-clock original reduced quotients. -/
theorem literal_original_proper_free_rank_one_local_DH_chern (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    letI := actual_free_original_quotient_t2 hμ c
    letI := actual_rank_one_original_reference_base_compact hμ c (hP.isCompact_preimage isCompact_singleton)
    ∃ C : CFlow,
    letI := bookNativeBandProductChartedSpace (F:=EF) (Z:=Q) C.bump.rIn
    letI := bookNativeBandProductChartedSpace (F:=EL) (Z:=L) C.bump.rIn
    ∃ (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2),
      Γ.IsSmooth ∧ Γ.IsClosed ∧
      Form.pullback (E:=EL×ℝ) (fun x : Band(C)=>(π x.1,x.2)) Γ=
        actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0 ∧
      bookNativeIntegralCechComparison (E:=EF) (Atlas).chern=
        -bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm K0.beta K0.beta_smooth K0.beta_closed) ∧
      ∀ t : Clock(C),
        let a := level(t.val)
        letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
        letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
        let W0 := actualFreeOriginalReducedSymplectic hμ c hω hR hFree
        let Wt := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
        bookNativeOrdinaryH2Diffeomorph (actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t)
          (bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm Wt.form Wt.isSymplectic.1 Wt.isSymplectic.2.1))=
          bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm W0.form W0.isSymplectic.1 W0.isSymplectic.2.1)+
            t.val • bookNativeIntegralCechComparison (E:=EF) (Atlas).chern := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI := actual_free_original_quotient_t2 hμ c
  letI := actual_rank_one_original_reference_base_compact hμ c (hP.isCompact_preimage isCompact_singleton)
  obtain ⟨C,K0,Γ,⟨hΓs,hΓc,hΓ⟩,_⟩ :=
    exists_actual_rank_one_original_proper_basic_tube hμ c hR hω hFree hP
  refine ⟨C,K0,Γ,hΓs,hΓc,hΓ,?_,?_⟩
  · exact K0.canonical_chern_eq_negative.trans
      (book_native_negative_curvature_class_neg K0.beta K0.beta_smooth K0.beta_closed)
  · intro t
    exact actual_rank_one_original_flow_layer_chern_class hμ c hR hω hFree hP C t K0 Γ hΓs hΓc hΓ

#print axioms literal_original_clock_exact_curvature_difference
#print axioms literal_original_proper_free_rank_one_local_DH_chern
end CannasHarness.Smooth.Ch30OriginalCylinderClassIndependent
