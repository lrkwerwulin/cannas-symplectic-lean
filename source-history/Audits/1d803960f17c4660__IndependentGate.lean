import CannasHarness.Chapter30ActualRankOneOriginalBasicDescent

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 65000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30OriginalBasicDescentIndependent
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube Ch30ActualBasicBand
open CannasHarness.Chapter29StandardCircleProductManifold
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

/-- Literal plus-exact corrected form, with both the actual proper
tube and the original period-one reference connection constructed. -/
theorem literal_original_proper_basic_descent (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∃ C : CFlow,
      letI := bookNativeBandProductChartedSpace (F:=EL) (Z:=L) C.bump.rIn
      letI := bookNativeBandProductChartedSpace (F:=EF) (Z:=Q) C.bump.rIn
      ∃ K0 : Curv,
      ∃! Γ : Form (EF×ℝ) (BaseBand(C)) 2, Γ.IsSmooth ∧ Γ.IsClosed ∧
        Form.pullback (E:=EL×ℝ) (F:=EF×ℝ) (fun x : Band(C)=>(π x.1,x.2)) Γ=
          Form.pullback (E:=EL×ℝ) (F:=ES) (actualRankOneOriginalRawFlowTube hμ c hR C).map w.form +
            Form.exteriorDerivative (show Form (EL×ℝ) (Band(C)) 1 from fun x=>
              x.2.val • (Form.pullback (E:=EL×ℝ) (F:=EL) (Prod.fst:Band(C)→L)
                (bookNativeWeightedPrincipalConnection Atlas K0.weights)) x) :=
  exists_actual_rank_one_original_proper_basic_tube hμ c hR hω hFree hP

/-- Act by the true period-one original reference orbit at fixed clock,
and differentiate that same actual curve. The positive correction
annihilates this exact tangent vector in each fiber. -/
theorem literal_original_basic_coupling_kills_period_one (C : CFlow) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∀ (K0 : Curv) (z : Band(C)) (v : EL×ℝ),
      Form.eval₂ (actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0) z
        ((show ℝ→L[ℝ](EL×ℝ) from
          mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,EL×ℝ)
            (fun t : ℝ=>((Act).action (actualBookCircleExp t) z.1,z.2)) 0) (1:ℝ)) v=0 := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  intro K0 z v
  exact (actual_rank_one_original_basic_closed_tube hμ c hR hω hFree C K0).2.2.1 z v

#print axioms literal_original_proper_basic_descent
#print axioms literal_original_basic_coupling_kills_period_one
end CannasHarness.Smooth.Ch30OriginalBasicDescentIndependent
