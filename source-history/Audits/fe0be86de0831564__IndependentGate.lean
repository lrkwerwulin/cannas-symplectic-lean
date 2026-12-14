import CannasHarness.Chapter30ActualOriginalSignedSurfaceNormalForm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand.Raw
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube Ch30ActualBasicBand
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K] {M : Type}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*1)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*1)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*1)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IJ" => 𝓘(ℝ,EL×ℝ)
local instance rawSignedSurfaceCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*1)) M}
  {w : SymplecticForm (RealCoordinates (2*1)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "Band(" C ")" => L×Clock(C)

include hω in
/-- Raw actual native Diffeomorph, not a relation of top measures or
only a fixed-level restriction; its target is the true ambient open
moment band from the original scalar clock. -/
theorem raw_signed_surface_original_ambient_diffeomorph (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      (∀ p : L,Form.eval₁ α p (actualNativeStockBandOrbitJet (F:=EL) Act p)=1) →
      ∃ C : CFlow,
        letI : ChartedSpace (EL×ℝ) (Band(C)) := prodChartedSpace EL L ℝ (Clock(C))
        let T := bookNativeActualMomentBand ν
          (actual_rank_one_original_tube_clock_smooth hμ c).continuous C.bump.rIn
        ∃ e : Diffeomorph IJ IS (Band(C)) T ∞,
          Form.pullback (E:=EL×ℝ) (fun x : Band(C)=>(e x:M)) w.form=
            -Form.exteriorDerivative (actualNativeBandClockWeightedConnection C.bump.rIn α) ∧
          (∀ x : Band(C),ν (e x:M)=x.2.val) ∧
          (∀ (g : G) (z : L) (t : Clock(C)),
            (e (actualOriginalFreeLevelAction hμ c (g,z),t):M)=ψ.action g (e (z,t):M)) ∧
          ∀ z : L,(e (z,bookNativeBandZero C.bump.rIn C.bump.rIn_pos):M)=z.val := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  intro α hS hI hN
  obtain ⟨C,_hσ,hAmbient,hModel,hClock,hEquiv,hZero⟩ :=
    exists_actual_original_signed_surface_ambient_normal_form hμ c hω hFree hP α hS hI hN
  exact ⟨C,(actualRankOneOriginalRawFlowTube hμ c rOK C).tube,hAmbient.trans hModel,hClock,hEquiv,hZero⟩

#print axioms raw_signed_surface_original_ambient_diffeomorph
end CannasHarness.Smooth.Ch30ActualFullSignedBand.Raw
