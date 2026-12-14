import CannasHarness.Chapter30ActualPhysicalMoserFlowClocks
import CannasHarness.Chapter30ActualOriginalNarrowMoserData

/-! The actual proper/free original period-one stock-circle band
supplies the compact reference and same signed forms for the genuine
two-clock, equivariant complete Moser suspension. This does not yet
claim native pullback transport or an ambient symplectomorphism. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch30ActualBasicBand Ch30ActualReferenceTopFrame
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K] {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "IL" => 𝓘(ℝ,EL)
local notation "VM" => (EL×ℝ)
local instance actualOriginalPhysicalMoserCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Clock(" a ")" => BookNativeMomentClock a
local notation:max "Band(" a ")" => L×Clock(a)

/-- Actual signed Moser deformation flow on the genuine original
narrow band, for any prescribed original invariant unit-period α.
Its native flow has literal frozen physical clock, independent
Moser clock equation, original circle equivariance, and zero-layer
fixation. The exact form endpoints are still those of the original
small-band data, not substituted post hoc. -/
theorem exists_actual_original_signed_physical_moser_flow (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      BookNativePeriodOneAlphaNormalized Act α →
      ∃ (C : CFlow) (a : ℝ) (ha : a≤C.bump.rIn) (B : ActualNativeClockMoserData a Act),
        let J : Band(a)→Band(C.bump.rIn) := actualNativeNarrowBandIncl ha
        let U := actualRankOneOriginalRawFlowTube hμ c rOK C
        let W := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
        let σ := actualNativeSignedClockModel C.bump.rIn π W α
        Nonempty (ActualNativePhysicalMoserFlow B) ∧
          B.endpoint=Form.pullback (E:=VM) (U.map ∘ J) w.form ∧
          actualNativeAffineClockMoserPair B.endpoint B.primitive 0=Form.pullback (E:=VM) J σ := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : CompactSpace L := isCompact_iff_compactSpace.mp
    (hP.isCompact_preimage (isCompact_singleton (x:=c)))
  intro α hα hI hN
  obtain ⟨C,a,ha,B,hA,hσ⟩ := exists_actual_original_narrow_clock_moser_data hμ c hω hFree hP α hα hI hN
  exact ⟨C,a,ha,B,exists_actual_native_physical_moser_flow B,hA,hσ⟩

#print axioms exists_actual_original_signed_physical_moser_flow
end CannasHarness.Smooth.Ch30ActualFullSignedBand
