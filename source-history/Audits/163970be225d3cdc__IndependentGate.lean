import CannasHarness.Chapter30ActualOriginalRankOneSignedClockPencil

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand.Raw
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch30ActualBasicBand Ch30ActualReferenceTopFrame Ch30ActualJointPencil Ch30LiteralLiouville
open Ch30FiniteCoverVolume Ch16LocalExteriorCalculus
open CannasHarness.Chapter29StandardCircleProductManifold

/-- The positive mixed coefficient is in true whole-product tangents,
without ignoring independent horizontal contributions of the connection. -/
theorem raw_signed_clock_positive_mixed_test {r : ℝ}
    (α : Form ℝ ℝ 1) (hα : α.IsSmooth) (W β : Form ℝ ℝ 2)
    (hβ : Form.exteriorDerivative α=Form.pullback (E:=ℝ) (id:ℝ→ℝ) β)
    (x : ℝ×BookNativeMomentClock r) (u : ℝ) :
    letI : ChartedSpace (ℝ×ℝ) (ℝ×BookNativeMomentClock r) :=
      prodChartedSpace ℝ ℝ ℝ (BookNativeMomentClock r)
    Form.eval₂ (actualNativeSignedClockModel r (id:ℝ→ℝ) W α) x (u,0) (0,1)=
      Form.eval₁ α x.1 u := by
  letI : ChartedSpace (ℝ×ℝ) (ℝ×BookNativeMomentClock r) :=
    prodChartedSpace ℝ ℝ ℝ (BookNativeMomentClock r)
  rw [actual_native_signed_clock_model_factors (id:ℝ→ℝ) contMDiff_id W β α hα hβ]
  have he (T : Form ℝ ℝ 2) : Form.eval₂ T x.1 u 0=0 :=
    (T x.1).map_coord_zero (1:Fin 2) rfl
  change Form.eval₂ (Form.pullback (E:=ℝ) (id:ℝ→ℝ) W) x.1 u 0-
    x.2.val*Form.eval₂ (Form.pullback (E:=ℝ) (id:ℝ→ℝ) β) x.1 u 0+
    Form.eval₁ α x.1 u*1-0*Form.eval₁ α x.1 0=_
  rw [he,he,mul_zero,sub_zero,mul_one,zero_add,zero_mul,sub_zero]

variable {K : Type} [Fintype K] [Unique K] {M : Type}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*3)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*3)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*3)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "IL" => 𝓘(ℝ,EL)
local instance rawActualRankOnePencilCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*3)) M}
  {w : SymplecticForm (RealCoordinates (2*3)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν

/-- A genuine ambient six dimensional original, true comparison at
both endpoints on a common radius, without assuming reference rank. -/
theorem raw_original_full_pencil_both_endpoints_no_rank (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL), Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      BookNativePeriodOneAlphaNormalized Act α →
      ∃ (C : CFlow) (ε : ℝ) (P : ℝ→Form (EL×ℝ) (L×BookNativeMomentClock C.bump.rIn) 2),
        letI : ChartedSpace (EL×ℝ) (L×BookNativeMomentClock C.bump.rIn) :=
          prodChartedSpace EL L ℝ (BookNativeMomentClock C.bump.rIn)
        0<ε ∧ ε<C.bump.rIn ∧
        P 0=actualNativeSignedClockModel C.bump.rIn π
            (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form α ∧
        P 1=Form.pullback (E:=EL×ℝ) (actualRankOneOriginalRawFlowTube hμ c rOK C).map w.form ∧
        ∀ s∈Icc (-1:ℝ) 2,∀ x : L×BookNativeMomentClock C.bump.rIn,|x.2.val|<ε →
          actualNativeTwoAtNondegenerate (P s) x := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  intro α hS hI hN
  obtain ⟨C,_β,Γ,ε,hε,hr,_,_,_,_,_,_,_,_,h0,h1,hND⟩ :=
    exists_actual_original_rank_one_full_signed_clock_pencil hμ c hω hFree hP α hS hI hN
  exact ⟨C,ε,actualNativeSignedClockPencil π
    (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form α Γ,hε,hr,h0,h1,hND⟩

#print axioms raw_signed_clock_positive_mixed_test
#print axioms raw_original_full_pencil_both_endpoints_no_rank
end CannasHarness.Smooth.Ch30ActualFullSignedBand.Raw
