import CannasHarness.Chapter30ActualOriginalRankOneFullSignedPrimitive

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand.Raw
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube Ch30ActualBasicBand
open CannasHarness.Chapter29StandardCircleProductManifold

/-- The same one-form is smooth jointly and its exterior derivative
is the actual whole-band difference. It can be tested on the clock
direction at zero, not merely on vectors tangent to the zero layer. -/
theorem raw_whole_product_exact_and_clock_zero {r : ℝ} (hr : 0<r)
    (Γ : Form (ℝ×ℝ) (ℝ×BookNativeMomentClock r) 2) (hΓ : Γ.IsSmooth) (hc : Γ.IsClosed) :
    letI : ChartedSpace (ℝ×ℝ) (ℝ×BookNativeMomentClock r) :=
      prodChartedSpace ℝ ℝ ℝ (BookNativeMomentClock r)
    (actualNativeFullClockPrimitive Γ).IsSmooth ∧
      (actualNativeFullClockPrimitive Γ).exteriorDerivative=Γ-
        Form.pullback (E:=ℝ×ℝ) (Prod.fst:ℝ×BookNativeMomentClock r→ℝ)
         (Form.pullback (E:=ℝ) (actualNativeClockSection (bookNativeBandZero r hr)) Γ) ∧
      ∀ q : ℝ, Form.eval₁ (actualNativeFullClockPrimitive Γ) (q,bookNativeBandZero r hr) (0,1)=0 := by
  letI : ChartedSpace (ℝ×ℝ) (ℝ×BookNativeMomentClock r) :=
    prodChartedSpace ℝ ℝ ℝ (BookNativeMomentClock r)
  refine ⟨actual_native_full_clock_primitive_smooth Γ hΓ,actual_native_full_clock_primitive_exterior hr Γ hΓ hc,?_⟩
  intro q
  unfold Form.eval₁
  change actualNativeFullClockPrimitive Γ (actualNativeClockSection (bookNativeBandZero r hr) q) _=0
  rw [actual_native_full_clock_primitive_at_zero hr Γ]
  rfl

variable {K : Type} [Fintype K] [Unique K] {M : Type}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*3)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*3)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*3)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "IL" => 𝓘(ℝ,EL)
local instance rawActualRankOneCharts : ChartedSpace D G := standardCircleProductChartedSpace K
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

/-- Original six-dimensional ambient test, arbitrary prescribed
connection and no supplied regularity, curvature, or primitive. -/
theorem raw_actual_original_prescribed_sign_zero (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL), Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      (∀ p : L, Form.eval₁ α p (actualNativeStockBandOrbitJet (F:=EL) Act p)=1) →
      ∃ C : CFlow, ∃ lam : Form (EL×ℝ) (L×BookNativeMomentClock C.bump.rIn) 1,
        lam.IsSmooth ∧
        lam.exteriorDerivative=Form.pullback (E:=EL×ℝ)
          (actualRankOneOriginalRawFlowTube hμ c rOK C).map w.form-
          actualNativeSignedClockModel C.bump.rIn π
            (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form α ∧
        (∀ z : L,lam (z,bookNativeBandZero C.bump.rIn C.bump.rIn_pos)=0) ∧
        (∀ g : Circle,Form.pullback ((actualNativeStockClockAction Act C.bump.rIn).action g) lam=lam) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  intro α hS hI hN
  obtain ⟨C,_β,Γ,_,_,_,_,_,_,_,hS',hE,h0,_,hI'⟩ :=
    exists_actual_original_rank_one_full_signed_primitive hμ c hω hFree hP α hS hI hN
  exact ⟨C,actualNativeFullSignedClockPrimitive (F:=EL) π Γ,hS',hE,h0,hI'⟩

#print axioms raw_whole_product_exact_and_clock_zero
#print axioms raw_actual_original_prescribed_sign_zero
end CannasHarness.Smooth.Ch30ActualFullSignedBand.Raw
