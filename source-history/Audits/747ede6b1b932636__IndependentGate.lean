import CannasHarness.Chapter30ActualOriginalSignedPhysicalMoserFlow

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 175000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand.Raw
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch30ActualBasicBand Ch30ActualReferenceTopFrame Ch27NativeCompactFlow
open CannasHarness.Chapter29StandardCircleProductManifold

section GenericRaw
variable {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]
  [FiniteDimensional ℝ F] {r : ℝ} {act : SmoothAction StockCircleModel Circle F P}
local notation "Band" => P×BookNativeMomentClock r
local notation "Space" => ℝ×Band

/-- Both signed directions in the same plateau are checked, with
the same unchanged physical clock for every actual complete time. -/
theorem raw_complete_two_clocks_signed_reverse (B : ActualNativeClockMoserData r act) :
    ∃ Φ : ActualNativePhysicalMoserFlow B,
      (∀ (x : Space) (u : ℝ),(Φ.complete.eval (x,u)).2.2.val=x.2.2.val) ∧
      (∀ x : Band,|x.2.val|≤r/4 →
        (Φ.complete.eval (((0:ℝ),x),1)).1=1 ∧
        (Φ.complete.eval (((1:ℝ),x),-1)).1=0) ∧
      (∀ (g : Circle) (x : Space) (u : ℝ),
        Φ.complete.eval (actualNativePhysicalMoserPhase act r g x,u)=
          actualNativePhysicalMoserPhase act r g (Φ.complete.eval (x,u))) := by
  obtain ⟨Φ⟩ := exists_actual_native_physical_moser_flow B
  refine ⟨Φ,Φ.physicalConstant,?_,Φ.phaseEquivariant⟩
  intro x hx
  have hBegin0 : (0:ℝ)-1/2∈Ioo (-(3/4:ℝ)) (3/4) := by norm_num [mem_Ioo]
  have hEnd1 : (0:ℝ)+1-1/2∈Ioo (-(3/4:ℝ)) (3/4) := by norm_num [mem_Ioo]
  have hBegin1 : (1:ℝ)-1/2∈Ioo (-(3/4:ℝ)) (3/4) := by norm_num [mem_Ioo]
  have hEnd0 : (1:ℝ)+(-1)-1/2∈Ioo (-(3/4:ℝ)) (3/4) := by norm_num [mem_Ioo]
  have hf := Φ.parameterTranslation (0,x) 1 hx hBegin0 hEnd1
  have hb := Φ.parameterTranslation (1,x) (-1) hx hBegin1 hEnd0
  norm_num at hf hb
  exact ⟨hf,hb⟩
end GenericRaw

variable {K : Type} [Fintype K] [Unique K] {M : Type}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*3)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*3)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "ES" => RealCoordinates (2*3)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "IL" => 𝓘(ℝ,EL)
local notation "VM" => (EL×ℝ)
local instance rawOriginalMoserCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*3)) M}
  {w : SymplecticForm (RealCoordinates (2*3)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Band(" a ")" => L×BookNativeMomentClock a

/-- Six-dimensional original, actual unrestricted complete flow with
fixed original reference throughout unit Moser times, exact same
model/ambient endpoint forms, no supplied original moment rank. -/
theorem raw_actual_original_moser_zero_and_signed_endpoints (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      BookNativePeriodOneAlphaNormalized Act α →
      ∃ (C : CFlow) (a : ℝ) (ha : a≤C.bump.rIn) (B : ActualNativeClockMoserData a Act)
        (Φ : ActualNativePhysicalMoserFlow B),
        let J : Band(a)→Band(C.bump.rIn) := actualNativeNarrowBandIncl ha
        let U := actualRankOneOriginalRawFlowTube hμ c rOK C
        let W := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
        let σ := actualNativeSignedClockModel C.bump.rIn π W α
        B.endpoint=Form.pullback (E:=VM) (U.map ∘ J) w.form ∧
        actualNativeAffineClockMoserPair B.endpoint B.primitive 0=Form.pullback (E:=VM) J σ ∧
        ∀ (p : L) (s : ℝ), s∈Icc (0:ℝ) 1 →
          Φ.complete.eval (((0:ℝ),(p,bookNativeBandZero a B.positive)),s)=
            (s,p,bookNativeBandZero a B.positive) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  intro α hS hI hN
  obtain ⟨C,a,ha,B,⟨Φ⟩,hA,hσ⟩ := exists_actual_original_signed_physical_moser_flow hμ c hω hFree hP α hS hI hN
  exact ⟨C,a,ha,B,Φ,hA,hσ,Φ.referenceFixed⟩

#print axioms raw_complete_two_clocks_signed_reverse
#print axioms raw_actual_original_moser_zero_and_signed_endpoints
end CannasHarness.Smooth.Ch30ActualFullSignedBand.Raw
