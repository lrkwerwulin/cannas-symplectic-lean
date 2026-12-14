import CannasHarness.Chapter30ActualOriginalSignedModelIntegral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 185000
noncomputable section
open Set Function Topology TopologicalSpace Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand.Raw
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch30ActualBasicBand Ch30NativeVolume Ch30ActualTopWedge
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K] {M : Type}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (RealCoordinates (2*3)) M] [IsManifold 𝓘(ℝ,RealCoordinates (2*3)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*3)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "VM" => (EL×ℝ)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IJ" => 𝓘(ℝ,VM)
local instance rawOriginalSignedModelCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*3)) M}
  {w : SymplecticForm (RealCoordinates (2*3)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "hν" => actual_rank_one_original_tube_clock_smooth hμ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation:max "Clock(" a ")" => BookNativeMomentClock a
local notation:max "Band(" a ")" => L×Clock(a)
local notation:max "Ambient(" a ")" => bookNativeActualMomentBand ν (ContMDiff.continuous hν) a

/-- The literal Z times U shape of the original formula in a
true six-dimensional original. Both the signed native top tensor
and its Borel set integral are asserted on the same cylinder. -/
theorem raw_original_signed_model_integral_product (η : LiouvilleMeasure w) (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      BookNativePeriodOneAlphaNormalized Act α →
      ∃ (δ : ℝ) (_hδ : 0<δ) (e : Diffeomorph IJ IS (Band(δ)) (Ambient(δ)) ∞),
        let O := Ambient(δ)
        letI : MeasurableSpace (Band(δ)) := borel (Band(δ))
        letI : BorelSpace (Band(δ)) := ⟨rfl⟩
        letI := actualSignedVolumeSourceAtlas O e
        letI := actual_signed_volume_source_isManifold O e
        let S := actualSignedVolumeSourceSymplectic O e w
        let ξ := actualSignedVolumeSourceLiouville O e w η
        let W := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
        let σ := Form.pullback (E:=VM) (fun x : Band(δ)=>π x.1) W-
          Form.exteriorDerivative (actualNativeBandClockWeightedConnection δ α)
        let Ω := actualOriginalSmoothSymplecticVolume S
        (∀ x : Band(δ),((Form.pullback (E:=VM) (F:=ES) (id : Band(δ)→Band(δ)) Ω) x).toAlternatingMap=
          actualNormalizedTopExterior (actualPairedChartOrder 3) (σ x).toAlternatingMap) ∧
        ∀ U : Set ℝ,MeasurableSet U → U⊆Ioo (-δ) δ →
          let product : Set (Band(δ)) := (univ:Set L) ×ˢ ((Subtype.val:Clock(δ)→ℝ) ⁻¹' U)
          duistermaatHeckmanMeasure η ν U=ξ.measure product ∧
          ξ.measure product<(⊤:ℝ≥0∞) ∧
          (duistermaatHeckmanMeasure η ν U).toReal=
            ∫ x in product, actualOrientedTopRatio S Ω x ∂ξ.measure := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  intro α hα hI hN
  obtain ⟨δ,hd,e,hTop,hB⟩ := exists_actual_original_signed_model_top_integral hμ c hω hFree η hP α hα hI hN
  refine ⟨δ,hd,e,hTop,?_⟩
  intro U hU hSub
  have he : (univ:Set L) ×ˢ ((Subtype.val:Clock(δ)→ℝ) ⁻¹' U)=
      (fun x : Band(δ)=>x.2.val) ⁻¹' U := by ext x; simp
  simpa only [he] using hB U hU hSub

#print axioms raw_original_signed_model_integral_product
end CannasHarness.Smooth.Ch30ActualFullSignedBand.Raw
