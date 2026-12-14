import CannasHarness.Chapter30ActualOriginalRankOneReferenceFiberVolume

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7700000
noncomputable section
open scoped ContDiff Manifold ENNReal
open Set Function Topology Manifold MeasureTheory
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualPrincipalOdd
open CannasHarness.Smooth.Ch30ActualTopWedge
open CannasHarness.Smooth.Ch30NativeVolume

namespace IndependentGate

section Genuine
open Ch30BookCircle Ch30NativeChern Ch30ActualReferenceTopFrame

variable {F P Q : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [TopologicalSpace Q]
  [ChartedSpace (RealCoordinates 4) Q] [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ Q]
  [MeasurableSpace Q] [BorelSpace Q] [MeasurableSpace P] [BorelSpace P] [CompactSpace Q]
variable {π : P→Q} {act : SmoothAction StockCircleModel Circle F P}
local notation "Atlas" => BookNativeStockCircleAtlas (E:=RealCoordinates 4) π act

theorem literal_reference_probability_mass_has_no_period_factor
    (A : Atlas) (hInv : ∀ g z,π (act.action g z)=π z)
    (dim : ∀ _ : P,Module.finrank ℝ F=5)
    (w : SymplecticForm (RealCoordinates 4) Q) (η : LiouvilleMeasure (n:=2) w)
    (α : Form F P 1) (hN : BookNativePeriodOneAlphaNormalized act α) :
    let R := actualNativePrincipalOddTop π α (actualOriginalSmoothSymplecticVolume (n:=2) w)
    actualNativePrincipalSignedTopIntegral (m:=2) A η.measure dim R R = (η.measure univ).toReal := by
  exact (actual_native_principal_signed_top_integral_of_horizontal_pullback (m:=2) A hInv dim w η α hN _
    (actual_original_symplectic_volume_smooth (n:=2) w)).trans (actual_oriented_top_integral_reference (n:=2) w η)

omit [FiniteDimensional ℝ F] in
theorem literal_chart_Haar_lift_has_actual_local_density
    (A : Atlas) (hInv : ∀ g z,π (act.action g z)=π z)
    (α : Form F P 1) (hN : BookNativePeriodOneAlphaNormalized act α)
    (w : SymplecticForm (RealCoordinates 4) Q) (η : LiouvilleMeasure (n:=2) w)
    (i : A.cover.Index) (a : A.cover.opens i) (g : Circle) (b : Q)
    (U : Set (RealCoordinates 4)) (hU : MeasurableSet U)
    (hT : U⊆(chartAt (RealCoordinates 4) b).target)
    (hSub : ((chartAt (RealCoordinates 4) b).symm '' U)⊆A.cover.opens i) :
    ∃ f : RealCoordinates 4→A.cover.opens i, Measurable f ∧
      (∀ y∈U,(f y).val=(chartAt (RealCoordinates 4) b).symm y) ∧
      Measure.map (fun x : RealCoordinates 4×ℝ=>actualNativePrincipalPatchClockMap A i g (f x.1,x.2))
        (((volume.restrict U).withDensity
            (fun y=>ENNReal.ofReal |actualNativeOddPhysicalCoefficient (m:=2) A α
              (actualOriginalSmoothSymplecticVolume (n:=2) w) i g b y 0|)).prod (volume.restrict (Ioc (0:ℝ) 1))) =
        (actualNativePrincipalHaarLift A η.measure).restrict
          (π ⁻¹' ((chartAt (RealCoordinates 4) b).symm '' U)) := by
  simpa only [zero_add] using actual_native_odd_reference_borel_coordinates (m:=2) A hInv α hN w η i a g b 0 U hU hT hSub

#print axioms literal_reference_probability_mass_has_no_period_factor
#print axioms literal_chart_Haar_lift_has_actual_local_density
end Genuine

section ActualFamily
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube Ch30ActualBasicBand
open CannasHarness.Chapter29StandardCircleProductManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*3)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*3)) ∞ M] [T2Space M] [SecondCountableTopology M]
local notation "K" => Fin 1
local notation "D" => CircleProductModel (Fin 1)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*3)
local notation "E₁" => ActualStandardLevelCoordinates ES TD
local notation "E₂" => RealCoordinates (2*actualFreeReducedHalfDimension K 3)
local notation "I₁" => 𝓘(ℝ,E₁)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance literalOddTopVolumeCharts : ChartedSpace D (K→Circle) := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel (Fin 1)) (Fin 1→Circle) (RealCoordinates (2*3)) M}
  {w : SymplecticForm (RealCoordinates (2*3)) M} {μ : M→(CircleProductModel (Fin 1)→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel (Fin 1)→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "hR" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "Z" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "A" => actualRankOneOriginalReferenceStockAtlas hμ c hR hω hFree
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c hR
local notation "CFlow" => ActualTubeStockCompleteFlow ψ (actualRankOneOriginalCenteredClock μ c)
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

include hμ hω hFree in
theorem literal_original_six_dimensional_prescribed_principal_fiber_volume (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actual_original_regular_level_isManifold hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace Z := borel Z
    letI : BorelSpace Z := ⟨rfl⟩
    let W0 := actualFreeOriginalReducedSymplectic hμ c hω hR hFree
    let η0 := actualFreeOriginalReducedLiouville hμ c hω hR hFree
    ∀ (α : Form E₁ Z 1), α.IsSmooth →
      (∀ (g : Circle) (z : Z) (v : E₁), Form.eval₁ α ((Act).action g z)
        ((show E₁→L[ℝ]E₁ from mfderiv I₁ I₁ ((Act).action g) z) v)=Form.eval₁ α z v) →
      BookNativePeriodOneAlphaNormalized Act α →
      ∃ (β : Form E₂ Q 2), Form.exteriorDerivative α=Form.pullback p β ∧
        ∃ (C : CFlow) (ε : ℝ), 0<ε ∧ ε<C.bump.rIn ∧
          ∀ (t : Clock(C)), |t.val|<ε →
            let a := level(t.val)
            letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
            letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
            letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
            letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
            let ηt := actualFreeOriginalReducedLiouville hμ a hω rankAt(C,t) freeAt(C,t)
            ∃ hB : (W0.form-t.val • β).IsSymplectic,
              let B : SymplecticForm E₂ Q := ⟨W0.form-t.val • β,hB⟩
              let U := actualNativePrincipalOddTop p α (actualOriginalSmoothSymplecticVolume W0)
              let V := actualNativePrincipalOddTop p α (actualOriginalSmoothSymplecticVolume B)
              (ηt.measure univ).toReal = ∫ z,
                actualNativeOrientedTopRatio (actual_rank_one_reference_top_dimension hμ c hR hω hFree) U V z
                ∂(actualNativePrincipalHaarLift A η0.measure) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : MeasurableSpace Z := borel Z
  letI : BorelSpace Z := ⟨rfl⟩
  dsimp only
  intro α hS hI hN
  obtain ⟨β,_,_,hPB,_,C,ε,hε,hr,hV⟩ :=
    exists_actual_original_rank_one_prescribed_reference_odd_volume hμ c hω hFree hP α hS hI hN
  exact ⟨β,hPB,C,ε,hε,hr,hV⟩

#print axioms literal_original_six_dimensional_prescribed_principal_fiber_volume
end ActualFamily
end IndependentGate
