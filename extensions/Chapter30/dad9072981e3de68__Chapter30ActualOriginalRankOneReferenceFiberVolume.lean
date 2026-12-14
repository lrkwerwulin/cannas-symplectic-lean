import CannasHarness.Chapter30ActualNativePrincipalOddBorelCoordinates
import CannasHarness.Chapter30ActualOriginalPrescribedConnectionVolume

/-! The signed b006 integral is over the genuine original reference
level, not over the reduced base or over a synthetic product.
Use the exact Borel one-period coordinates and original prescribed
curvature. No DH restricted ambient pushforward is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPrincipalOdd
open Ch30BookCircle Ch30NativeChern Ch30ActualReferenceTopFrame Ch30ActualTopWedge Ch30NativeVolume

section Principal
variable {m : ℕ} {F P B : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [TopologicalSpace B]
  [ChartedSpace (RealCoordinates (2*m)) B] [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ B]
  [MeasurableSpace B] [BorelSpace B] [MeasurableSpace P] [BorelSpace P] [CompactSpace B]
local notation "EB" => RealCoordinates (2*m)
variable {π : P→B} {act : SmoothAction StockCircleModel Circle F P}
local notation "Atlas" => BookNativeStockCircleAtlas (E:=EB) (F:=F) π act

/-- Signed integration of a genuine odd top section using its intrinsic
ratio to the reference and the actual Borel reference measure. The
physical reference density has been proved, not supplied. -/
def actualNativePrincipalSignedTopIntegral (A : Atlas) (ν : Measure B)
    (dim : ∀ _ : P,Module.finrank ℝ F=2*m+1) (R T : Form F P (2*m+1)) : ℝ :=
  ∫ z,actualNativeOrientedTopRatio dim R T z ∂(actualNativePrincipalHaarLift A ν)

theorem actual_native_principal_signed_top_integral_of_horizontal_pullback
    (A : Atlas) (hInv : ∀ g z,π (act.action g z)=π z)
    (dim : ∀ _ : P,Module.finrank ℝ F=2*m+1)
    (w : SymplecticForm EB B) (η : LiouvilleMeasure w)
    (α : Form F P 1) (hN : BookNativePeriodOneAlphaNormalized act α)
    (Ω : Form EB B (2*m)) (hΩ : Ω.IsSmooth) :
    actualNativePrincipalSignedTopIntegral A η.measure dim
      (actualNativePrincipalOddTop π α (actualOriginalSmoothSymplecticVolume w))
      (actualNativePrincipalOddTop π α Ω) =
    actualOrientedTopIntegral w η Ω := by
  let V := actualOriginalSmoothSymplecticVolume w
  let r := actualOrientedTopRatio w Ω
  let R := actualNativePrincipalOddTop π α V
  let T := actualNativePrincipalOddTop π α Ω
  let ν := actualNativePrincipalHaarLift A η.measure
  have hR := actual_native_principal_odd_top_nonzero A hInv α hN V
    (actual_original_symplectic_volume_ne_zero w)
  have hE (z : P) : actualNativeOrientedTopRatio dim R T z=r (π z) := by
    apply actual_native_top_ratio_eq_of_tensor _ _ _ hR
    exact actual_native_principal_odd_top_same_scalar α V Ω r
      (actual_oriented_top_ratio_times_reference w Ω) z
  have hPush : Measure.map π ν = η.measure :=
    actual_native_principal_Haar_lift_projects A hInv η.measure
  have hm : AEStronglyMeasurable r (Measure.map π ν) :=
    (actual_oriented_top_ratio_continuous w Ω hΩ).aestronglyMeasurable
  change (∫ z,actualNativeOrientedTopRatio dim R T z ∂ν) = ∫ q,r q ∂η.measure
  simp_rw [hE]
  rw [←integral_map A.projectionSmooth.continuous.measurable.aemeasurable hm,hPush]

#print axioms actual_native_principal_signed_top_integral_of_horizontal_pullback
end Principal
end CannasHarness.Smooth.Ch30ActualPrincipalOdd

namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeVolume Ch30ActualTopWedge Ch30ActualPrincipalOdd Ch30ActualReferenceTopFrame
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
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
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,EF)
local instance actualNativeOriginalB006ReferenceCharts : ChartedSpace D G := standardCircleProductChartedSpace K

variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c rOK hω hFree
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

variable [SecondCountableTopology M]

/-- The literal p203:b006 integral uses the original compact reference
level, with the original proper/free hypotheses and ANY prescribed
normalized invariant smooth connection. -/
theorem exists_actual_original_rank_one_prescribed_reference_odd_volume (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace L := borel L
    letI : BorelSpace L := ⟨rfl⟩
    letI : T2Space Q := actual_free_original_quotient_t2 hμ c
    letI : CompactSpace Q := actual_rank_one_original_reference_base_compact hμ c
      (hP.isCompact_preimage (isCompact_singleton (x:=c)))
    let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
    let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      (∀ p : L,Form.eval₁ α p
        ((show ℝ→L[ℝ]EL from mfderiv IR IL (fun t : ℝ=>(Act).action (actualBookCircleExp t) p) 0) 1)=1) →
      ∃ (β : Form EF Q 2) (hβs : β.IsSmooth) (hβc : β.IsClosed),
        Form.exteriorDerivative α=Form.pullback π β ∧
        bookNativeIntegralCechComparison (E:=EF) (Atlas).chern=bookNativeNegativeCurvatureClass β hβs hβc ∧
        ∃ (C : CFlow) (ε : ℝ), 0<ε ∧ ε<C.bump.rIn ∧
          ∀ (t : Clock(C)), |t.val|<ε →
            let a := level(t.val)
            letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
            letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
            letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
            letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
            let ηt := actualFreeOriginalReducedLiouville hμ a hω rankAt(C,t) freeAt(C,t)
            ∃ hB : (W0.form-t.val • β).IsSymplectic,
              let B : SymplecticForm EF Q := ⟨W0.form-t.val • β,hB⟩
              (ηt.measure univ).toReal =
                actualNativePrincipalSignedTopIntegral Atlas η0.measure
                  (actual_rank_one_reference_top_dimension hμ c rOK hω hFree)
                  (actualNativePrincipalOddTop π α (actualOriginalSmoothSymplecticVolume W0))
                  (actualNativePrincipalOddTop π α (actualOriginalSmoothSymplecticVolume B)) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  letI : T2Space Q := actual_free_original_quotient_t2 hμ c
  letI : CompactSpace Q := actual_rank_one_original_reference_base_compact hμ c
    (hP.isCompact_preimage (isCompact_singleton (x:=c)))
  let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
  let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
  dsimp only
  intro α hα hI hN
  let hNorm : BookNativePeriodOneAlphaNormalized Act α := hN
  obtain ⟨β,hβs,hβc,hPB,hCB,C,ε,hε,hr,hV⟩ :=
    exists_actual_original_rank_one_prescribed_connection_reduced_volume hμ c hω hFree hP α hα hI hN
  refine ⟨β,hβs,hβc,hPB,hCB,C,ε,hε,hr,?_⟩
  intro t ht
  obtain ⟨hB,_Ξ,_hΞ,hMass⟩ := hV t ht
  let B : SymplecticForm EF Q := ⟨W0.form-t.val • β,hB⟩
  have hInt := actual_native_principal_signed_top_integral_of_horizontal_pullback Atlas
    (actual_rank_one_original_reference_stock_projection_invariant hμ c rOK)
    (actual_rank_one_reference_top_dimension hμ c rOK hω hFree)
    W0 η0 α hNorm (actualOriginalSmoothSymplecticVolume B) (actual_original_symplectic_volume_smooth B)
  exact ⟨hB,hMass.trans hInt.symm⟩

#print axioms exists_actual_original_rank_one_prescribed_reference_odd_volume
end CannasHarness.Smooth.Ch30ActualBasicBand
