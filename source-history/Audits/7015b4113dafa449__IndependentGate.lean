import CannasHarness.Chapter30ActualOriginalPhysicalReducedVolumePolynomial

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open scoped ContDiff Manifold
open Set Manifold MeasureTheory Polynomial
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30NativeVolume CannasHarness.Smooth.Ch30ActualTopWedge
open CannasHarness.Smooth.Ch30ActualBasicBand

namespace IndependentGate

section Numeric
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace (RealCoordinates 4) Q]
  [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ Q]
local notation "E₄" => RealCoordinates 4

theorem literal_four_dimensional_true_normalized_zeroth_degree
    (w : SymplecticForm E₄ Q) (q : Q) :
    actualNativeAffineNormalizedVolumePolynomialAt (m:=2) w (0:Form E₄ Q 2) q=1 :=
  actual_native_zero_curvature_top_point_polynomial (m:=2) w q

/-- The normalized unit-period flat example gives value one on an
open clock: any agreeing polynomial is incompatible with the
unqualified exact linear-degree claim. This tests the scalar
consequence; the ambient product example is explained separately. -/
theorem literal_flat_unit_volume_not_degree_one
    (p : Polynomial ℝ) (hD : p.natDegree=1)
    (he : ∀ t : ℝ,|t|<1 → p.eval t=1) : False := by
  have h := actual_degree_limited_polynomial_eq_const_of_small_clock (m:=1)
    p hD.le (by norm_num : (0:ℝ)<1) 1 he
  rw [h,Polynomial.natDegree_C] at hD
  norm_num at hD

#print axioms literal_four_dimensional_true_normalized_zeroth_degree
#print axioms literal_flat_unit_volume_not_degree_one
end Numeric

section Literal
open Ch30BookCircle Ch30NativeChern Ch30ActualBasicBand Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K] {M : Type}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*3)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*3)) ∞ M] [T2Space M] [SecondCountableTopology M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "EM" => RealCoordinates (2*3)
local notation "EL" => ActualStandardLevelCoordinates EM TD
local notation "IL" => 𝓘(ℝ,EL)
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension K 3)

local instance literalPolynomialSixDimensionalCharts : ChartedSpace D G := standardCircleProductChartedSpace K

variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*3)) M}
  {w : SymplecticForm (RealCoordinates (2*3)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w)
  (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)

local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "Q0" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "Z" => ActualNativeFixedLevel μ c
local notation "actP" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "CFlow" => ActualTubeStockCompleteFlow ψ (actualRankOneOriginalCenteredClock μ c)
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

/-- Literal degree and all-coefficients integral for the prescribed
connection on the true original ambient dimension-six action. -/
theorem literal_actual_prescribed_six_dimensional_volume_polynomial (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    letI : MeasurableSpace Q0 := borel Q0
    letI : BorelSpace Q0 := ⟨rfl⟩
    let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
    let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
    ∀ (α : Form EL Z 1), α.IsSmooth →
      (∀ (g : Circle) (p : Z) (v : EL),Form.eval₁ α ((actP).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((actP).action g) p) v)=Form.eval₁ α p v) →
      (∀ p : Z,Form.eval₁ α p
        ((show ℝ→L[ℝ]EL from mfderiv IR IL (fun t : ℝ=>(actP).action (actualBookCircleExp t) p) 0) 1)=1) →
      ∃ β : Form EF Q0 2,Form.exteriorDerivative α=Form.pullback π β ∧
        ∃ (C : CFlow) (ε : ℝ) (p : Polynomial ℝ), 0<ε ∧ ε<C.bump.rIn ∧ p.natDegree≤2 ∧
          (β=0 → p=Polynomial.C ((η0.measure univ).toReal)) ∧
          (∀ k : ℕ, Integrable (fun q=>(actualNativeAffineNormalizedVolumePolynomialAt W0 β q).coeff k)
              η0.measure ∧
            p.coeff k=∫ q,(actualNativeAffineNormalizedVolumePolynomialAt W0 β q).coeff k ∂η0.measure) ∧
          ∀ (t : Clock(C)), |t.val|<ε →
            let a := level(t.val)
            letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
            letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
            letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
            letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
            let ηt := actualFreeOriginalReducedLiouville hμ a hω rankAt(C,t) freeAt(C,t)
            p.eval t.val=(ηt.measure univ).toReal := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : MeasurableSpace Q0 := borel Q0
  letI : BorelSpace Q0 := ⟨rfl⟩
  dsimp only
  intro α hα hI hN
  exact exists_actual_original_rank_one_prescribed_reduced_volume_polynomial hμ c hω hFree hP α hα hI hN

#print axioms literal_actual_prescribed_six_dimensional_volume_polynomial
end Literal
end IndependentGate
