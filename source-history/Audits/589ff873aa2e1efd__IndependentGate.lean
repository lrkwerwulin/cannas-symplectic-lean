import CannasHarness.Chapter30ActualOriginalReferenceAffineOddTop

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open scoped ContDiff Manifold
open Set Manifold MeasureTheory
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualTopWedge
open CannasHarness.Smooth.Ch30ActualPrincipalOdd
open CannasHarness.Smooth.Ch30NativeVolume
open CannasHarness.Smooth.Ch30ActualReferenceTopFrame
namespace IndependentGate

/-- The sign is positive in the literal phase-first frame: a top wedge
on horizontal dimension four has no remaining factorial. -/
theorem literal_odd_five_slots_no_extra_factor
    (e : (ℝ × RealCoordinates 4)→L[ℝ](RealCoordinates 4))
    (a : (ℝ × RealCoordinates 4)→L[ℝ]ℝ)
    (V : RealCoordinates 4 [⋀^Fin 4]→L[ℝ]ℝ) (v : Fin 4→(ℝ×RealCoordinates 4))
    (hV : e (1,0)=0) (hN : a (1,0)=1) :
    bookNativeWedgeRightOne (V.compContinuousLinearMap e) a (Fin.cons (1,0) v)=V (e∘v) := by
  rw [book_native_wedge_right_one_even 2,book_native_one_wedge_split_frame _ _ _ _ _ hV,hN,one_mul]

/-- The actual Mathlib orientation is locally constant in inverse
charts of an odd-dimensional manifold, not an assumed sign tag. -/
theorem literal_odd_chart_orientation {P : Type} [TopologicalSpace P]
    [ChartedSpace (RealCoordinates 5) P] [IsManifold 𝓘(ℝ,RealCoordinates 5) ∞ P]
    (W : Form (RealCoordinates 5) P 5) (hN : ∀ z,W z≠0) (hS : W.IsSmooth)
    (p : P) (x : RealCoordinates 5) (hx : x∈(chartAt (RealCoordinates 5) p).target) :
    ∃ U : Set (RealCoordinates 5), IsOpen U ∧ x∈U ∧
      ∃ hU : U⊆(chartAt (RealCoordinates 5) p).target,
      ∃ o : Orientation ℝ (RealCoordinates 5) (Fin 5), ∀ y (hy : y∈U),
        Orientation.map (Fin 5) (actualNativeTopChartTangentEquiv p y (hU hy))
          (actualNativeTopOrient W hN ((chartAt (RealCoordinates 5) p).symm y)) = o :=
  actual_native_top_orientation_chart_locally_constant finrank_euclideanSpace_fin W hN hS p x hx

section Literal
open Ch30BookCircle Ch30NativeChern Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K] {M : Type}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*3)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*3)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*3)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension K 3)
local instance literalOddTopCharts : ChartedSpace D (K→Circle) := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*3)) M}
  {w : SymplecticForm (RealCoordinates (2*3)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hR : ∀ z : ActualNativeFixedLevel μ c,
    Function.Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*3)) 𝓘(ℝ,CircleProductModel K→L[ℝ]ℝ) μ z.val :
      RealCoordinates (2*3)→L[ℝ](CircleProductModel K→L[ℝ]ℝ)))
  (hω : ψ.IsSymplectic w) (hF : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "Z" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "actZ" => actualRankOneOriginalReferenceStockAction hμ c hR
local notation "W₀" => actualFreeOriginalReducedSymplectic hμ c hω hR hF

include hμ hR hω hF in
theorem literal_reference_normalized_affine_odd_ratio :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actual_original_regular_level_isManifold hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hF
    letI := actual_free_original_quotient_isManifold hμ c hω hR hF
    ∀ (α : Form EL Z 1) (β : Form EF Q 2) (t : ℝ) (hB : ((W₀).form-t • β).IsSymplectic),
      α.IsSmooth → BookNativePeriodOneAlphaNormalized actZ α →
      let Wt : SymplecticForm EF Q := ⟨(W₀).form-t • β,hB⟩
      let R := actualNativePrincipalOddTop p α (actualOriginalSmoothSymplecticVolume W₀)
      let T := actualNativePrincipalOddTop p α (actualOriginalSmoothSymplecticVolume Wt)
      T.IsSmooth ∧ (∀ z : Z,T z ≠ 0) ∧ ∀ z : Z,
        actualNativeOrientedTopRatio (actual_rank_one_reference_top_dimension hμ c hR hω hF) R T z =
          actualOrientedTopRatio W₀ (actualOriginalSmoothSymplecticVolume Wt) (p z) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hF
  letI := actual_free_original_quotient_isManifold hμ c hω hR hF
  intro α β t hB hα hN
  let Wt : SymplecticForm EF Q := ⟨(W₀).form-t • β,hB⟩
  have h := actual_rank_one_prescribed_reference_top_smooth_ne_zero hμ c hR hω hF α Wt hα hN
  exact ⟨h.1,h.2,fun z=>(actual_rank_one_prescribed_affine_odd_top_ratio hμ c hR hω hF α β t hB hN z).2⟩
end Literal

#print axioms literal_odd_five_slots_no_extra_factor
#print axioms literal_odd_chart_orientation
#print axioms literal_reference_normalized_affine_odd_ratio
end IndependentGate
