import CannasHarness.Chapter30ActualNativeClosedClockCylinder

/-! Transport of the original reduced form by its actual clock diffeomorphism:
physical reference reduced form minus t times the actual curvature,
plus the exterior derivative of the actual global cylinder integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch27NativePullback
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
local notation "IF" => 𝓘(ℝ,EF)
local instance actualNativeExactLayerCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K

variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hR : ∀ x : ActualNativeFixedLevel μ c,Surjective (show RealCoordinates (2*n)→L[ℝ]
    (CircleProductModel K→L[ℝ]ℝ) from
      mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel K→L[ℝ]ℝ) μ x.val))
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c hR hω hFree
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation "Curv" => BookNativeStockWeightedReferenceCurvature Atlas
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "Band(" C ")" => L×Clock(C)
local notation:max "BaseBand(" C ")" => Q×Clock(C)
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

/-- Pullback by the actual diffeomorphism induced by the original
signed physical flow, not a change in the chosen quotient family. -/
def actualRankOneOriginalFlowReducedOnReference (C : CFlow) (t : Clock(C)) :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    Form EF Q 2 := by
  let a := level(t.val)
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
  letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
  exact Form.pullback (E:=EF)
    (actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t)
    (actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)).form

theorem actual_rank_one_original_flow_reduced_on_reference_smooth_closed
    (C : CFlow) (t : Clock(C)) :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    let A := actualRankOneOriginalFlowReducedOnReference hμ c hR hω hFree C t
    A.IsSmooth ∧ A.IsClosed := by
  let a := level(t.val)
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
  letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
  let e := actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t
  let W := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
  exact ⟨native_pullback_smooth e e.contMDiff W.form W.isSymplectic.1,
    native_pullback_closed e e.contMDiff W.form W.isSymplectic.1 W.isSymplectic.2.1⟩

/-- Exact native difference on the actual original reference Q, with
the same descended form and the same reference curvature. In general
the original transverse orbit diffeomorphism is not asserted to take
the reduced form to the pointwise affine model without the derivative. -/
theorem actual_rank_one_original_flow_layer_exact_difference (C : CFlow) (t : Clock(C)) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    ∀ (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2),
      Γ.IsSmooth → Γ.IsClosed →
      Form.pullback (E:=EL×ℝ) (actualNativeStockClockProjection π C.bump.rIn) Γ=
        actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0 →
      let θ := actualNativeClosedClockPrimitive t Γ
      θ.IsSmooth ∧
        actualRankOneOriginalFlowReducedOnReference hμ c hR hω hFree C t=
          (actualFreeOriginalReducedSymplectic hμ c hω hR hFree).form-
            t.val • K0.beta+Form.exteriorDerivative θ := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro K0 Γ hΓs hΓc hΓ
  let θ := actualNativeClosedClockPrimitive t Γ
  let A := (actualFreeOriginalReducedSymplectic hμ c hω hR hFree).form
  let B := actualRankOneOriginalFlowReducedOnReference hμ c hR hω hFree C t
  have ht : Form.pullback (E:=EF) (actualNativeClockSection t) Γ=
      B+t.val • K0.beta :=
    actual_rank_one_original_fixed_clock_reduced_form hμ c hR hω hFree C t K0 Γ hΓ
  have h0 : Form.pullback (E:=EF)
      (actualNativeClockSection (bookNativeBandZero C.bump.rIn C.bump.rIn_pos)) Γ=A :=
    actual_rank_one_original_fixed_clock_reference_form hμ c hR hω hFree C K0 Γ hΓ
  have he := actual_native_closed_clock_primitive_exterior C.bump.rIn_pos t Γ hΓs hΓc
  rw [ht,h0] at he
  refine ⟨actual_native_closed_clock_primitive_smooth t Γ hΓs,?_⟩
  change B=A-t.val • K0.beta+Form.exteriorDerivative θ
  rw [he]
  abel

#print axioms actualRankOneOriginalFlowReducedOnReference
#print axioms actual_rank_one_original_flow_reduced_on_reference_smooth_closed
#print axioms actual_rank_one_original_flow_layer_exact_difference
end CannasHarness.Smooth.Ch30ActualBasicBand
