import CannasHarness.Chapter30ActualOriginalFlowLayerExactDifference
import CannasHarness.Chapter30ActualNativeH2DiffeomorphPullback

/-! Actual ordinary H² of the reference and neighboring quotients.
The original physical diffeomorphism induces the real cohomology
identification, and the real Chern correction uses the original period-one bundle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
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
local notation "IF" => 𝓘(ℝ,EF)
local instance actualNativeChernLayerCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K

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

section NativeClass
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

/-- The class in the genuine closed 2-forms modulo exact 2-forms,
without a stipulated characteristic class datum. -/
def actualNativeSymplecticH2Class (W : SymplecticForm E X) : BookNativeOrdinaryH2 (E:=E) (B:=X) :=
  bookNativeOrdinaryH2Class
    (bookNativeClosedTwoFromForm W.form W.isSymplectic.1 W.isSymplectic.2.1)
variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]

/-- The genuine ordinary de Rham quotient discards exactly the
displayed smooth derivative, without altering the physical maps. -/
theorem actual_native_ordinary_h2_diffeomorph_affine_exact
    (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) X Y ∞) (W0 : SymplecticForm E X) (Wt : SymplecticForm F Y)
    (β : Form E X 2) (hβs : β.IsSmooth) (hβc : β.IsClosed)
    (t : ℝ) (θ : Form E X 1) (hθ : θ.IsSmooth)
    (he : Form.pullback (E:=E) e Wt.form=W0.form-t • β+Form.exteriorDerivative θ) :
    bookNativeOrdinaryH2Diffeomorph e (actualNativeSymplecticH2Class Wt)=
      actualNativeSymplecticH2Class W0-t • bookNativeOrdinaryH2Class
        (bookNativeClosedTwoFromForm β hβs hβc) := by
  let P : Form E X 2 := Form.pullback e Wt.form
  let hPs : P.IsSmooth := Ch27NativePullback.native_pullback_smooth e e.contMDiff Wt.form Wt.isSymplectic.1
  let hPc : P.IsClosed :=
    Ch27NativePullback.native_pullback_closed e e.contMDiff Wt.form Wt.isSymplectic.1 Wt.isSymplectic.2.1
  let A := bookNativeClosedTwoFromForm W0.form W0.isSymplectic.1 W0.isSymplectic.2.1
  let B := bookNativeClosedTwoFromForm β hβs hβc
  let P' := bookNativeClosedTwoFromForm P hPs hPc
  let T := bookNativeClosedTwoFromForm Wt.form Wt.isSymplectic.1 Wt.isSymplectic.2.1
  have hEP : bookNativeOrdinaryH2Diffeomorph e (bookNativeOrdinaryH2Class T)=
      bookNativeOrdinaryH2Class P' := book_native_h2_diffeomorph_pullback_form e T P' rfl
  have hEq : bookNativeOrdinaryH2Class P'=bookNativeOrdinaryH2Class (A-t • B) := by
    apply (book_native_h2_eq_iff _ _).mpr
    refine ⟨θ,hθ,?_⟩
    change P-(W0.form-t • β)=Form.exteriorDerivative θ
    change P=W0.form-t • β+Form.exteriorDerivative θ at he
    rw [he]
    abel
  change bookNativeOrdinaryH2Diffeomorph e (bookNativeOrdinaryH2Class T)=
    bookNativeOrdinaryH2Class A-t • bookNativeOrdinaryH2Class B
  rw [hEP,hEq]
  let q := (LinearMap.range (bookNativeExactTwo (E:=E) (B:=X))).mkQ
  change q (A-t • B)=q A-t • q B
  rw [map_sub,map_smul]
end NativeClass

/-- The true cohomology isomorphism of the original physical flow
identifies the actual reduced classes with a signed affine line.
The exact primitive enters the actual range of the native d map. -/
theorem actual_rank_one_original_flow_layer_ordinary_h2_affine (C : CFlow) (t : Clock(C)) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    ∀ (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2),
      Γ.IsSmooth → Γ.IsClosed →
      Form.pullback (E:=EL×ℝ) (actualNativeStockClockProjection π C.bump.rIn) Γ=
        actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0 →
      let a := level(t.val)
      letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
      letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
      bookNativeOrdinaryH2Diffeomorph (actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t)
        (actualNativeSymplecticH2Class (actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)))=
        actualNativeSymplecticH2Class (actualFreeOriginalReducedSymplectic hμ c hω hR hFree)-
          t.val • bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm K0.beta K0.beta_smooth K0.beta_closed) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro K0 Γ hΓs hΓc hΓ
  let a := level(t.val)
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
  letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
  let e := actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t
  let W0 := actualFreeOriginalReducedSymplectic hμ c hω hR hFree
  let Wt := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
  obtain ⟨hθ,hExact⟩ :=
    actual_rank_one_original_flow_layer_exact_difference hμ c hR hω hFree C t K0 Γ hΓs hΓc hΓ
  exact actual_native_ordinary_h2_diffeomorph_affine_exact e W0 Wt K0.beta
    K0.beta_smooth K0.beta_closed t.val (actualNativeClosedClockPrimitive t Γ) hθ hExact

#print axioms actualNativeSymplecticH2Class
#print axioms actual_native_ordinary_h2_diffeomorph_affine_exact
#print axioms actual_rank_one_original_flow_layer_ordinary_h2_affine
end CannasHarness.Smooth.Ch30ActualBasicBand
