import CannasHarness.Chapter30ActualOriginalFlowLayerReducedForm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 90000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30OriginalFixedLayerIndependent
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube Ch30ActualBasicBand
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
local instance auditCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K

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
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c hR
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "Band(" C ")" => L×Clock(C)
local notation:max "BaseBand(" C ")" => Q×Clock(C)
local notation "Curv" => BookNativeStockWeightedReferenceCurvature Atlas

local notation "IF" => 𝓘(ℝ,EF)
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

/-- Independent literal expansion: fixed time of the same actual
positive flow, the actual p, and the same reference curvature. -/
theorem literal_original_fixed_clock_ambient (C : CFlow) (t : Clock(C)) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := bookNativeBandProductChartedSpace (F:=EL) (Z:=L) C.bump.rIn
    letI := bookNativeBandProductChartedSpace (F:=EF) (Z:=Q) C.bump.rIn
    ∀ (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2),
      Form.pullback (E:=EL×ℝ) (fun x : Band(C)=>(π x.1,x.2)) Γ=
        actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0 →
      Form.pullback (E:=EL) π (Form.pullback (E:=EF) (fun q : Q=>(q,t)) Γ)=
        Form.pullback (E:=EL) (fun z : L=>C.flow.eval (z.val,t.val)) w.form+
          t.val • Form.pullback π K0.beta :=
  actual_rank_one_original_fixed_clock_coupling hμ c hR hω hFree C t

/-- The real proper rank-one problem supplies one corrected Γ on the
reference product. Both directions identify actual representatives
by the original physical complete flow, and the actual original
reduced forms satisfy the signed comparison on the common Q. -/
theorem literal_original_proper_flow_reduced_family (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    ∃ C : CFlow,
    letI := bookNativeBandProductChartedSpace (F:=EF) (Z:=Q) C.bump.rIn
    letI := bookNativeBandProductChartedSpace (F:=EL) (Z:=L) C.bump.rIn
    ∃ (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2),
      Γ.IsSmooth ∧ Γ.IsClosed ∧
      Form.pullback (E:=EL×ℝ) (fun x : Band(C)=>(π x.1,x.2)) Γ=
        actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0 ∧
      Form.pullback (E:=EF) (fun q : Q=>(q,bookNativeBandZero C.bump.rIn C.bump.rIn_pos)) Γ=
        (actualFreeOriginalReducedSymplectic hμ c hω hR hFree).form ∧
      ∀ t : Clock(C),
        let a := level(t.val)
        let La := ActualNativeFixedLevel μ a
        let Qa := ActualOriginalLiteralMomentOrbitSpace μ hμ a
        let p := actualOriginalLiteralFixedLevelOrbitClass μ hμ a
        letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
        letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
        ∃ e : Diffeomorph IF IF Q Qa ∞,
          (∀ z : L, ∃ y : La, y.val=C.flow.eval (z.val,t.val) ∧ e (π z)=p y) ∧
          (∀ y : La, ∃ z : L, z.val=C.flow.eval (y.val,-t.val) ∧ e.symm (p y)=π z) ∧
          Form.pullback (E:=EF) (fun q : Q=>(q,t)) Γ=
            Form.pullback (E:=EF) e
              (actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)).form+
              t.val • K0.beta := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  obtain ⟨C,K0,Γ,⟨hΓs,hΓc,hΓ⟩,_⟩ := exists_actual_rank_one_original_proper_basic_tube hμ c hR hω hFree hP
  refine ⟨C,K0,Γ,hΓs,hΓc,hΓ,actual_rank_one_original_fixed_clock_reference_form hμ c hR hω hFree C K0 Γ hΓ,?_⟩
  intro t
  let a := level(t.val)
  letI := actualOriginalRegularLevelChartedSpace hμ a rankAt(C,t)
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
  letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
  let f := actualRankOneOriginalFlowLayerDiffeomorph hμ c hR C t
  let e := actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t
  exact ⟨e,
    fun z=>⟨f z,rfl,actual_rank_one_original_flow_layer_quotient_class hμ hω c hR hFree C t z⟩,
    fun y=>⟨f.symm y,rfl,actual_rank_one_original_flow_layer_quotient_inverse_class hμ hω c hR hFree C t y⟩,
    actual_rank_one_original_fixed_clock_reduced_form hμ c hR hω hFree C t K0 Γ hΓ⟩

#print axioms literal_original_fixed_clock_ambient
#print axioms literal_original_proper_flow_reduced_family
end CannasHarness.Smooth.Ch30OriginalFixedLayerIndependent
