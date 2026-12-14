import CannasHarness.Chapter30ActualOriginalFlowLayerQuotient

/-! The actual descended closed coupling restricts on each fixed clock
to the real reduced form transported by the physical flow's orbit
diffeomorphism, plus the same weighted reference curvature. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch30FiniteCoverVolume Ch27NativePullback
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
local instance actualNativeReducedLayerCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K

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

/-- The requested identity on the literal reference level. The clock
used to pull back the ambient form and the basic descent is identical. -/
theorem actual_rank_one_original_fixed_clock_coupling (C : CFlow) (t : Clock(C)) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∀ (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2),
      Form.pullback (E:=EL×ℝ) (actualNativeStockClockProjection π C.bump.rIn) Γ=
        actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0 →
      Form.pullback (E:=EL) π (Form.pullback (E:=EF) (actualNativeClockSection t) Γ)=
        Form.pullback (E:=EL) ((actualRankOneOriginalRawFlowTube hμ c hR C).slice t) w.form+
          t.val • Form.pullback π K0.beta := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro K0 Γ hΓ
  let U := actualRankOneOriginalRawFlowTube hμ c hR C
  exact actual_native_fixed_clock_basic_form t U.map U.map_smooth w.form _
    K0.alpha_smooth K0.beta π (Atlas).projectionSmooth K0.derivative_eq_pullback Γ hΓ

/-- The induced diffeomorphism transports the literal reduced form
of the original level at the signed clock. Its pullback upstairs is
the original ambient form at the exact same fixed-time slice. -/
theorem actual_rank_one_original_quotient_flow_reduced_pullback (C : CFlow) (t : Clock(C)) :
    let a := level(t.val)
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
    letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
    Form.pullback (E:=EL) π (Form.pullback (E:=EF)
        (actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t)
        (actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)).form)=
      Form.pullback (E:=EL) ((actualRankOneOriginalRawFlowTube hμ c hR C).slice t) w.form := by
  let a := level(t.val)
  let La := ActualNativeFixedLevel μ a
  let Qa := ActualOriginalLiteralMomentOrbitSpace μ hμ a
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actualOriginalRegularLevelChartedSpace hμ a rankAt(C,t)
  letI := actual_original_regular_level_isManifold hμ a rankAt(C,t)
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
  letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
  let πt : La→Qa := actualOriginalLiteralFixedLevelOrbitClass μ hμ a
  let F := actualRankOneOriginalFlowLayerDiffeomorph hμ c hR C t
  let e := actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t
  let ωt := (actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)).form
  let i : La→M := Subtype.val
  have hp : ContMDiff IL IF ∞ π := actual_original_free_principal_projection_smooth hμ c hω hR hFree
  have hpt : ContMDiff IL IF ∞ πt :=
    actual_original_free_principal_projection_smooth hμ a hω rankAt(C,t) freeAt(C,t)
  have hi : ContMDiff IL IS ∞ i := actual_original_regular_level_inclusion_smooth hμ a rankAt(C,t)
  have he : (e : Q→Qa) ∘ π=πt ∘ F :=
    funext (actual_rank_one_original_flow_layer_quotient_class hμ hω c hR hFree C t)
  have hR' : Form.pullback (E:=EL) πt ωt=Form.pullback (E:=EL) i w.form :=
    actual_original_free_principal_level_reduced_pullback hμ a hω rankAt(C,t) freeAt(C,t)
  calc
    _ = Form.pullback (E:=EL) ((e : Q→Qa) ∘ π) ωt :=
      (actual_native_cover_form_pullback_comp π e hp e.contMDiff ωt).symm
    _ = Form.pullback (E:=EL) (πt ∘ F) ωt := congrArg (fun f=>Form.pullback (E:=EL) f ωt) he
    _ = Form.pullback (E:=EL) F (Form.pullback (E:=EL) πt ωt) :=
      actual_native_cover_form_pullback_comp F πt F.contMDiff hpt ωt
    _ = Form.pullback (E:=EL) F (Form.pullback (E:=EL) i w.form) := by rw [hR']
    _ = Form.pullback (E:=EL) (i ∘ F) w.form :=
      (actual_native_cover_form_pullback_comp F i F.contMDiff hi w.form).symm
    _ = _ := rfl

/-- Genuine signed fixed-clock formula on the same original reference
quotient. The map to the original quotient at time t is the actual
forward orbit lift, with actual smooth reverse orbit lift. -/
theorem actual_rank_one_original_fixed_clock_reduced_form (C : CFlow) (t : Clock(C)) :
    let a := level(t.val)
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
    letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
    ∀ (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2),
      Form.pullback (E:=EL×ℝ) (actualNativeStockClockProjection π C.bump.rIn) Γ=
        actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0 →
      Form.pullback (E:=EF) (actualNativeClockSection t) Γ=
        Form.pullback (E:=EF)
          (actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t)
          (actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)).form+
          t.val • K0.beta := by
  let a := level(t.val)
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
  letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
  intro _a K0 Γ hΓ
  apply actual_native_stock_basic_pullback_injective Atlas 2
  rw [actual_native_basic_pullback_add,actual_native_fixed_clock_pullback_const_smul,
    actual_rank_one_original_quotient_flow_reduced_pullback hμ c hR hω hFree C t]
  exact actual_rank_one_original_fixed_clock_coupling hμ c hR hω hFree C t K0 Γ hΓ

/-- At the literal zero of the constructed open clock, the descended
correction restricts exactly to the original reference reduced form. -/
theorem actual_rank_one_original_fixed_clock_reference_form (C : CFlow) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    ∀ (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2),
      Form.pullback (E:=EL×ℝ) (actualNativeStockClockProjection π C.bump.rIn) Γ=
        actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0 →
      Form.pullback (E:=EF) (actualNativeClockSection (bookNativeBandZero C.bump.rIn C.bump.rIn_pos)) Γ=
        (actualFreeOriginalReducedSymplectic hμ c hω hR hFree).form := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro K0 Γ hΓ
  let t := bookNativeBandZero C.bump.rIn C.bump.rIn_pos
  let U := actualRankOneOriginalRawFlowTube hμ c hR C
  have h0 : U.slice t=(Subtype.val : L→M) := funext U.zero
  have ht : t.val=0 := rfl
  apply actual_native_stock_basic_pullback_injective Atlas 2
  calc
    _ = Form.pullback (E:=EL) (U.slice t) w.form+t.val • Form.pullback π K0.beta :=
      actual_rank_one_original_fixed_clock_coupling hμ c hR hω hFree C t K0 Γ hΓ
    _ = Form.pullback (E:=EL) (Subtype.val:L→M) w.form := by rw [h0,ht,zero_smul,add_zero]
    _ = _ := (actual_original_free_principal_level_reduced_pullback hμ c hω hR hFree).symm

#print axioms actual_rank_one_original_fixed_clock_coupling
#print axioms actual_rank_one_original_quotient_flow_reduced_pullback
#print axioms actual_rank_one_original_fixed_clock_reduced_form
#print axioms actual_rank_one_original_fixed_clock_reference_form
end CannasHarness.Smooth.Ch30ActualBasicBand
