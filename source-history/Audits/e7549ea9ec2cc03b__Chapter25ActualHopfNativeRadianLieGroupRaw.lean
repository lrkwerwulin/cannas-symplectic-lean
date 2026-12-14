import CannasHarness.Chapter25ActualHopfNativeRadianLieGroup

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeRadianLieGroup

attribute [local instance] actualHopfRadianGroupChartedSpace hopfS3ChartedSpace hopfUnitPhaseChartedSpace
local instance : MulAction RadianGroup HopfS3 := actualHopfRadianMulAction

theorem rawActualHopfRadianInversionAndConjugation :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun g : RadianGroup => g⁻¹) ∧
    ∀ g : RadianGroup,
      (actualHopfRadianPhaseDiffeomorph g⁻¹).val = star (actualHopfRadianPhaseDiffeomorph g).val :=
  ⟨actualHopfRadianGroup_inv_contMDiff, fun g =>
    congrArg Subtype.val (actualHopfRadianPhaseDiffeomorph_inv g)⟩

theorem rawActualHopfOriginalSmoothLieGroupAction :
    LieGroup 𝓘(ℝ,ℝ) ∞ RadianGroup ∧
    ContMDiffSMul 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 3 → ℝ) ∞ RadianGroup HopfS3 ∧
    (∀ (g : RadianGroup) (z : HopfS3), g • z = rotate g z) :=
  ⟨actualHopfRadianGroup_lieGroup,actualHopfRadian_action_contMDiffSMul,actualHopfRadianSmul_eq_rotate⟩

#print axioms rawActualHopfRadianInversionAndConjugation
#print axioms rawActualHopfOriginalSmoothLieGroupAction
