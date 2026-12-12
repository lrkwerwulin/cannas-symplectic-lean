import CannasHarness.Chapter29OriginalKernelLieGroup
import CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
import CannasHarness.Chapter29ActualKernelLevelFree
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! TRUE jointly smooth ORIGINAL kernel action on the literal original
zero-level manifold, with EXACT old level atlas and unchanged diagonal
action. Not an inference from fixed-element smoothness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29OriginalKernelJointLevelAction
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29ActualKernelLevelFree
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29KernelZeroNativeTangentData
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29PredicateLevelNativeMaps
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts

/-- Exact pre-existing SubMulAction instance, exposed on the ORIGINAL
literal zero subtype. This is not a different action. -/
@[reducible]
def actualOriginalKernelZeroMulAction (s : Finset I) :
    MulAction (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 s)).ker
      (ActualOriginalKernelZeroLevel Gamma normal bounds s) :=
  inferInstanceAs (MulAction (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 s)).ker
    (actualComplexKernelMomentLevel Gamma normal bounds s))

/-- Full kernel variable AND actual level variable are jointly native
C-infinity. Both atlases and original diagonal action are unchanged. -/
theorem actualOriginalKernelJointAction_contMDiff :
    letI := CSN
    letI := (B0).chartedSpace
    ContMDiff (𝓘(ℝ,HN).prod 𝓘(ℝ,HZ)) 𝓘(ℝ,HZ) ∞
      (fun p : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker×Z↦actualKernelZeroRotation Gamma normal bounds S.indices p.1.val p.2) := by
  letI := CSN
  letI := (B0).chartedSpace
  have hN := actualOriginalKernel_complex_inclusion_contMDiff Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  have hZ := actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
  have hMul : ContDiff ℝ ∞ (fun p : (S.indices→ℂ)×(S.indices→ℂ)↦p.1*p.2) :=
    contDiff_fst.mul contDiff_snd
  have h := hMul.contMDiff.comp ((hN.comp contMDiff_fst).prodMk_space (hZ.comp contMDiff_snd))
  have hAmbient : ContMDiff (𝓘(ℝ,HN).prod 𝓘(ℝ,HZ)) 𝓘(ℝ,S.indices→ℂ) ∞
      (fun p : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker×Z↦(actualKernelZeroRotation Gamma normal bounds S.indices p.1.val p.2).val) := by
    convert! h using 1
  exact predicateLevelMap_contMDiff
    (fun x↦(actualContinuousKernelMoment_zero_iff Gamma normal bounds S.indices x).symm)
    (fun z↦actualKernelMomentDifferential Gamma normal S.indices z.val)
    (actualZeroNativeChartFamily Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts))
    (actualZeroNativeCoordinateFamily Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts))
    (𝓘(ℝ,HN).prod 𝓘(ℝ,HZ)) _ hAmbient

/-- Actual native ContMDiffSMul for the ORIGINAL inherited action,
not merely an unbundled smooth map on another carrier. -/
theorem actualOriginalKernelContMDiffSMul :
    letI := CSN
    letI := (B0).chartedSpace
    letI := actualOriginalKernelZeroMulAction Gamma normal bounds Z0 S.indices
    ContMDiffSMul 𝓘(ℝ,HN) 𝓘(ℝ,HZ) ∞ (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker Z := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := actualOriginalKernelZeroMulAction Gamma normal bounds Z0 S.indices
  refine ⟨?_⟩
  exact actualOriginalKernelJointAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- Original level-point entry derives the true nonempty-carrier
coordinate internally. NO extra q-in-P/nonemptiness/smooth-action
witness is a hypothesis of this raw entry. -/
theorem actualOriginalKernelJointAction_from_level
    (z0 : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices) :
    let q0 := actualOriginalLevelMomentBase Gamma normal bounds P S z0
    let hq0 := actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0
    letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q0 hq0 hPrim hCharts
    letI := (B0).chartedSpace
    ContMDiff (𝓘(ℝ,CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q0 hq0 hPrim hCharts)).prod 𝓘(ℝ,HZ))
      𝓘(ℝ,HZ) ∞ (fun p : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker×Z↦actualKernelZeroRotation Gamma normal bounds S.indices p.1.val p.2) :=
  actualOriginalKernelJointAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact
    (actualOriginalLevelMomentBase Gamma normal bounds P S z0)
    (actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0) hPrim hCharts

end CannasHarness.Chapter29OriginalKernelJointLevelAction
