import CannasHarness.Chapter29OriginalResidualSymplecticAction
import CannasHarness.Chapter29OriginalReducedDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace ActualResidualRawAudit
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch25InvariantWedge
open CannasHarness.Smooth.Ch25BasicDescent
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29OriginalQuotientCharacteristic
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveCoordinateTorusIntersection
open CannasHarness.Chapter29OriginalKernelLieCalibration
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalComplexStandardForm
open CannasHarness.Chapter29ConstantNativeFormPullback
open CannasHarness.Chapter29OriginalLevelBasicForm
open CannasHarness.Chapter29OriginalKernelJointLevelAction
open CannasHarness.Chapter29PredicateLevelNativeMaps
open CannasHarness.Chapter28PivotKernelTorusHomeomorph
open CannasHarness.Chapter29NativePivotPhaseSmoothness
open CannasHarness.Chapter29OriginalFullTorusQuotientAction
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalReducedDimension
open CannasHarness.Chapter29OriginalResidualSymplecticAction
open CannasHarness.Chapter29OriginalReducedSymplecticForm
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "psi" => actualOriginalKernelZeroSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "hfree" => actualOriginalKernelZeroSmoothAction_free Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts




local notation "G0" => actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "C0" => ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "eP" => actualPivotIndexEquiv (G0).index
local notation "A0" => actualSelectedNormalCoordinates Gamma normal (G0).basis S.indices
local notation "TD" => S.indices→Circle
local notation "TR" => Fin n→Circle
local notation "HT" => CircleProductModel S.indices
local notation "HR" => CircleProductModel (Fin n)
local notation "act" => actualFullTorusQuotientAction Gamma normal bounds Z0 P S

local notation "muA" => actualResidualAmbientMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "prT" => actualResidualTorusProjection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "secT" => actualResidualTorusSection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "beta0" => originalReducedForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

example (z : Z) : actualAffineAmbientMoment bounds S.indices z.val=
    (actualOriginalRealNormalMap Gamma normal S.indices).dualMap (muQ (pi0 z)).toLinearMap :=
  actualResidualAmbientMoment_affine_constraint Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
example (z : Z) (i : S.indices) : Complex.normSq (z.val i)=2*(bounds i.val-muQ (pi0 z) (normal i.val).val) :=
  actualResidualAmbientMoment_level_norms Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z i
example : Set.range muQ=P := actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : ContDiff ℝ ∞ muA := actualResidualAmbientMoment_contDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN;letI := (B0).chartedSpace;letI := CSQ;
    ContMDiff 𝓘(ℝ,HQ) 𝓘(ℝ,D→L[ℝ]ℝ) ∞ muQ :=
  actualOriginalResidualMoment_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (g : TD) (z : Z) : act g (pi0 z)=pi0 (actualKernelZeroRotation Gamma normal bounds S.indices g z) := rfl
example (a : N0) (b : Q0) : act a.val b=b := actualFullTorusQuotientAction_kernel Gamma normal bounds Z0 P S a b
example (g h : TD) (b : Q0) : act (g*h) b=act g (act h b) := actualFullTorusQuotientAction_mul Gamma normal bounds Z0 P S g h b
example : letI := standardCircleProductChartedSpace S.indices;letI := (B0).chartedSpace;
    ContMDiff (𝓘(ℝ,HT).prod 𝓘(ℝ,HZ)) 𝓘(ℝ,HZ) ∞
      (fun p : TD×Z↦actualKernelZeroRotation Gamma normal bounds S.indices p.1 p.2) :=
  actualFullTorusLevelAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
example : letI := CSN;letI := standardCircleProductChartedSpace S.indices;letI := (B0).chartedSpace;letI := CSQ;
    ContMDiff (𝓘(ℝ,HT).prod 𝓘(ℝ,HQ)) 𝓘(ℝ,HQ) ∞ (fun p : TD×Q0↦act p.1 p.2) :=
  actualFullTorusQuotientAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (t : TR) : prT (secT t)=t := actualResidualTorusProjection_section Gamma normal bounds P S hCompact q hq hPrim hCharts t
example : (prT).ker=(literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker :=
  actualResidualTorusProjection_kernel Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
example : letI := standardCircleProductChartedSpace (Fin n);letI := standardCircleProductChartedSpace S.indices;
    ContMDiff 𝓘(ℝ,HR) 𝓘(ℝ,HT) ∞ secT := actualResidualTorusSection_contMDiff Gamma normal bounds P S hCompact q hq hPrim hCharts
example : letI := standardCircleProductChartedSpace S.indices;letI := standardCircleProductChartedSpace (Fin n);
    ContMDiff 𝓘(ℝ,HT) 𝓘(ℝ,HR) ∞ prT := actualResidualTorusProjection_contMDiff Gamma normal bounds P S hCompact q hq hPrim hCharts
example (g : TD) (b : Q0) : act g b=resAct (prT g) b := actualResidualTorusAction_factor Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts g b
example (g : TD) (b : Q0) : muQ (act g b)=muQ b := actualOriginalResidualMoment_fullAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts g b
example : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    Nonempty (SmoothAction HR TR HQ Q0) :=
  ⟨actualResidualTorusSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts⟩
example : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    (actualResidualTorusSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).IsSymplectic
      (actualOriginalReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts) :=
  actualResidualTorusAction_symplectic Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (g : TD) : letI := CSN;letI := standardCircleProductChartedSpace S.indices;letI := (B0).chartedSpace;letI := CSQ;
    Form.pullback (E := HQ) (act g) beta0=beta0 := actualFullTorusQuotientForm_invariant Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts g
example : n+Module.finrank ℝ (actualOriginalRealNormalMap Gamma normal S.indices).ker=Fintype.card S.indices :=
  actualOriginalNormalKernel_dimension Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : Module.finrank ℝ HZ=Fintype.card S.indices+n := actualOriginalZeroLevel_dimension Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : Module.finrank ℝ HQ=2*n := actualOriginalZeroQuotient_dimension Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (b : Q0) : letI := CSN;letI := (B0).chartedSpace;letI := CSQ;
    Module.finrank ℝ (TangentSpace 𝓘(ℝ,HQ) b)=2*n := actualOriginalZeroQuotient_tangent_dimension Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b
example (z0 : Z) :
    let q0 := actualOriginalLevelMomentBase Gamma normal bounds P S z0
    let hq0 := actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0
    Set.range (actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q0 hq0 hPrim hCharts)=P :=
  actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact
    (actualOriginalLevelMomentBase Gamma normal bounds P S z0)
    (actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0) hPrim hCharts

end ActualResidualRawAudit

#print axioms CannasHarness.Chapter29OriginalFullTorusQuotientAction.actualFullTorusQuotientAction
#print axioms CannasHarness.Chapter29OriginalFullTorusQuotientAction.actualFullTorusQuotientAction_projection
#print axioms CannasHarness.Chapter29OriginalFullTorusQuotientAction.actualFullTorusQuotientAction_one
#print axioms CannasHarness.Chapter29OriginalFullTorusQuotientAction.actualFullTorusQuotientAction_mul
#print axioms CannasHarness.Chapter29OriginalFullTorusQuotientAction.actualFullTorusQuotientAction_kernel
#print axioms CannasHarness.Chapter29OriginalFullTorusQuotientAction.actualFullTorusLevelAction_contMDiff
#print axioms CannasHarness.Chapter29OriginalFullTorusQuotientAction.actualFullTorusQuotientAction_contMDiff
#print axioms CannasHarness.Chapter29OriginalFullTorusQuotientAction.actualFullTorusQuotientSmoothAction
#print axioms CannasHarness.Chapter29OriginalReducedDimension.actualOriginalNormalKernel_dimension
#print axioms CannasHarness.Chapter29OriginalReducedDimension.actualOriginalZeroLevel_dimension
#print axioms CannasHarness.Chapter29OriginalReducedDimension.actualOriginalZeroQuotient_dimension
#print axioms CannasHarness.Chapter29OriginalReducedDimension.actualOriginalZeroQuotient_tangent_dimension
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualResidualRealBasis
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualResidualAmbientMoment
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualResidualAmbientMoment_basis
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualResidualAmbientMoment_eq_of_norms
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualResidualAmbientMoment_level_norms
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualResidualAmbientMoment_affine_constraint
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualResidualAmbientMoment_mem
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualResidualAmbientMoment_rotation
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualOriginalResidualMoment
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualOriginalResidualMoment_projection
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualOriginalResidualMoment_image
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualResidualAmbientMoment_contDiff
#print axioms CannasHarness.Chapter29OriginalResidualMoment.actualOriginalResidualMoment_contMDiff
#print axioms CannasHarness.Chapter29OriginalResidualSymplecticAction.nativeFormPullback_comp
#print axioms CannasHarness.Chapter29OriginalResidualSymplecticAction.actualFullTorusLevelForm_invariant
#print axioms CannasHarness.Chapter29OriginalResidualSymplecticAction.actualFullTorusQuotientForm_invariant
#print axioms CannasHarness.Chapter29OriginalResidualSymplecticAction.actualResidualTorusAction_symplectic
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualResidualTorusProjection
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualResidualTorusSection
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualResidualTorusSection_pivot
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualResidualTorusSection_free
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualResidualTorusPivotCoordinates
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualResidualTorusProjection_section
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualResidualTorusProjection_kernel
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualResidualTorusSection_contMDiff
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualResidualTorusProjection_contMDiff
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualResidualTorusAction
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualResidualTorusAction_factor
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualOriginalResidualMoment_fullAction
#print axioms CannasHarness.Chapter29OriginalResidualTorusAction.actualResidualTorusSmoothAction
