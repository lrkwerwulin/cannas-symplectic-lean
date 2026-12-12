import CannasHarness.Chapter29ResidualDiagonalHamiltonian

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29ResidualNativeOrbitVelocity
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
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalResidualSymplecticAction
open CannasHarness.Chapter29OriginalKernelPivotData

open CannasHarness.Chapter29ResidualDiagonalHamiltonian
open CannasHarness.Chapter29OriginalFullTorusQuotientAction
open CannasHarness.Chapter29PredicateLevelNativeMaps
open CannasHarness.Chapter29KernelZeroNativeTangentData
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
local notation "B1" => actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "liftR" => actualResidualRealLift Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "secT" => actualResidualTorusSection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "TR" => Fin n→Circle
local notation "HR" => CircleProductModel (Fin n)
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts

/-- Actual radian one-parameter subgroup for an ORIGINAL D direction
in the derived full integral period basis. -/
def actualResidualParameterExp (v : D) (t : ℝ) : TR :=
  nativeProductExp (fun k : Fin n↦t*((B1).coord k v))
local notation "expR" => actualResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualResidualParameterExp_zero (v : D) : expR v 0=1 := by
  funext k
  change Circle.exp (0*((B1).coord k v))=1
  rw [zero_mul,Circle.exp_zero]

theorem actualResidualParameterExp_contMDiff (v : D) :
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,HR) ∞ (expR v) := by
  letI := standardCircleProductChartedSpace (Fin n)
  apply standardCircleProduct_contMDiff_of_coords (Fin n)
  intro k
  exact (contMDiff_circleExp (m := ∞)).comp
    ((contDiff_id.mul (contDiff_const (c := (B1).coord k v))).contMDiff)

/-- Exact ambient real lift of the actual one-parameter subgroup. -/
theorem actualResidualParameterExp_section (v : D) (t : ℝ) :
    secT (expR v t)=nativeProductExp (t•liftR v) := by
  have h := actualResidualRealLift_exp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts (t•v)
  simpa only [actualResidualParameterExp,map_smul,Pi.smul_apply,smul_eq_mul] using h

/-- The orbit curve is INSIDE the exact old original zero manifold. -/
def actualResidualLevelOrbitCurve (v : D) (z : Z) (t : ℝ) : Z :=
  actualKernelZeroRotation Gamma normal bounds S.indices (secT (expR v t)) z
local notation "curveZ" => actualResidualLevelOrbitCurve Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualResidualLevelOrbitCurve_zero (v : D) (z : Z) : curveZ v z 0=z := by
  change actualKernelZeroRotation Gamma normal bounds S.indices (secT (expR v 0)) z=z
  rw [actualResidualParameterExp_zero,map_one,actualKernelZeroRotation_one]

theorem actualResidualLevelOrbitCurve_contMDiff (v : D) (z : Z) :
    letI := standardCircleProductChartedSpace (Fin n)
    letI := (B0).chartedSpace
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,HZ) ∞ (curveZ v z) := by
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductChartedSpace S.indices
  letI := (B0).chartedSpace
  exact (actualFullTorusLevelAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).comp
    (((actualResidualTorusSection_contMDiff Gamma normal bounds P S hCompact q hq hPrim hCharts).comp
      (actualResidualParameterExp_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v)).prodMk contMDiff_const)

/-- Literal complex curve formula, including every original coordinate. -/
theorem actualResidualLevelOrbitCurve_ambient (v : D) (z : Z) (t : ℝ) (i : S.indices) :
    (curveZ v z t).val i=Complex.exp (((t*liftR v i : ℝ) : ℂ)*Complex.I)*z.val i := by
  change ((secT (expR v t) i : Circle) : ℂ)*z.val i=_
  rw [actualResidualParameterExp_section]
  change (Circle.exp (t*liftR v i) : ℂ)*z.val i=_
  rw [Circle.coe_exp]

/-- Native ambient derivative of that actual curve at identity time. -/
theorem actualResidualLevelOrbitCurve_ambient_hasDerivAt (v : D) (z : Z) :
    HasDerivAt (fun t↦(curveZ v z t).val)
      (actualDiagonalVelocity S.indices z.val (liftR v)) 0 := by
  apply hasFDerivAtFilter_pi'.mpr
  intro i
  change HasDerivAt (fun t : ℝ↦(curveZ v z t).val i) (actualDiagonalVelocity S.indices z.val (liftR v) i) 0
  simp_rw [actualResidualLevelOrbitCurve_ambient]
  have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (liftR v i)).ofReal_comp.mul_const Complex.I).cexp).mul_const (z.val i)
  convert! h using 1
  simp only [actualDiagonalVelocity,id_eq,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul]

/-- Native level vector in the SAME actual atlas, with genuine
inclusion pushforward equal to the original diagonal velocity. -/
def actualResidualLevelVelocity (v : D) (z : Z) :
    letI := (B0).chartedSpace
    TangentSpace 𝓘(ℝ,HZ) z :=
  letI := (B0).chartedSpace
  (actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z).symm
    ⟨actualDiagonalVelocity S.indices z.val (liftR v),actualDiagonalVelocity_tangent Gamma normal S.indices z.val (liftR v)⟩
local notation "velZ" => actualResidualLevelVelocity Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualResidualLevelVelocity_inclusion (v : D) (z : Z) :
    letI := (B0).chartedSpace
    mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z (velZ v z)=
      actualDiagonalVelocity S.indices z.val (liftR v) := by
  letI := (B0).chartedSpace
  rw [←actualOriginalZeroTangentKernelEquiv_comp_inclusion Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z]
  change ((actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z)
    ((actualOriginalZeroTangentKernelEquiv Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z).symm
      ⟨actualDiagonalVelocity S.indices z.val (liftR v),actualDiagonalVelocity_tangent Gamma normal S.indices z.val (liftR v)⟩)).val=_
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- TRUE native derivative of the actual level orbit, not just an
ambient vector labeled as a level tangent. -/
theorem actualResidualLevelOrbitCurve_hasMFDerivAt (v : D) (z : Z) :
    letI := (B0).chartedSpace
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,HZ) (curveZ v z) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (velZ v z)) := by
  letI := (B0).chartedSpace
  have hj := actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
  have hs := actualResidualLevelOrbitCurve_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v z
  have hm := hs.mdifferentiableAt (x := (0 : ℝ)) (by simp)
  have hI := (hj.mdifferentiableAt (x := curveZ v z 0) (by simp)).hasMFDerivAt.comp (0 : ℝ) hm.hasMFDerivAt
  have hA := (actualResidualLevelOrbitCurve_ambient_hasDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v z).hasFDerivAt.hasMFDerivAt
  have he := hasMFDerivAt_unique hI hA
  apply hm.hasMFDerivAt.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  change ℝ at r
  apply actualOriginalZeroInclusion_mfderiv_injective Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z
  have hh := congrArg (fun L : ℝ→L[ℝ](S.indices→ℂ)↦L r) he
  rw [actualResidualLevelOrbitCurve_zero] at hh
  change mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,HZ) (curveZ v z) 0 r)=
    mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z
      (ContinuousLinearMap.toSpanSingleton ℝ (velZ v z) r)
  rw [ContinuousLinearMap.toSpanSingleton_apply,map_smul,actualResidualLevelVelocity_inclusion]
  exact hh

/-- Actual quotient orbit and actual native radian derivative. -/
def actualResidualQuotientOrbitCurve (v : D) (b : Q0) (t : ℝ) : Q0 := resAct (expR v t) b
local notation "curveQ" => actualResidualQuotientOrbitCurve Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

def actualResidualQuotientVelocity (v : D) (b : Q0) :
    letI := CSN;letI := (B0).chartedSpace;letI := CSQ;
    TangentSpace 𝓘(ℝ,HQ) b :=
  letI := CSN;letI := (B0).chartedSpace;letI := CSQ;
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,HQ) (curveQ v b) 0 (1 : ℝ)
local notation "velQ" => actualResidualQuotientVelocity Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualResidualQuotientVelocity_projection (v : D) (z : Z) :
    letI := CSN;letI := (B0).chartedSpace;letI := CSQ;
    velQ v (pi0 z)=mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z (velZ v z) := by
  letI := CSN;letI := (B0).chartedSpace;letI := CSQ
  have h := (actualOriginalZeroQuotientProjection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).mdifferentiableAt (x := z) (by simp)
  have hc := actualResidualLevelOrbitCurve_hasMFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v z
  have hAt : HasMFDerivAt 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 (curveZ v z 0)
      (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z) := by
    rw [actualResidualLevelOrbitCurve_zero]
    exact h.hasMFDerivAt
  have hd := hAt.comp (0 : ℝ) hc
  have he : pi0∘curveZ v z=curveQ v (pi0 z) := rfl
  rw [he] at hd
  have heq := congrArg (fun L : ℝ→L[ℝ]HQ↦L 1) hd.mfderiv
  change velQ v (pi0 z)=mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z ((1 : ℝ)•velZ v z) at heq
  simpa only [one_smul] using heq

/-- Actual native identity tangent of the genuine radian subgroup. -/
def actualResidualNativeGenerator (v : D) :
    letI := standardCircleProductChartedSpace (Fin n);
    TangentSpace 𝓘(ℝ,HR) (1 : TR) :=
  letI := standardCircleProductChartedSpace (Fin n)
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,HR) (expR v) 0 (1 : ℝ)
local notation "genR" => actualResidualNativeGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- Genuine native SmoothAction.fundamental, calibrated by the actual
radian subgroup, agrees with the actual quotient-curve derivative. -/
theorem actualResidualNativeGenerator_fundamental (v : D) (b : Q0) :
    letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n)
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (actualResidualTorusSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).fundamental (genR v) b=velQ v b := by
  letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
  letI := standardCircleProductLieGroup (Fin n)
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  let a := actualResidualTorusSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  have ho : ContMDiff 𝓘(ℝ,HR) 𝓘(ℝ,HQ) ∞ (fun t : TR↦a.action t b) :=
    a.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have he := actualResidualParameterExp_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
  have hd := mfderiv_comp (0 : ℝ) (ho.mdifferentiableAt (x := expR v 0) (by simp)) (he.mdifferentiableAt (by simp))
  rw [actualResidualParameterExp_zero] at hd
  exact (congrArg (fun L : ℝ→L[ℝ]HQ↦L 1) hd).symm

end CannasHarness.Chapter29ResidualNativeOrbitVelocity
