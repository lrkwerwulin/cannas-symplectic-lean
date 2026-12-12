import CannasHarness.Chapter29ResidualNativeOrbitVelocity

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29ResidualNativeLieEquiv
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
open CannasHarness.Chapter29ResidualNativeOrbitVelocity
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





local notation "B1" => actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "TR" => Fin n→Circle
local notation "HR" => CircleProductModel (Fin n)
local notation "expR" => actualResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "genR" => actualResidualNativeGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- The actual full radian exponential parametrized by ORIGINAL D. -/
def actualResidualExponential (v : D) : TR := nativeProductExp (fun k : Fin n↦(B1).coord k v)
local notation "ExpD" => actualResidualExponential Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualResidualExponential_zero : ExpD 0=1 := by
  funext k
  change Circle.exp ((B1).coord k 0)=1
  rw [map_zero,Circle.exp_zero]

theorem actualResidualExponential_contMDiff :
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,HR) ∞ ExpD := by
  letI := standardCircleProductChartedSpace (Fin n)
  apply standardCircleProduct_contMDiff_of_coords (Fin n)
  intro k
  exact (contMDiff_circleExp (m := ∞)).comp (((B1).coord k).toContinuousLinearMap.contDiff.contMDiff)

/-- The ACTUAL derivative of the true exponential at zero. -/
def actualResidualLieDifferential :
    letI := standardCircleProductChartedSpace (Fin n);D→L[ℝ]TangentSpace 𝓘(ℝ,HR) (1 : TR) :=
  letI := standardCircleProductChartedSpace (Fin n)
  mfderiv 𝓘(ℝ,D) 𝓘(ℝ,HR) ExpD 0
local notation "L0" => actualResidualLieDifferential Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualResidualLieDifferential_generator (v : D) :
    letI := standardCircleProductChartedSpace (Fin n);L0 v=genR v := by
  letI := standardCircleProductChartedSpace (Fin n)
  have he := (actualResidualExponential_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).mdifferentiableAt (x := (0 : D)) (by simp)
  have ht : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (fun t : ℝ↦t•v) 0
      (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).hasFDerivAt).hasMFDerivAt
  have hf : HasMFDerivAt 𝓘(ℝ,D) 𝓘(ℝ,HR) ExpD ((0 : ℝ)•v) L0 := by
    rw [zero_smul]
    exact he.hasMFDerivAt
  have hh := hf.comp (0 : ℝ) ht
  have hFun : ExpD∘(fun t : ℝ↦t•v)=expR v := by
    funext t
    funext k
    change Circle.exp ((B1).coord k (t•v))=Circle.exp (t*((B1).coord k v))
    rw [map_smul,smul_eq_mul]
  rw [hFun] at hh
  have hd := congrArg (fun L : ℝ→L[ℝ]HR↦L 1) hh.mfderiv
  change genR v=L0 ((1 : ℝ)•v) at hd
  rw [one_smul] at hd
  exact hd.symm

/-- True native Lie tangent calibrated in the STOCK complex Circle
inclusion: literal i times original real period coordinates. -/
theorem actualResidualNativeGenerator_complex (v : D) :
    letI := standardCircleProductChartedSpace (Fin n)
    mfderiv 𝓘(ℝ,HR) 𝓘(ℝ,Fin n→ℂ) (fun g : TR↦fun k↦(g k : ℂ)) 1 (genR v)=
      (fun k : Fin n↦Complex.I*((B1).coord k v : ℂ)) := by
  letI := standardCircleProductChartedSpace (Fin n)
  let inc : TR→Fin n→ℂ := fun g k↦(g k : ℂ)
  have hi := standardCircleProduct_complex_coe_contMDiff (Fin n)
  have he := actualResidualParameterExp_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
  have hd := mfderiv_comp (0 : ℝ) (hi.mdifferentiableAt (x := expR v 0) (by simp)) (he.mdifferentiableAt (by simp))
  rw [actualResidualParameterExp_zero] at hd
  have hA : HasDerivAt (inc∘expR v) (fun k : Fin n↦Complex.I*((B1).coord k v : ℂ)) 0 := by
    apply hasFDerivAtFilter_pi'.mpr
    intro k
    change HasDerivAt (fun t : ℝ↦(Circle.exp (t*((B1).coord k v)) : ℂ)) (Complex.I*((B1).coord k v : ℂ)) 0
    simp_rw [Circle.coe_exp]
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const ((B1).coord k v)).ofReal_comp.mul_const Complex.I).cexp
    convert! h using 1
    simp only [id_eq,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul]
    ring
  have hEval : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin n→ℂ) (inc∘expR v) 0 (1 : ℝ)=
      (fun k : Fin n↦Complex.I*((B1).coord k v : ℂ)) := by
    exact (congrArg (fun L : ℝ→L[ℝ](Fin n→ℂ)↦L (1 : ℝ)) hA.hasFDerivAt.hasMFDerivAt.mfderiv).trans (one_smul ℝ _)
  exact (congrArg (fun L : ℝ→L[ℝ](Fin n→ℂ)↦L 1) hd).symm.trans hEval

/-- Injectivity is PROVED by the actual inclusion derivative and full
original basis coordinates, not by faithful-continuous=>Lie inference. -/
theorem actualResidualLieDifferential_injective :
    letI := standardCircleProductChartedSpace (Fin n);Function.Injective L0 := by
  letI := standardCircleProductChartedSpace (Fin n)
  intro v w h
  have hgen : genR v=genR w :=
    (actualResidualLieDifferential_generator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v).symm.trans
      (h.trans (actualResidualLieDifferential_generator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts w))
  have hv := actualResidualNativeGenerator_complex Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
  have hw := actualResidualNativeGenerator_complex Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts w
  rw [hgen] at hv
  have hh := hv.symm.trans hw
  apply (B1).repr.injective
  apply Finsupp.ext
  intro k
  change (B1).coord k v=(B1).coord k w
  have hk := congrFun hh k
  exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hk)

/-- Genuine continuous-linear isomorphism to the native identity
Lie tangent is the true exponential derivative, not a relabeled model. -/
def actualResidualLieEquiv :
    letI := standardCircleProductChartedSpace (Fin n);D≃L[ℝ]TangentSpace 𝓘(ℝ,HR) (1 : TR) := by
  letI := standardCircleProductChartedSpace (Fin n)
  change D≃L[ℝ]HR
  have hD : Module.finrank ℝ D=n := by simpa using Module.finrank_eq_card_basis (B1)
  have hHR : Module.finrank ℝ HR=n := by
    simp only [CircleProductModel,Module.finrank_pi_fintype,finrank_euclideanSpace_fin,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Fintype.card_fin]
  let L : D→L[ℝ]HR := L0
  exact (L.toLinearMap.linearEquivOfInjective
    (actualResidualLieDifferential_injective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)
    (hD.trans hHR.symm)).toContinuousLinearEquiv

theorem actualResidualLieEquiv_generator (v : D) :
    letI := standardCircleProductChartedSpace (Fin n);
    genR v=actualResidualLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v :=
by
  letI := standardCircleProductChartedSpace (Fin n)
  change genR v=L0 v
  exact (actualResidualLieDifferential_generator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v).symm

end CannasHarness.Chapter29ResidualNativeLieEquiv
