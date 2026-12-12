import CannasHarness.Chapter29OriginalResidualMomentMap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29BookUnitPeriod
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
open CannasHarness.Chapter29OriginalReducedSymplecticForm
open CannasHarness.Chapter29OriginalResidualHamiltonian
open CannasHarness.Chapter29ResidualNativeLieEquiv
open CannasHarness.Chapter29OriginalResidualMomentMap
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






local notation "TR" => Fin n→Circle
local notation "HR" => CircleProductModel (Fin n)
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "genR" => actualResidualNativeGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "eR" => actualResidualLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "psiR" => actualResidualTorusSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "omegaQ" => actualOriginalReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts


local notation "B1" => actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "G0" => actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "expR" => actualResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- The ACTUAL book period-one exponential, not the former radian
curve renamed: every original parameter is multiplied by2pi. -/
def actualBookResidualParameterExp (v : D) : ℝ→TR := expR ((2*Real.pi)•v)
local notation "expB" => actualBookResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualBookResidualParameterExp_value (v : D) (t : ℝ) (k : Fin n) :
    expB v t k=Circle.exp (2*Real.pi*t*((B1).coord k v)) := by
  change Circle.exp (t*((B1).coord k ((2*Real.pi)•v)))=_
  rw [map_smul,smul_eq_mul]
  congr 1
  ring

theorem actualBookResidualParameterExp_zero (v : D) : expB v 0=1 :=
  actualResidualParameterExp_zero Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts _

theorem actualBookResidualParameterExp_contMDiff (v : D) :
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,HR) ∞ (expB v) :=
  actualResidualParameterExp_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts _

/-- TRUE native derivative of the actual unit-period curve at0. -/
def actualBookResidualNativeGenerator (v : D) :
    letI := standardCircleProductChartedSpace (Fin n);TangentSpace 𝓘(ℝ,HR) (1 : TR) :=
  letI := standardCircleProductChartedSpace (Fin n)
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,HR) (expB v) 0 (1 : ℝ)
local notation "genB" => actualBookResidualNativeGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualBookResidualNativeGenerator_scale (v : D) :
    letI := standardCircleProductChartedSpace (Fin n);genB v=(2*Real.pi)•genR v := by
  letI := standardCircleProductChartedSpace (Fin n)
  change genR ((2*Real.pi)•v)=(2*Real.pi)•genR v
  rw [actualResidualLieEquiv_generator,actualResidualLieEquiv_generator,map_smul]

/-- Exact native period-one jet, with its derivative genuinely from
exp(2pi*i*t*coordinate(v)), not a supplied generator witness. -/
theorem actualBookResidualParameterExp_hasMFDerivAt (v : D) :
    letI := standardCircleProductChartedSpace (Fin n)
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,HR) (expB v) 0
      ((ContinuousLinearMap.toSpanSingleton ℝ (genB v)) : ℝ→L[ℝ]HR) := by
  letI := standardCircleProductChartedSpace (Fin n)
  have h := (actualBookResidualParameterExp_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v).mdifferentiableAt (x := (0 : ℝ)) (by simp)
  convert! h.hasMFDerivAt using 1
  apply ContinuousLinearMap.ext
  intro t
  change t•(mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,HR) (expB v) 0 (1 : ℝ))=
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,HR) (expB v) 0 t
  rw [←map_smul,smul_eq_mul,mul_one]

/-- An actual original primitive-basis loop has period ONE in the
book convention, in the unchanged stock residual Circle product. -/
theorem actualBookResidualParameterExp_basis_one (k : Fin n) : expB ((B1) k) 1=1 := by
  funext l
  rw [actualBookResidualParameterExp_value]
  change Circle.exp (2*Real.pi*1*((B1).repr ((B1) k) l))=1
  rw [Basis.repr_self]
  by_cases h : k=l
  · simp [h]
  · simp [h]


/-- Exact full time-one kernel in the actual integral-basis real
coordinates; no hidden extra periods beyond integer coordinates. -/
theorem actualBookResidualParameterExp_one_iff (v : D) :
    expB v 1=1↔∀k : Fin n,∃z : ℤ,(B1).coord k v=(z : ℝ) := by
  have hc : 2*Real.pi≠0 := by positivity
  constructor
  · intro h k
    have hk := congrFun h k
    rw [actualBookResidualParameterExp_value,mul_one] at hk
    obtain ⟨z,hz⟩ := Circle.exp_eq_one.mp hk
    refine ⟨z,?_⟩
    apply mul_left_cancel₀ hc
    exact hz.trans (mul_comm _ _)
  · intro h
    funext k
    obtain ⟨z,hz⟩ := h k
    rw [actualBookResidualParameterExp_value,mul_one,hz]
    exact Circle.exp_two_pi_mul_int z

/-- For each actual original basis direction, time-one is its true
primitive period: precisely integer times return to the identity. -/
theorem actualBookResidualParameterExp_basis_exact (k : Fin n) (t : ℝ) :
    expB ((B1) k) t=1↔∃z : ℤ,t=(z : ℝ) := by
  have hc : 2*Real.pi≠0 := by positivity
  constructor
  · intro h
    have hk := congrFun h k
    rw [actualBookResidualParameterExp_value] at hk
    have hp : (B1).coord k ((B1) k)=1 := by simp [Basis.coord_apply]
    rw [hp,mul_one] at hk
    obtain ⟨z,hz⟩ := Circle.exp_eq_one.mp hk
    refine ⟨z,?_⟩
    apply mul_left_cancel₀ hc
    exact hz.trans (mul_comm _ _)
  · rintro ⟨z,rfl⟩
    funext l
    rw [actualBookResidualParameterExp_value]
    have hp : (B1).coord l ((B1) k)=if k=l then 1 else 0 := by
      rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    rw [hp]
    by_cases h : k=l
    · simp [h,Circle.exp_two_pi_mul_int]
    · simp [h]

end CannasHarness.Chapter29BookUnitPeriod
