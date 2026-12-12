import CannasHarness.Chapter29ResidualNativeOrbitVelocity

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalResidualHamiltonian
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





local notation "liftR" => actualResidualRealLift Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "TR" => Fin n→Circle
local notation "HR" => CircleProductModel (Fin n)
local notation "muA" => actualResidualAmbientMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "velZ" => actualResidualLevelVelocity Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "velQ" => actualResidualQuotientVelocity Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "genR" => actualResidualNativeGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "beta0" => originalReducedForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "psiR" => actualResidualTorusSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "omegaQ" => actualOriginalReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- Actual smooth Hamiltonian function on the SAME quotient. -/
theorem actualResidualHamiltonian_component_smooth (v : D) :
    letI := CSN;letI := (B0).chartedSpace;letI := CSQ;
    ContMDiff 𝓘(ℝ,HQ) 𝓘(ℝ,ℝ) ∞ (fun b : Q0↦muQ b v) := by
  letI := CSN;letI := (B0).chartedSpace;letI := CSQ
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contMDiff.comp
    (actualOriginalResidualMoment_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)

/-- Actual native source derivative equals contraction by the actual
ambient radian velocity, with the exact original positive omega0. -/
theorem actualResidualHamiltonian_source_derivative (v : D) (z : Z) (w : HZ) :
    letI := (B0).chartedSpace;
    mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,ℝ) (fun x : Z↦muA x.val v) z w=
      actualComplexStandardOmega S.indices (actualDiagonalVelocity S.indices z.val (liftR v))
        (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z w) := by
  letI := (B0).chartedSpace
  have hj := (actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).mdifferentiableAt (x := z) (by simp)
  have h := (actualResidualMoment_component_hasFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z.val v).hasMFDerivAt.comp z hj.hasMFDerivAt
  exact congrArg (fun L : HZ→L[ℝ]ℝ↦L w) h.mfderiv

/-- FULL native Hamiltonian equation on the WHOLE original quotient,
for every original D direction and every actual tangent vector. Both
native fundamental and its radian generator were genuinely derived. -/
theorem actualResidualHamiltonian_native_equation (v : D) (b : Q0) (u : HQ) :
    letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n)
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    mfderiv 𝓘(ℝ,HQ) 𝓘(ℝ,ℝ) (fun x : Q0↦muQ x v) b u=
      Form.eval₂ (omegaQ).form b ((psiR).fundamental (genR v) b) u := by
  letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
  letI := standardCircleProductLieGroup (Fin n)
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  obtain ⟨z,rfl⟩ := actualOriginalZeroQuotientProjection_surjective Gamma normal bounds Z0 P S b
  obtain ⟨w,rfl⟩ := actualOriginalZero_projection_mfderiv_surjective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z u
  have hH := actualResidualHamiltonian_component_smooth Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
  have hp := actualOriginalZeroQuotientProjection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  have hd := mfderiv_comp z (hH.mdifferentiableAt (x := pi0 z) (by simp)) (hp.mdifferentiableAt (x := z) (by simp))
  have hs := actualResidualHamiltonian_source_derivative Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v z w
  have hdw := congrArg (fun L : HZ→L[ℝ]ℝ↦L w) hd
  change mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,ℝ) (fun x : Z↦muA x.val v) z w=
    mfderiv 𝓘(ℝ,HQ) 𝓘(ℝ,ℝ) (fun x : Q0↦muQ x v) (pi0 z)
      (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z w) at hdw
  have he := hdw.symm.trans hs
  rw [actualResidualNativeGenerator_fundamental,actualResidualQuotientVelocity_projection]
  have hPull := congrFun (originalReducedForm_spec Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).2 z
  have hVal := congrArg (fun T : HZ[⋀^Fin 2]→L[ℝ]ℝ↦T ![velZ v z,w]) hPull
  have hVec : (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z)∘![velZ v z,w]=
      ![mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z (velZ v z),mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z w] := by
    funext i
    fin_cases i <;> rfl
  change beta0 (pi0 z) ((mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z)∘![velZ v z,w])=
    actualComplexStandardOmega S.indices
      (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z (velZ v z))
      (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z w) at hVal
  rw [hVec,actualResidualLevelVelocity_inclusion] at hVal
  exact he.trans hVal.symm

/-- Genuine canonical IsHamiltonianWithGenerator, not a supplied
Hamiltonian condition or an ambient-only identity. The generator is
the actual native derivative of exp(t*v), in original radians. -/
theorem actualResidualHamiltonian_withGenerator (v : D) :
    letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n)
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (psiR).IsHamiltonianWithGenerator omegaQ (genR v) := by
  letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
  letI := standardCircleProductLieGroup (Fin n)
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  exact ⟨actualResidualTorusAction_symplectic Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts,
    (fun b : Q0↦muQ b v),actualResidualHamiltonian_component_smooth Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v,
    actualResidualHamiltonian_native_equation Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v⟩

end CannasHarness.Chapter29OriginalResidualHamiltonian
