import CannasHarness.Chapter29OriginalReducedSymplecticForm

/-! ACTUAL reduced native symplectic form on the IDENTICAL original
compact orbit quotient. Literal reduction identity, full smoothness,
all-chart closedness, nondegeneracy, arbitrary-section independence
and uniqueness are conclusions from original input, not hypotheses. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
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
open CannasHarness.Chapter29OriginalComplexStandardForm
open CannasHarness.Chapter29ConstantNativeFormPullback
open CannasHarness.Chapter29OriginalLevelBasicForm
open CannasHarness.Chapter29OriginalReducedSymplecticForm
namespace CannasHarness.ActualOriginalReductionRaw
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

local notation "K0" => LinearMap.ker (actualOriginalRealNormalMap Gamma normal S.indices)


local notation "eta0" => originalLevelOmega Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts

local notation "beta0" => originalReducedForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "red0" => actualOriginalReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "QMan" => actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

example (z u v : S.indices→ℂ) : Form.eval₂ (actualComplexStandardForm S.indices) z u v=actualComplexStandardOmega S.indices u v := rfl
example : Form.IsSmooth (actualComplexStandardForm S.indices) := actualComplexStandardForm_smooth S.indices
example : Form.IsClosed (actualComplexStandardForm S.indices) := actualComplexStandardForm_closed S.indices
example : Form.IsNondegenerate (actualComplexStandardForm S.indices) := actualComplexStandardForm_nondegenerate S.indices
example (g : S.indices→Circle) (u v : S.indices→ℂ) :
    actualComplexStandardOmega S.indices (actualComplexPhaseLinear S.indices g u) (actualComplexPhaseLinear S.indices g v)=actualComplexStandardOmega S.indices u v :=
  actualComplexStandardOmega_phase_invariant S.indices g u v
example : letI := (B0).chartedSpace
    eta0=Form.pullback (E := HZ) (Subtype.val : Z→S.indices→ℂ) (actualComplexStandardForm S.indices) := rfl
example : letI := (B0).chartedSpace
    Form.IsSmooth eta0 := originalLevelOmega_smooth Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
example : letI := (B0).chartedSpace
    Form.IsClosed eta0 := originalLevelOmega_closed Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
example (g : N0) : letI := CSN
    letI := (B0).chartedSpace
    Form.pullback (E := HZ) ((psi).action g) eta0=eta0 :=
  originalLevelOmega_invariant Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts g
example : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    IsBasicTwoForm (F := HQ) psi pi0 eta0 :=
  originalLevelOmega_basic Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∃!B : Form HQ Q0 2,Form.IsSmooth B∧Form.pullback (E := HZ) pi0 B=eta0 :=
  originalReducedForm_exists_unique Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Form.IsSmooth beta0 := originalReducedForm_smooth Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Form.IsClosed beta0 := originalReducedForm_closed Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Form.IsNondegenerate beta0 := originalReducedForm_nondegenerate Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Form.pullback (E := HZ) pi0 beta0=Form.pullback (E := HZ) (Subtype.val : Z→S.indices→ℂ) (actualComplexStandardForm S.indices) :=
  originalReducedForm_pullback Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (U : Set Q0) (s : Q0→Z) (hU : IsOpen U)
    (hs : letI := CSN;letI := (B0).chartedSpace;letI := CSQ;ContMDiffOn 𝓘(ℝ,HQ) 𝓘(ℝ,HZ) ∞ s U)
    (hPi : ∀y∈U,pi0 (s y)=y) (y : Q0) (hy : y∈U) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    beta0 y=Form.pullback (E := HQ) s eta0 y :=
  originalReducedForm_section_value Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts U s hU hs hPi y hy
example (theta : letI := CSN;letI := (B0).chartedSpace;letI := CSQ;Form HQ Q0 2)
    (ht : letI := CSN;letI := (B0).chartedSpace;letI := CSQ;Form.pullback (E := HZ) pi0 theta=eta0) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    theta=beta0 := originalReducedForm_unique Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts theta ht
example : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := QMan
    Nonempty (SymplecticForm HQ Q0) := ⟨red0⟩
example : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := QMan
    Form.pullback (E := HZ) pi0 (red0).form=Form.pullback (E := HZ) (Subtype.val : Z→S.indices→ℂ) (actualComplexStandardForm S.indices) :=
  actualOriginalReducedSymplecticForm_pullback Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : CompactSpace Q0 := actualOriginalZeroQuotientCompactSpace Gamma normal bounds Z0 P S hCompact
example : (inferInstance : TopologicalSpace Q0)=TopologicalSpace.coinduced pi0 (inferInstance : TopologicalSpace Z) := rfl
example (z : Z) : pi0 z=Quotient.mk (actualOriginalZeroOrbitRel Gamma normal bounds Z0 P S) z := rfl
example : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∀b : Q0,∀y∈(chartAt HQ b).target,
      extDerivWithin (Form.inChart beta0 b) (chartAt HQ b).target y=0 :=
  originalReducedForm_closed Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (z : Z) (u v : letI := (B0).chartedSpace;TangentSpace 𝓘(ℝ,HZ) z) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    beta0 (pi0 z) ![mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z u,mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z v]=
      actualComplexStandardOmega S.indices
        (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z u)
        (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z v) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  have h := congrFun (originalReducedForm_spec Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).2 z
  have hv := congrArg (fun A : HZ[⋀^Fin 2]→L[ℝ]ℝ↦A ![u,v]) h
  change beta0 (pi0 z) ((mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z)∘![u,v])=_ at hv
  have hVec : (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z)∘![u,v]=
      ![mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z u,mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z v] := by
    funext i
    fin_cases i <;> rfl
  rw [hVec] at hv
  exact hv
example (z0 : Z) :
    let q0 := actualOriginalLevelMomentBase Gamma normal bounds P S z0
    let hq0 := actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0
    letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q0 hq0 hPrim hCharts
    letI := (B0).chartedSpace
    letI := actualOriginalZeroQuotientChartedSpace_from_level Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z0
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q0 hq0 hPrim hCharts
    Nonempty (SymplecticForm (EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ
      (CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q0 hq0 hPrim hCharts))))) Q0) :=
  ⟨actualOriginalReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact
    (actualOriginalLevelMomentBase Gamma normal bounds P S z0)
    (actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0) hPrim hCharts⟩
end CannasHarness.ActualOriginalReductionRaw

#print axioms CannasHarness.Chapter29ConstantNativeFormPullback.constant_form_smooth
#print axioms CannasHarness.Chapter29ConstantNativeFormPullback.constant_form_closed
#print axioms CannasHarness.Chapter29ConstantNativeFormPullback.constant_form_pullback_smooth
#print axioms CannasHarness.Chapter29ConstantNativeFormPullback.constant_pullback_exterior_zero_on
#print axioms CannasHarness.Chapter29ConstantNativeFormPullback.closed_of_exterior_zero
#print axioms CannasHarness.Chapter29ConstantNativeFormPullback.closed_of_locally_constant_pullbacks
#print axioms CannasHarness.Chapter29OriginalComplexStandardForm.actualComplexStandardAlternating
#print axioms CannasHarness.Chapter29OriginalComplexStandardForm.actualComplexStandardAlternating_eval
#print axioms CannasHarness.Chapter29OriginalComplexStandardForm.actualComplexStandardForm
#print axioms CannasHarness.Chapter29OriginalComplexStandardForm.actualComplexStandardForm_eval
#print axioms CannasHarness.Chapter29OriginalComplexStandardForm.actualComplexStandardForm_smooth
#print axioms CannasHarness.Chapter29OriginalComplexStandardForm.actualComplexStandardForm_closed
#print axioms CannasHarness.Chapter29OriginalComplexStandardForm.actualComplexStandardForm_nondegenerate
#print axioms CannasHarness.Chapter29OriginalComplexStandardForm.actualComplexPhaseLinear
#print axioms CannasHarness.Chapter29OriginalComplexStandardForm.actualComplexPhaseLinear_value
#print axioms CannasHarness.Chapter29OriginalComplexStandardForm.actualComplexStandardOmega_phase_invariant
#print axioms CannasHarness.Chapter29OriginalLevelBasicForm.originalLevelOmega
#print axioms CannasHarness.Chapter29OriginalLevelBasicForm.originalLevelOmega_eval
#print axioms CannasHarness.Chapter29OriginalLevelBasicForm.originalLevelOmega_smooth
#print axioms CannasHarness.Chapter29OriginalLevelBasicForm.originalLevelOmega_closed
#print axioms CannasHarness.Chapter29OriginalLevelBasicForm.originalLevelOmega_invariant
#print axioms CannasHarness.Chapter29OriginalLevelBasicForm.originalLevelOmega_basic
#print axioms CannasHarness.Chapter29OriginalReducedSymplecticForm.originalReducedForm_exists_unique
#print axioms CannasHarness.Chapter29OriginalReducedSymplecticForm.originalReducedForm
#print axioms CannasHarness.Chapter29OriginalReducedSymplecticForm.originalReducedForm_spec
#print axioms CannasHarness.Chapter29OriginalReducedSymplecticForm.originalReducedForm_pullback
#print axioms CannasHarness.Chapter29OriginalReducedSymplecticForm.originalReducedForm_smooth
#print axioms CannasHarness.Chapter29OriginalReducedSymplecticForm.originalReducedForm_section_value
#print axioms CannasHarness.Chapter29OriginalReducedSymplecticForm.originalReducedForm_unique
#print axioms CannasHarness.Chapter29OriginalReducedSymplecticForm.originalReducedForm_nondegenerate
#print axioms CannasHarness.Chapter29OriginalReducedSymplecticForm.originalReducedForm_closed
#print axioms CannasHarness.Chapter29OriginalReducedSymplecticForm.actualOriginalReducedSymplecticForm
#print axioms CannasHarness.Chapter29OriginalReducedSymplecticForm.actualOriginalReducedSymplecticForm_pullback
