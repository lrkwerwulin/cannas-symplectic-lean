import CannasHarness.Chapter29OriginalComplexStandardForm
import CannasHarness.Chapter29ConstantNativeFormPullback
import CannasHarness.Chapter29OriginalQuotientCharacteristic
import CannasHarness.CodexAIGCUnnumbered25BasicSmoothDescent

/-! GENUINE original level pullback and basicness for the unchanged
normal-kernel action and quotient atlas. No basicness/smoothness/
invariance witness is assumed for the source form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalLevelBasicForm
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch25InvariantWedge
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
open CannasHarness.Chapter29OriginalQuotientCharacteristic
open CannasHarness.Chapter29OriginalComplexStandardForm
open CannasHarness.Chapter29ConstantNativeFormPullback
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


/-- Literal native inclusion pullback j*omega0 on the ORIGINAL zero
subtype with the EXACT frozen level atlas. -/
def originalLevelOmega : letI := (B0).chartedSpace;Form HZ Z 2 :=
  letI := (B0).chartedSpace
  Form.pullback (E := HZ) (Subtype.val : Z→S.indices→ℂ) (actualComplexStandardForm S.indices)
local notation "eta0" => originalLevelOmega Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts

theorem originalLevelOmega_eval (z : Z)
    (u v : letI := (B0).chartedSpace;TangentSpace 𝓘(ℝ,HZ) z) :
    letI := (B0).chartedSpace
    Form.eval₂ eta0 z u v=actualComplexStandardOmega S.indices
      (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z u)
      (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z v) := rfl

theorem originalLevelOmega_smooth :
    letI := (B0).chartedSpace
    Form.IsSmooth eta0 := by
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  exact constant_form_pullback_smooth (Subtype.val : Z→S.indices→ℂ)
    (actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts)
    (actualComplexStandardAlternating S.indices)

theorem originalLevelOmega_closed :
    letI := (B0).chartedSpace
    Form.IsClosed eta0 := by
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  apply closed_of_exterior_zero eta0 (originalLevelOmega_smooth Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts)
  intro z
  exact constant_pullback_exterior_zero_on (Subtype.val : Z→S.indices→ℂ) isOpen_univ
    (actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).contMDiffOn
    (actualComplexStandardAlternating S.indices) z (mem_univ _)

/-- Full original kernel-group invariance of the actual restricted
form, from true native inclusion/action chain rule and literal unit
complex multiplication, not assumed from infinitesimal invariance. -/
theorem originalLevelOmega_invariant (g : N0) :
    letI := CSN
    letI := (B0).chartedSpace
    Form.pullback (E := HZ) ((psi).action g) eta0=eta0 := by
  letI := CSN
  letI := (B0).chartedSpace
  let a : Z→Z := (psi).action g
  let j : Z→S.indices→ℂ := Subtype.val
  let L := actualComplexPhaseLinear S.indices g.val
  have ha : ContMDiff 𝓘(ℝ,HZ) 𝓘(ℝ,HZ) ∞ a := (psi).smooth.comp ((contMDiff_const (c := g)).prodMk contMDiff_id)
  have hj := actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
  have hL : ContMDiff 𝓘(ℝ,S.indices→ℂ) 𝓘(ℝ,S.indices→ℂ) ∞ L := L.contDiff.contMDiff
  have hFun : j∘a=L∘j := rfl
  have hD (z : Z) (u : HZ) :
      (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) j (a z))
        (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HZ) a z u)=
      L (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) j z u) := by
    have h1 := mfderiv_comp z (hj.mdifferentiableAt (x := a z) (by simp)) (ha.mdifferentiableAt (x := z) (by simp))
    have h2 := mfderiv_comp z (hL.mdifferentiableAt (x := j z) (by simp)) (hj.mdifferentiableAt (x := z) (by simp))
    rw [hFun] at h1
    rw [mfderiv_eq_fderiv,L.fderiv] at h2
    exact congrArg (fun A : HZ→L[ℝ](S.indices→ℂ)↦A u) (h1.symm.trans h2)
  funext z
  apply ContinuousAlternatingMap.ext
  intro vs
  change actualComplexStandardOmega S.indices
    ((mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) j (a z)) (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HZ) a z (vs 0)))
    ((mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) j (a z)) (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HZ) a z (vs 1)))=
      actualComplexStandardOmega S.indices
        (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) j z (vs 0))
        (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) j z (vs 1))
  rw [hD,hD]
  exact actualComplexStandardOmega_phase_invariant S.indices g.val _ _

/-- ACTUAL basicness for the exact original compact quotient; all
three clauses are proved, none supplied as an input condition. -/
theorem originalLevelOmega_basic :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    IsBasicTwoForm (F := HQ) psi pi0 eta0 := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  refine ⟨originalLevelOmega_smooth Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts,?_,?_⟩
  · intro z u v hu
    exact ((actualOriginalProjection_kernel_characteristic_iff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z u).mp hu) v
  · exact originalLevelOmega_invariant Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

end CannasHarness.Chapter29OriginalLevelBasicForm
