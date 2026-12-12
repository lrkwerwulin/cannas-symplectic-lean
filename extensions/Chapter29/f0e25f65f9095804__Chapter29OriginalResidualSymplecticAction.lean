import CannasHarness.Chapter29OriginalResidualTorusAction

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalResidualSymplecticAction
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
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalReducedSymplecticForm

section PullbackComposition
variable {E1 E2 E3 X1 X2 X3 : Type*}
  [NormedAddCommGroup E1] [NormedSpace ℝ E1]
  [NormedAddCommGroup E2] [NormedSpace ℝ E2]
  [NormedAddCommGroup E3] [NormedSpace ℝ E3]
  [TopologicalSpace X1] [ChartedSpace E1 X1]
  [TopologicalSpace X2] [ChartedSpace E2 X2]
  [TopologicalSpace X3] [ChartedSpace E3 X3]
  (f : X1→X2) (g : X2→X3) (k : ℕ) (w : Form E3 X3 k)
  (hf : ContMDiff 𝓘(ℝ,E1) 𝓘(ℝ,E2) ∞ f)
  (hg : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E3) ∞ g)

include hf hg

/-- Exact native tensor pullback composition, no invertibility input. -/
theorem nativeFormPullback_comp : Form.pullback (E := E1) f (Form.pullback (E := E2) g w)=
    Form.pullback (E := E1) (g∘f) w := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro vs
  change w (g (f p)) (fun i↦mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) g (f p)
    (mfderiv 𝓘(ℝ,E1) 𝓘(ℝ,E2) f p (vs i)))=
    w (g (f p)) (fun i↦mfderiv 𝓘(ℝ,E1) 𝓘(ℝ,E3) (g∘f) p (vs i))
  rw [mfderiv_comp p (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  rfl
end PullbackComposition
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





local notation "eta0" => originalLevelOmega Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "beta0" => originalReducedForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "TD" => S.indices→Circle
local notation "HT" => CircleProductModel S.indices
local notation "TR" => Fin n→Circle
local notation "HR" => CircleProductModel (Fin n)
local notation "act" => actualFullTorusQuotientAction Gamma normal bounds Z0 P S

/-- The WHOLE original torus preserves j*omega0 on the actual level. -/
theorem actualFullTorusLevelForm_invariant (g : TD) :
    letI := (B0).chartedSpace
    Form.pullback (E := HZ) (actualKernelZeroRotation Gamma normal bounds S.indices g) eta0=eta0 := by
  letI := (B0).chartedSpace
  let a : Z→Z := actualKernelZeroRotation Gamma normal bounds S.indices g
  let j : Z→S.indices→ℂ := Subtype.val
  let L := actualComplexPhaseLinear S.indices g
  have ha : ContMDiff 𝓘(ℝ,HZ) 𝓘(ℝ,HZ) ∞ a := actualKernelZeroRotation_contMDiff
    Gamma normal bounds S.indices (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts) g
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
  exact actualComplexStandardOmega_phase_invariant S.indices g _ _

/-- Genuine symplectic invariance on the entire SAME quotient, using
literal pi*beta=j*omega0 and its proved injective pullback. -/
theorem actualFullTorusQuotientForm_invariant (g : TD) :
    letI := CSN
    letI := standardCircleProductChartedSpace S.indices
    letI := (B0).chartedSpace
    letI := CSQ
    Form.pullback (E := HQ) (act g) beta0=beta0 := by
  letI := CSN
  letI := standardCircleProductChartedSpace S.indices
  letI := (B0).chartedSpace
  letI := CSQ
  let r : Z→Z := actualKernelZeroRotation Gamma normal bounds S.indices g
  have hr := actualKernelZeroRotation_contMDiff Gamma normal bounds S.indices
    (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts) g
  have ha : ContMDiff 𝓘(ℝ,HQ) 𝓘(ℝ,HQ) ∞ (act g) :=
    (actualFullTorusQuotientAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).comp
      ((contMDiff_const (c := g)).prodMk contMDiff_id)
  have hp := actualOriginalZeroQuotientProjection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  apply originalReducedForm_unique Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  calc
    Form.pullback (E := HZ) pi0 (Form.pullback (E := HQ) (act g) beta0)=
      Form.pullback (E := HZ) ((act g)∘pi0) beta0 := nativeFormPullback_comp pi0 (act g) 2 beta0 hp ha
    _ = Form.pullback (E := HZ) (pi0∘r) beta0 := rfl
    _ = Form.pullback (E := HZ) r (Form.pullback (E := HZ) pi0 beta0) :=
      (nativeFormPullback_comp r pi0 2 beta0 hr hp).symm
    _ = Form.pullback (E := HZ) r eta0 := congrArg (Form.pullback (E := HZ) r)
      (originalReducedForm_spec Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).2
    _ = eta0 := actualFullTorusLevelForm_invariant Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts g

/-- The actual residual SmoothAction is SYMPLECTIC for the exact
already frozen reduced SymplecticForm, not a new chosen form. -/
theorem actualResidualTorusAction_symplectic :
    letI := CSN
    letI := standardCircleProductChartedSpace (Fin n)
    letI := (B0).chartedSpace
    letI := CSQ
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (actualResidualTorusSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).IsSymplectic
      (actualOriginalReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts) := by
  letI := CSN
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductChartedSpace S.indices
  letI := (B0).chartedSpace
  letI := CSQ
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  intro t
  exact actualFullTorusQuotientForm_invariant Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (actualResidualTorusSection Gamma normal bounds P S hCompact q hq hPrim hCharts t)

end CannasHarness.Chapter29OriginalResidualSymplecticAction
