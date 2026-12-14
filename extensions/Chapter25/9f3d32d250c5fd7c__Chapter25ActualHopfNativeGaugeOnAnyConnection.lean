import CannasHarness.Chapter25ActualHopfNativeGaugeConnection

/-! Original §25.5 action on any smooth connection on the same
round Hopf circle bundle. Inverse gauge pullback changes it by the
same pulled-back native angular covector as for the reference α.
No smooth structure on the space of connections is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection
open Bundle Set Function
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeRadianLieGroup
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter25ActualHopfNativeGaugeConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  actualHopfRadianGroupChartedSpace actualHopfRadianGroup_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ITB" => ModelWithCorners.tangent IT
local notation "TB" => TangentBundle IT HopfS3

abbrev ActualHopfConnectionCovector := (z : HopfS3) → TangentSpace IT z →L[ℝ] ℝ

def HopfActualGeneratorNormalized (A : ActualHopfConnectionCovector) : Prop :=
  ∀ z, A z (actualHopfVerticalGenerator z) = 1

def HopfActualFixedPhaseInvariant (A : ActualHopfConnectionCovector) : Prop :=
  ∀ (g : RadianGroup) (z : HopfS3) (v : TangentSpace IT z),
    A (rotate g z) (mfderiv IT IT (rotate g) z v) = A z v

def HopfActualNativeSmoothConnection (A : ActualHopfConnectionCovector) : Prop :=
  (ContMDiff ITB IR ∞ (fun p : TB => A p.1 p.2)) ∧
    HopfActualGeneratorNormalized A ∧ HopfActualFixedPhaseInvariant A

def actualHopfNativePullback (F : HopfS3 → HopfS3)
    (A : ActualHopfConnectionCovector) (z : HopfS3) :
    TangentSpace IT z →L[ℝ] ℝ :=
  (A (F z)).comp (mfderiv IT IT F z)

def actualHopfAngularCorrection (f : HopfS2 → RadianGroup) (z : HopfS3) :
    TangentSpace IT z →L[ℝ] ℝ :=
  (actualHopfGaugeBaseAngular f (actualHopfRound z)).comp
    (mfderiv IT IB actualHopfRound z)

private theorem projected_derivative (F : HopfS3 → HopfS3)
    (hF : ContMDiff IT IT ∞ F) (he : actualHopfRound ∘ F = actualHopfRound)
    (z : HopfS3) (v : TangentSpace IT z) :
    (mfderiv IT IB actualHopfRound (F z) (mfderiv IT IT F z v) : ℂ) =
      mfderiv IT IB actualHopfRound z v := by
  have hP : MDifferentiableAt IT IB actualHopfRound (F z) :=
    actualHopfRound_contMDiff.mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (f := F) (g := actualHopfRound) z hP
    (hF.mdifferentiableAt (by simp)) v
  rw [he] at h
  exact h.symm

private theorem projected_derivative_rotate (g : RadianGroup) (z : HopfS3)
    (v : TangentSpace IT z) :
    (mfderiv IT IB actualHopfRound (rotate g z) (mfderiv IT IT (rotate g) z v) : ℂ) =
      mfderiv IT IB actualHopfRound z v :=
  projected_derivative (rotate g) (actualHopfConnection_rotate_contMDiff g)
    (funext (actualHopfRound_rotation g)) z v

private theorem normalized_difference_horizontal (A : ActualHopfConnectionCovector)
    (hA : HopfActualGeneratorNormalized A) (z : HopfS3) (v : TangentSpace IT z)
    (hv : mfderiv IT IB actualHopfRound z v = 0) :
    (A z - actualHopfConnection z) v = 0 := by
  have h : v ∈ (mfderiv IT IB actualHopfRound z).ker := hv
  rw [actualHopfRound_mfderiv_kernel] at h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  rw [← hc,map_smul]
  change c • (A z (actualHopfVerticalGenerator z) -
    actualHopfConnection z (actualHopfVerticalGenerator z)) = (0 : ℝ)
  rw [hA z,actualHopfConnection_generator_one,sub_self,smul_zero]

/-- For a possibly nonconstant gauge, compare its derivative with the
derivative of its genuine phase frozen at z. The difference is in the
actual kernel of dπ, so the invariant horizontal difference A−α cannot
see it. This does not assume that difference has already descended. -/
theorem actualHopfConnectionDifference_pullback_fixed (A : ActualHopfConnectionCovector)
    (hA : HopfActualGeneratorNormalized A) (hI : HopfActualFixedPhaseInvariant A)
    (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f) (z : HopfS3) :
    actualHopfNativePullback (actualHopfGaugeAct f)
      (fun w => A w - actualHopfConnection w) z = A z - actualHopfConnection z := by
  apply ContinuousLinearMap.ext
  intro v
  let g := f (actualHopfRound z)
  let w := rotate g z
  let X : TangentSpace IT w := mfderiv IT IT (actualHopfGaugeAct f) z v
  let Y : TangentSpace IT w := mfderiv IT IT (rotate g) z v
  have hX : (mfderiv IT IB actualHopfRound w X : ℂ) = mfderiv IT IB actualHopfRound z v :=
    projected_derivative (actualHopfGaugeAct f) (actualHopfGaugeAct_contMDiff f hf)
      (funext (actualHopfGaugeAct_over_base f)) z v
  have hY : (mfderiv IT IB actualHopfRound w Y : ℂ) = mfderiv IT IB actualHopfRound z v :=
    projected_derivative_rotate g z v
  have hV : mfderiv IT IB actualHopfRound w (X - Y) = 0 := by
    rw [map_sub,hX,hY,sub_self]
  have he : (A w - actualHopfConnection w) X = (A w - actualHopfConnection w) Y := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact normalized_difference_horizontal A hA w (X-Y) hV
  change (A w - actualHopfConnection w) X = (A z - actualHopfConnection z) v
  rw [he]
  change A (rotate g z) (mfderiv IT IT (rotate g) z v) -
    actualHopfConnection (rotate g z) (mfderiv IT IT (rotate g) z v) =
      A z v - actualHopfConnection z v
  rw [hI g z v,actualHopfConnection_fixed_phase_invariant g z v]

theorem actualHopfAnyConnectionGauge_inverse_formula (A : ActualHopfConnectionCovector)
    (hA : HopfActualGeneratorNormalized A) (hI : HopfActualFixedPhaseInvariant A)
    (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f) (z : HopfS3) :
    actualHopfNativePullback (actualHopfGaugeDiffeomorph f hf).symm A z =
      A z - actualHopfAngularCorrection f z := by
  let F : HopfS3 → HopfS3 := (actualHopfGaugeDiffeomorph f hf).symm
  let g : HopfS2 → RadianGroup := fun b => (f b)⁻¹
  have hg : ContMDiff IB IR ∞ g := actualHopfRadianGroup_inv_contMDiff.comp hf
  have hD : actualHopfNativePullback F (fun w => A w - actualHopfConnection w) z =
      A z - actualHopfConnection z := actualHopfConnectionDifference_pullback_fixed A hA hI g hg z
  have hAlpha := actualHopfGaugeAlpha_inverse_pullback f hf z
  apply ContinuousLinearMap.ext
  intro v
  let w := F z
  let u : TangentSpace IT w := mfderiv IT IT F z v
  have h₁ : A w u - actualHopfConnection w u = A z v - actualHopfConnection z v :=
    DFunLike.congr_fun hD v
  have h₂ : actualHopfConnection w u = actualHopfConnection z v -
      actualHopfAngularCorrection f z v := DFunLike.congr_fun hAlpha v
  change A w u = A z v - actualHopfAngularCorrection f z v
  linarith

theorem actualHopfAngularCorrection_fixed_phase (f : HopfS2 → RadianGroup) :
    HopfActualFixedPhaseInvariant (actualHopfAngularCorrection f) := by
  intro g z v
  let u : ℂ := mfderiv IT IB actualHopfRound z v
  change actualHopfGaugeBaseAngular f (actualHopfRound (rotate g z))
      (mfderiv IT IB actualHopfRound (rotate g z) (mfderiv IT IT (rotate g) z v)) =
    actualHopfGaugeBaseAngular f (actualHopfRound z) u
  exact (congrArg (fun t : ℂ => actualHopfGaugeBaseAngular f (actualHopfRound (rotate g z)) t)
    (projected_derivative_rotate g z v)).trans
    (congrArg (fun b : HopfS2 => actualHopfGaugeBaseAngular f b u) (actualHopfRound_rotation g z))

theorem actualHopfAnyConnectionGauge_preserves (A : ActualHopfConnectionCovector)
    (hA : HopfActualNativeSmoothConnection A)
    (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f) :
    HopfActualNativeSmoothConnection
      (actualHopfNativePullback (actualHopfGaugeDiffeomorph f hf).symm A) := by
  obtain ⟨hS,hV,hI⟩ := hA
  let F : HopfS3 → HopfS3 := (actualHopfGaugeDiffeomorph f hf).symm
  have hF : ContMDiff IT IT ∞ F := (actualHopfGaugeDiffeomorph f hf).contMDiff_invFun
  have hLift : ContMDiff ITB ITB ∞ (tangentMap IT IT F) :=
    hF.contMDiff_tangentMap (by simp)
  have hEq : ∀ z, actualHopfNativePullback F A z = A z - actualHopfAngularCorrection f z :=
    actualHopfAnyConnectionGauge_inverse_formula A hV hI f hf
  refine ⟨hS.comp hLift,?_,?_⟩
  · intro z
    change actualHopfNativePullback F A z (actualHopfVerticalGenerator z) = 1
    rw [hEq]
    change A z (actualHopfVerticalGenerator z) - actualHopfGaugeBaseAngular f (actualHopfRound z)
      (mfderiv IT IB actualHopfRound z (actualHopfVerticalGenerator z)) = 1
    rw [hV z,actualHopfVerticalGenerator_in_kernel,map_zero,sub_zero]
  · intro g z v
    change actualHopfNativePullback F A (rotate g z) (mfderiv IT IT (rotate g) z v) =
      actualHopfNativePullback F A z v
    rw [hEq,hEq]
    change A (rotate g z) (mfderiv IT IT (rotate g) z v) -
      actualHopfAngularCorrection f (rotate g z) (mfderiv IT IT (rotate g) z v) =
      A z v - actualHopfAngularCorrection f z v
    rw [hI g z v,actualHopfAngularCorrection_fixed_phase f g z v]

/-- The original minus sign on each genuine local real-angle chart;
the global correction above does not depend on a global angle. -/
theorem actualHopfAnyConnectionGauge_inverse_on_window (A : ActualHopfConnectionCovector)
    (hA : HopfActualGeneratorNormalized A) (hI : HopfActualFixedPhaseInvariant A)
    (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f)
    (z : HopfS3) (a : ℝ)
    (hz : f (actualHopfRound z) ∈
      (actualCircleWindow (2*Real.pi) Real.two_pi_pos a).target)
    (v : TangentSpace IT z) :
    actualHopfNativePullback (actualHopfGaugeDiffeomorph f hf).symm A z v =
      ((· - ·) : ℝ → ℝ → ℝ) (A z v) (mfderiv IB IR
        ((actualCircleWindow (2*Real.pi) Real.two_pi_pos a).symm ∘ f) (actualHopfRound z)
        (mfderiv IT IB actualHopfRound z v)) := by
  rw [actualHopfAnyConnectionGauge_inverse_formula A hA hI f hf z]
  change A z v - actualHopfGaugeBaseAngular f (actualHopfRound z)
    (mfderiv IT IB actualHopfRound z v) = _
  rw [actualHopfGaugeBaseAngular_on_window f hf (actualHopfRound z) a hz]

#print axioms actualHopfConnectionDifference_pullback_fixed
#print axioms actualHopfAnyConnectionGauge_inverse_formula
#print axioms actualHopfAngularCorrection_fixed_phase
#print axioms actualHopfAnyConnectionGauge_preserves
#print axioms actualHopfAnyConnectionGauge_inverse_on_window
end CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection
