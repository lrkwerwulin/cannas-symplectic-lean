import CannasHarness.Chapter28RadialActionNativeDerivatives
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.Alternating.Topology

/-! Actual G invariance of the literal radial one-form candidate. A
continuous LINEAR EQUIVALENCE commutes with the interval integral even
without an integrability premise; no arbitrary linear functional is
incorrectly interchanged with a potentially nonintegrable integral.
Primitive regularity and its exterior equation remain separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold Interval
namespace CannasHarness.Chapter28ActualRelativeCandidateInvariance

section LinearIntegral
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Correct unconditional interval-integral transport by a genuine
continuous linear EQUIVALENCE, covering the nonintegrable case as well. -/
theorem linearEquiv_intervalIntegral_comm (A : V ≃L[ℝ] W) (f : ℝ → V) (a b : ℝ) :
    (∫ t in a..b, A (f t)) = A (∫ t in a..b, f t) := by
  simp_rw [intervalIntegral,A.integral_comp_comm,A.map_sub]
end LinearIntegral

section OneForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Genuine invertible pullback on continuous alternating one-tensors. -/
def oneFormPullback (A : E ≃L[ℝ] E) :
    (E [⋀^Fin 1]→L[ℝ] ℝ) ≃L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  A.symm.continuousAlternatingMapCongrLeft

theorem oneFormPullback_actual (A : E ≃L[ℝ] E) (w : E [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormPullback A w = w.compContinuousLinearMap A.toContinuousLinearMap := rfl

theorem oneFormPullback_eval (A : E ≃L[ℝ] E) (w : E [⋀^Fin 1]→L[ℝ] ℝ) (v : E) :
    oneFormPullback A w ![v] = w ![A v] := by
  change w (A ∘ ![v]) = w ![A v]
  congr 1
  funext i
  fin_cases i
  rfl
end OneForm

open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualRelativeHomotopyCandidate
open CannasHarness.Chapter28RadialActionNativeDerivatives
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (P : ActualRadialOrbitTube ψ p C)

/-- Actual original G-action invariance of the supplied two-tensor.
This is NOT silently inferred from symplectic preservation only at p. -/
def ActualActionInvariantTwo (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ (a : G) (q : TubeQuotient P.tube) (u v : E),
    beta (quotientAction P.tube a q)
      ![nativeActionDifferential P.tube a q u,nativeActionDifferential P.tube a q v] = beta q ![u,v]

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Explicit evaluation of the actual native homotopy integrand. -/
theorem relativeIntegrand_eval
    (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (q : TubeQuotient P.tube) (t : ℝ) (v : E) :
    relativeIntegrand P.tube beta q t ![v] =
      beta (radialMap P.tube t q) ![radialVelocity P.tube t q,radialSpatialDifferential P.tube t q v] := by
  simp only [relativeIntegrand,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Native temporal/spatial derivative identities yield the actual
integrand equivariance, before any integration or primitive theorem. -/
theorem relativeIntegrand_action_pullback
    (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hInv : ActualActionInvariantTwo P beta)
    (t : ℝ) (ht : |t| ≤ 1) (a : G) (q : TubeQuotient P.tube) :
    oneFormPullback (nativeActionDifferential P.tube a q)
      (relativeIntegrand P.tube beta (quotientAction P.tube a q) t) =
      relativeIntegrand P.tube beta q t := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  rw [hv,oneFormPullback_eval,relativeIntegrand_eval,relativeIntegrand_eval,
    radialMap_alltime_G_equivariant,radialVelocity_equivariant P t ht,
    radialSpatialDifferential_equivariant P t ht]
  exact hInv a (radialMap P.tube t q) (radialVelocity P.tube t q) (radialSpatialDifferential P.tube t q (v 0))

/-- ACTUAL integral-candidate G invariance, without an extra assumed
invariant one-form or hidden integrability premise. This is not yet dα. -/
theorem relativeCandidate_action_pullback
    (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hInv : ActualActionInvariantTwo P beta) (a : G) (q : TubeQuotient P.tube) :
    oneFormPullback (nativeActionDifferential P.tube a q)
      (relativeCandidate P.tube beta (quotientAction P.tube a q)) = relativeCandidate P.tube beta q := by
  let A := oneFormPullback (nativeActionDifferential P.tube a q)
  have hEq : (∫ t in (0 : ℝ)..1, A (relativeIntegrand P.tube beta (quotientAction P.tube a q) t)) =
      ∫ t in (0 : ℝ)..1, relativeIntegrand P.tube beta q t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have h01 : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    have habs : |t| ≤ 1 := by rw [abs_of_nonneg h01.1]; exact h01.2
    exact relativeIntegrand_action_pullback P beta hInv t habs a q
  exact (linearEquiv_intervalIntegral_comm A _ 0 1).symm.trans hEq

/-- Traditional pointwise native invariance of the same ACTUAL integral. -/
theorem relativeCandidate_invariant_eval
    (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hInv : ActualActionInvariantTwo P beta) (a : G) (q : TubeQuotient P.tube) (v : E) :
    relativeCandidate P.tube beta (quotientAction P.tube a q) ![nativeActionDifferential P.tube a q v] =
      relativeCandidate P.tube beta q ![v] := by
  have h := congrArg (fun w : E [⋀^Fin 1]→L[ℝ] ℝ ↦ w ![v]) (relativeCandidate_action_pullback P beta hInv a q)
  simpa only [oneFormPullback_eval] using h

end CannasHarness.Chapter28ActualRelativeCandidateInvariance
