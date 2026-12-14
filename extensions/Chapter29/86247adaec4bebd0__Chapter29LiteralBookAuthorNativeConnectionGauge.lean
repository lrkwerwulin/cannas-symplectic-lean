import CannasHarness.Chapter29LiteralBookAuthorNativeConnection
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section

open Set Function Topology ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativeConnectionGauge
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction
open CannasHarness.Chapter29LiteralBookAuthorAmbientConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IW" => 𝓘(ℝ,C2)
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold

/-- Angular covector on the actual circle, using the genuine derivative
of its value in ℂ. Its factor is for phase t ↦ exp(2π i t). -/
def bookNativePhasePeriodCovector (a : BookUnitPhase) : TangentSpace IP a →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • ((Complex.imCLM.comp (conj a.val • ContinuousLinearMap.id ℝ ℂ)).comp
    (mfderiv IP IC (Subtype.val : BookUnitPhase → ℂ) a))

theorem bookNativePhasePeriodCovector_eval (a : BookUnitPhase) (u : TangentSpace IP a) :
    bookNativePhasePeriodCovector a u =
      (2 * Real.pi)⁻¹ * (conj a.val * (show ℂ from mfderiv IP IC (Subtype.val : BookUnitPhase → ℂ) a u)).im := rfl

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (a : M → BookUnitPhase) (s : M → BookAuthorIntervalLevel) (p : M)
    (ha : MDifferentiableAt I IP a p) (hs : MDifferentiableAt I IZ s p)
include ha hs

/-- Genuine derivative of varying the phase AND the lifted level point
on the original ambient coordinates. -/
theorem bookAuthorVariablePhase_inclusion_jet (v : TangentSpace I p) :
    bookLevelInclusionJet (bookAuthorNativeDiagonalAct (a p) (s p))
      (mfderiv I IZ (fun q => bookAuthorNativeDiagonalAct (a q) (s q)) p v) =
        (a p).val • bookLevelInclusionJet (s p) (mfderiv I IZ s p v) +
        (show ℂ from mfderiv IP IC (Subtype.val : BookUnitPhase → ℂ) (a p) (mfderiv I IP a p v)) • (s p).val := by
  let a' : M → ℂ := fun q => (a q).val
  let s' : M → C2 := fun q => (s q).val
  let DA : TangentSpace I p →L[ℝ] ℂ :=
    (mfderiv IP IC (Subtype.val : BookUnitPhase → ℂ) (a p)).comp (mfderiv I IP a p)
  let DS : TangentSpace I p →L[ℝ] C2 := (bookLevelInclusionJet (s p)).comp (mfderiv I IZ s p)
  have hA : HasMFDerivAt I IC a' p DA :=
    ((bookNativeUnitPhase_val_contMDiff.mdifferentiable (by simp) (a p)).hasMFDerivAt).comp p ha.hasMFDerivAt
  have hS : HasMFDerivAt I IW s' p DS :=
    (bookLevelInclusion_hasMFDerivAt (s p)).comp p hs.hasMFDerivAt
  have hPair : HasMFDerivAt I 𝓘(ℝ,ℂ × C2) (fun q => (a' q,s' q)) p (DA.prod DS) :=
    ⟨hA.1.prodMk hS.1,hA.2.prodMk hS.2⟩
  let m : ℂ × C2 → C2 := fun q => q.1 • q.2
  have hm : HasFDerivAt m ((a' p) • ContinuousLinearMap.snd ℝ ℂ C2 +
      (ContinuousLinearMap.fst ℝ ℂ C2).smulRight (s' p)) (a' p,s' p) := by
    have hh := ((ContinuousLinearMap.fst ℝ ℂ C2).hasFDerivAt (x := (a' p,s' p))).smul
      ((ContinuousLinearMap.snd ℝ ℂ C2).hasFDerivAt (x := (a' p,s' p)))
    exact hh
  have hR := (hm.hasMFDerivAt.comp p hPair).mfderiv
  have hW : MDifferentiableAt I IZ (fun q => bookAuthorNativeDiagonalAct (a q) (s q)) p :=
    (bookAuthorNativeDiagonalAct_joint_contMDiff.mdifferentiable (by simp) (a p,s p)).comp p (ha.prodMk hs)
  have hL := ((bookLevelInclusion_hasMFDerivAt (bookAuthorNativeDiagonalAct (a p) (s p))).comp p
    hW.hasMFDerivAt).mfderiv
  change mfderiv I IW (m ∘ fun q => (a' q,s' q)) p = _ at hL
  rw [hR] at hL
  exact congrArg (fun L : TangentSpace I p →L[ℝ] C2 => L v) hL.symm

/-- Actual pullback under a variable circle gauge, including its
inhomogeneous angular term, before specializing to the two book sections. -/
theorem bookAuthorNativeConnection_variable_phase (v : TangentSpace I p) :
    bookAuthorNativeConnection (bookAuthorNativeDiagonalAct (a p) (s p))
      (mfderiv I IZ (fun q => bookAuthorNativeDiagonalAct (a q) (s q)) p v) =
    bookAuthorNativeConnection (s p) (mfderiv I IZ s p v) +
      bookNativePhasePeriodCovector (a p) (mfderiv I IP a p v) := by
  simp only [bookAuthorNativeConnection,ContinuousLinearMap.comp_apply,bookAuthorVariablePhase_inclusion_jet I a s p ha hs]
  change bookAuthorAmbientConnection ((a p).val • (s p).val)
    ((a p).val • bookLevelInclusionJet (s p) (mfderiv I IZ s p v) +
      (show ℂ from mfderiv IP IC (Subtype.val : BookUnitPhase → ℂ) (a p) (mfderiv I IP a p v)) • (s p).val) = _
  rw [map_add,bookAuthorAmbientConnection_phase_invariant,bookAuthorAmbientConnection_phase_variation]
  rfl
end

#print axioms bookNativePhasePeriodCovector
#print axioms bookNativePhasePeriodCovector_eval
#print axioms bookAuthorVariablePhase_inclusion_jet
#print axioms bookAuthorNativeConnection_variable_phase
end CannasHarness.Chapter29LiteralBookAuthorNativeConnectionGauge
