import CannasHarness.CannasSix.Ch18.GenuineLevelCoordinateFlowSmooth
import CannasHarness.CannasSix.Ch18.IntegrableHamiltonianCommutation
import CannasHarness.CannasSix.Ch18.LocalFlowPreservesNativeBracket
import CannasHarness.CannasSix.Ch18.PreservingLocalFlowsCommute
import CannasHarness.CannasSix.Ch18.ChosenFlowLocalUniquenessContinuity
import CannasHarness.CannasSix.Ch18.CompleteActionContinuousTime
import CannasHarness.CannasSix.Ch18.CompleteActionCommutesFromLocal

/-! Cannas da Silva Lemma 18.11, printed p.110: whole-level
completeness for all the genuine coordinate Hamiltonians. The
pointwise starting assumption of the printed 18.12(a) is not
substituted. No separately supplied pairwise commutation, joint
regularity, orbit model, or submanifold atlas. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section
open Set Function Filter Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch18FullRegularLevelHomogeneous

open Ch18RegularIntegralLevel Ch18RegularCoordinateFlow
open Ch18RawLocalGerm Ch18LocalPreservingGerm Ch18LocalFlowCommutation
open Ch18ChosenLocalUniqueness Ch18CompleteActionContinuity Ch18CompleteActionGrid

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] {n : ℕ}

local notation "IE" => 𝓘(ℝ,E)
local notation "Vn" => IntegralCoordinates n

/-- Native commutation of all actual chosen coordinate time maps
on the original level, from whole-level completeness and involution. -/
theorem actualCompleteCoordinateFlowsCommute
    (sys : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : Vn)
    (hc : CompleteCoordinateFamily sys f c) (hi : IsIntegrableFamily sys f) :
    ActualCoordinateFlowsCommute sys f c hc hi := by
  let L := integralLevel f c
  let T (i : Fin n) : ℝ → L → L := completeCoordinateFlow sys f c hc hi i
  let X (i : Fin n) : SmoothVectorField E M :=
    ⟨hamiltonianVector sys.symplectic (f i),
      Ch18IntegralMotion.canonicalHamiltonian_smooth sys.symplectic (f i) (hi.2.2.1 i)⟩
  have hZero (i : Fin n) : T i 0 = id := funext (completeCoordinateFlow_zero sys f c hc hi i)
  have hAdd (i : Fin n) (a b : ℝ) : T i (a+b) = T i a ∘ T i b :=
    funext (completeCoordinateFlow_add sys f c hc hi i a b)
  have hOrbit (i : Fin n) (p : L) : IsMIntegralCurve (I := IE) (fun t => (T i t p).val) (X i).atPoint :=
    completeCoordinateFlow_integral sys f c hc hi i p
  have hInit (i : Fin n) (p : L) : (T i 0 p).val = p.val :=
    congrArg Subtype.val (congrFun (hZero i) p)
  have hJoint (i : Fin n) : Continuous (fun z : ℝ × L => T i z.1 z.2) := by
    have hn (p : L) : ∀ᶠ z in 𝓝 ((0 : ℝ),p),
        ContinuousAt (fun z : ℝ × L => T i z.1 z.2) z := by
      filter_upwards [completeCurveFamily_locally_jointly_continuous_near_zero
        (X i) (Subtype.val : L → M) continuous_subtype_val (fun t p => (T i t p).val)
        (hInit i) (hOrbit i) p] with z hz
      exact tendsto_subtype_rng.mpr hz
    exact continuous_of_real_action_locally_continuous_at_zero (T i) (hZero i) (hAdd i)
      (completeCoordinateFlow_continuous_time sys f c hc hi i) hn
  intro i j _
  have hBracket (y : M) : VectorField.mlieBracket IE (X i).atPoint (X j).atPoint y = 0 :=
    congrFun (integrableHamiltonians_nativeBracket_eq_zero sys f hi i j) y
  have hLocal (p : L) : ∃ U : Set L, IsOpen U ∧ p ∈ U ∧ ∃ r > (0 : ℝ),
      ∀ q ∈ U, ∀ s t : ℝ, |s| < r → |t| < r →
        T i s (T j t q) = T j t (T i s q) := by
    obtain ⟨F,hPush⟩ := exists_localFlowGerm_preserving (X i) (X j) p.val hBracket
    obtain ⟨G⟩ := exists_localFlowGerm (X j) p.val
    have hY : ContMDiff IE 𝓘(ℝ,E).tangent 1 (fun y => (⟨y,(X j).atPoint y⟩ : TangentBundle IE M)) :=
      (X j).smooth.of_le (by simp)
    obtain ⟨r,hr,W,hW,hpW,hTimes,hStarts,hInside,hComm⟩ :=
      localFlows_commute_of_preserves (X i).atPoint (X j).atPoint p.val hY F G hPush
    let U := (Subtype.val : L → M) ⁻¹' W
    have hU : IsOpen U := hW.preimage continuous_subtype_val
    have hReadF (q : L) (hq : q.val ∈ F.neighborhood) (t : ℝ)
        (ht : t ∈ Ioo (-F.radius) F.radius) :
        F.timeMap (t,q.val) = (T i t q).val :=
      localFlowGerm_eq_completeCurve (X i) p.val F q.val hq (fun t => (T i t q).val)
        (hOrbit i q) (hInit i q) ht
    have hReadG (q : L) (hq : q.val ∈ G.neighborhood) (t : ℝ)
        (ht : t ∈ Ioo (-G.radius) G.radius) :
        G.timeMap (t,q.val) = (T j t q).val :=
      localFlowGerm_eq_completeCurve (X j) p.val G q.val hq (fun t => (T j t q).val)
        (hOrbit j q) (hInit j q) ht
    refine ⟨U,hU,hpW,r,hr,?_⟩
    intro q hq s t hs ht
    have hS := abs_lt.mp hs
    have hT := abs_lt.mp ht
    have hR₁ := hReadF q (hStarts hq).1 s (hTimes hS).1
    have hR₂ := hReadG q (hStarts hq).2 t (hTimes hT).2
    have hInsideF : (T i s q).val ∈ G.neighborhood := hR₁ ▸ (hInside q.val hq s hS).1
    have hInsideG : (T j t q).val ∈ F.neighborhood := hR₂ ▸ (hInside q.val hq t hT).2
    apply Subtype.ext
    calc
      (T i s (T j t q)).val = F.timeMap (s,(T j t q).val) :=
        (hReadF (T j t q) hInsideG s (hTimes hS).1).symm
      _ = F.timeMap (s,G.timeMap (t,q.val)) := congrArg (fun y => F.timeMap (s,y)) hR₂.symm
      _ = G.timeMap (t,F.timeMap (s,q.val)) := hComm q.val hq s hS t hT
      _ = G.timeMap (t,(T i s q).val) := congrArg (fun y => G.timeMap (t,y)) hR₁
      _ = (T j t (T i s q)).val := hReadG (T i s q) hInsideF t (hTimes hT).2
  intro s t p
  exact two_real_actions_commute_of_local (T i) (T j) (hZero i) (hZero j) (hAdd i) (hAdd j)
    (hJoint i) (hJoint j) hLocal p s t

/-- Full original Lemma 18.11 with its whole-level completeness
hypothesis and the exact archived linear-flow coordinates. -/
theorem original_lemma18_11 (sys : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : Vn) :
    regularLevelHomogeneousStatement sys f c := by
  intro hi hr hc p hp
  let hFamily : CompleteCoordinateFamily sys f c := fun q i => hc q.val q.property i
  exact nativeRegularComponent_hasLinearFlowCoordinates_of_commutation sys f c hFamily hi hr
    (actualCompleteCoordinateFlowsCommute sys f c hFamily hi) ⟨p,hp⟩

end CannasHarness.Smooth.Ch18FullRegularLevelHomogeneous
