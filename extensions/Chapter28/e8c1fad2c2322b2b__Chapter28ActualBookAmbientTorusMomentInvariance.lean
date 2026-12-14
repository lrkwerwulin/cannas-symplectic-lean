import CannasHarness.Chapter28ActualBookAmbientTorusTransport
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookAmbientTorusMomentInvariance
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitTorusCoordinateClocks
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualBookProperOrderComponentGenerator
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhasePairing
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
open CannasHarness.Chapter28ActualBookSignedAmbientClockPreservation
open CannasHarness.Chapter28ActualBookAmbientTorusTransport

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- With the same original signed equation, if this original clock
preserves the form, every physical moment component has constant
real-time derivative along that clock. Both original infinitesimal
generators are moved by the same ambient time derivative. -/
theorem actualBookClockMoment_hasDerivAt_constant
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hPres : actualBookOriginalClockPreservesPairing z Ω)
    (x : M) (X : D) (t : ℝ) :
    HasDerivAt (fun s : ℝ => μ (actualBookUnitCircleRealAction z (s,x)) X)
      (Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X)
        (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x
          (actualBookIntegralLieEmbedding n z))) t := by
  let J := actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) (M:=M)
  let Z := actualBookIntegralLieEmbedding n z
  let g : T := actualBookUnitCircleAlong z (actualBookUnitCircleClock t)
  let P := g • x
  let b : V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  let fX := fun y : M => μ y X
  let γ := fun s : ℝ => actualBookUnitCircleRealAction z (s,P)
  let f := fun s : ℝ => μ (actualBookUnitCircleRealAction z (s,x)) X
  let B : E →L[ℝ] ℝ := mfderiv IE IR fX P
  let k := Ω x (J x X) (J x Z)
  have hF : ContMDiff IE IR ∞ fX := b.contMDiff.comp hμ
  have h0 : γ 0 = P := actualBookUnitCircleRealAction_zero z P
  have hf : HasMFDerivAt IE IR fX (γ 0) B := by
    rw [h0]
    exact (hF.mdifferentiableAt (by simp)).hasMFDerivAt
  have hγ := actualBookRealOrbit_hasMFDerivAt_zero z P hAct
  have hG : HasDerivAt (fX ∘ γ) (B (J P Z)) 0 := by
    let L : ℝ →L[ℝ] ℝ := B.comp ((J P).comp (actualBookUnitCircleAlongLinear z))
    have h : HasDerivAt (fX ∘ γ) (L 1) 0 := (hf.comp (0:ℝ) hγ).hasFDerivAt.hasDerivAt
    have hz : actualBookUnitCircleAlongLinear z 1 = Z :=
      ContinuousLinearMap.toSpanSingleton_apply_one ℝ Z
    have he : L 1 = B (J P Z) := congrArg (fun v : D => B (J P v)) hz
    exact he ▸ h
  let A : E →L[ℝ] E := mfderiv IE IE (fun y : M => g • y) x
  have hO : Ω P (A (J x X)) (A (J x Z)) = k := hPres t x (J x X) (J x Z)
  have hu : A (J x X) = J P X := actualBookAmbientPhase_pushes_original_generator hAct g x X
  have hv : A (J x Z) = J P Z := actualBookAmbientPhase_pushes_original_generator hAct g x Z
  have hO' : Ω P (J P X) (J P Z) = k :=
    (congrArg₂ (fun u v : E => Ω P u v) hu hv).symm.trans hO
  have hr : B (J P Z) = k := (hHam P X (J P Z)).symm.trans hO'
  rw [hr] at hG
  have hEq : (fun s : ℝ => f (s+t)) =ᶠ[𝓝 (0:ℝ)] fX ∘ γ :=
    Filter.Eventually.of_forall fun s => congrArg fX (actualBookUnitCircleRealAction_add z s t x)
  have hShift : HasDerivAt (fun s : ℝ => f (s+t)) k (t-t) :=
    (sub_self t).symm ▸ hG.congr_of_eventuallyEq hEq
  simpa only [sub_add_cancel,f,k,J,Z] using (HasDerivAt.comp_sub_const t t hShift)

/-- Period one forces that derivative to be zero, so the true full
vector moment is invariant under each time of the original clock.
No ambient connectedness or a prior moment equivariance is used. -/
theorem actualBookClockMoment_invariant_of_preserving
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hPres : actualBookOriginalClockPreservesPairing z Ω) (x : M) (t : ℝ) :
    μ (actualBookUnitCircleRealAction z (t,x)) = μ x := by
  apply ContinuousLinearMap.ext
  intro X
  let f : ℝ → ℝ := fun s => μ (actualBookUnitCircleRealAction z (s,x)) X
  let J := actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x
  let k := Ω x (J X) (J (actualBookIntegralLieEmbedding n z))
  let g : ℝ → ℝ := fun s => f s - k*s
  have hD (s : ℝ) : HasDerivAt f k s :=
    actualBookClockMoment_hasDerivAt_constant z hAct μ hμ Ω hHam hPres x X s
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    have e : HasDerivAt g (k-k) s :=
      (hD s).fun_sub (hasDerivAt_const_mul (x:=s) k)
    exact (sub_self k) ▸ e
  have hG (s r : ℝ) : g s = g r :=
    is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s r
  have h₀ : f 0 = μ x X := congrArg (fun p : M => μ p X) (actualBookUnitCircleRealAction_zero z x)
  have h₁ : f 1 = μ x X := by
    change μ (actualBookUnitCircleAlong z (actualBookUnitCircleClock 1) • x) X = _
    rw [actualBookIntegralClock_phase_one,one_smul]
  have he := hG 1 0
  change f 1 - k*1 = f 0 - k*0 at he
  rw [h₁,h₀,mul_one,mul_zero,sub_zero] at he
  have hk : k = 0 := sub_eq_self.mp he
  change f t = μ x X
  have hf := hG t 0
  change f t - k*t = f 0 - k*0 at hf
  simpa only [hk,zero_mul,sub_zero,h₀] using hf

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

/-- The actual original vector moment is invariant under the full
native period-one torus. The signed Hamiltonian, coefficient
regularity and cyclic closure are original assumptions. No moment
equivariance, effectiveness or assumed action preservation enters. -/
theorem actualBookAmbientTorus_moment_invariant_of_signedHamiltonian
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (g : T) (x : M) : μ (g • x) = μ x := by
  obtain ⟨v,rfl⟩ := actualBookUnitTorus_eq_coordinateProduct g
  have hc (i : Fin n) (y : M) : μ (actualBookCoordinatePhase i (v i) • y) = μ y :=
    actualBookClockMoment_invariant_of_preserving (Pi.single i (1:ℤ)) hAct μ hμ Ω hHam
      (actualBookOriginalClockPreservesPairing_of_closed_signedHamiltonian
        (Pi.single i (1:ℤ)) hAct μ hμ Ω hHam hAlt hSmooth hClosed) y (v i)
  have h (s : Finset (Fin n)) :
      μ ((∏ i ∈ s, actualBookCoordinatePhase i (v i)) • x) = μ x := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.prod_empty,one_smul]
    | @insert i s his hs =>
        rw [Finset.prod_insert his,mul_smul,hc,hs]
  exact h Finset.univ

#print axioms actualBookClockMoment_hasDerivAt_constant
#print axioms actualBookClockMoment_invariant_of_preserving
#print axioms actualBookAmbientTorus_moment_invariant_of_signedHamiltonian
end CannasHarness.Chapter28ActualBookAmbientTorusMomentInvariance
