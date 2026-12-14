import CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
import CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhasePairing
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookSignedAmbientClockPreservation
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhasePairing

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

/-- The true clock group law and native chain rule move each pair
to the actual transported base point and its actual two tangent
legs. No invariance or ambient tensor regularity is assumed here. -/
theorem actualBookAmbientClockPullbackPair_translate (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (p : M) (u v : E) (s t : ℝ) :
    let φ := fun q : M => actualBookUnitCircleRealAction z (t,q)
    let J : E →L[ℝ] E := mfderiv IE IE φ p
    actualBookAmbientClockPullbackPair z Ω p u v (s+t) =
      actualBookAmbientClockPullbackPair z Ω (φ p) (J u) (J v) s := by
  let φ := fun (t : ℝ) (q : M) => actualBookUnitCircleRealAction z (t,q)
  let J : E →L[ℝ] E := mfderiv IE IE (φ t) p
  let K : E →L[ℝ] E := mfderiv IE IE (φ s) (φ t p)
  have hEq : φ (s+t) = φ s ∘ φ t := funext (actualBookUnitCircleRealAction_add z s t)
  have hS := (actualBookAmbientClockTimeMap_contMDiff z hAct s).mdifferentiableAt (x:=φ t p) (by simp)
  have hT := (actualBookAmbientClockTimeMap_contMDiff z hAct t).mdifferentiableAt (x:=p) (by simp)
  have hChain : (mfderiv IE IE (φ s ∘ φ t) p : E →L[ℝ] E) = K.comp J :=
    mfderiv_comp p hS hT
  have hD : (mfderiv IE IE (φ (s+t)) p : E →L[ℝ] E) = K.comp J :=
    (congrArg (fun f : M → M => (show E →L[ℝ] E from mfderiv IE IE f p)) hEq).trans hChain
  exact congrArg₂ (fun (q : M) (B : E →L[ℝ] E) => Ω q (B u) (B v)) (congrFun hEq p) hD

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

/-- Zero-time constancy is transferred to each literal real time,
using the original signed Hamiltonian form, not a supplied preserving
action. This differentiates the original physical two-slot pullback. -/
theorem actualBookAmbientClockPullbackPair_hasDerivAt_zero_allTimes (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : M) (u v : E) (t : ℝ) :
    HasDerivAt (actualBookAmbientClockPullbackPair z Ω p u v) 0 t := by
  let f := actualBookAmbientClockPullbackPair z Ω p u v
  let φ := fun q : M => actualBookUnitCircleRealAction z (t,q)
  let J : E →L[ℝ] E := mfderiv IE IE φ p
  have h0 := actualBookAmbientClockPullbackPair_hasDerivAt_zero z hAct μ hμ Ω hHam hAlt hSmooth hClosed
    (φ p) (J u) (J v)
  have hEq : (fun s => f (s+t)) =ᶠ[𝓝 (0:ℝ)]
      actualBookAmbientClockPullbackPair z Ω (φ p) (J u) (J v) :=
    Filter.Eventually.of_forall fun s => actualBookAmbientClockPullbackPair_translate z hAct Ω p u v s t
  have hShift : HasDerivAt (fun s => f (s+t)) 0 0 := h0.congr_of_eventuallyEq hEq
  have hS : HasDerivAt (fun s => f (s+t)) 0 (t-t) := (sub_self t).symm ▸ hShift
  simpa only [sub_add_cancel] using (HasDerivAt.comp_sub_const t t hS)

/-- The literal all-time ambient preservation predicate used by the
original proper-order scalar quotient. This consumes native
regularity and the original cyclic closure, but assumes neither
all-torus preservation, single-phase preservation, nor a replacement
action. All signs and the real clock normalization are unchanged. -/
theorem actualBookOriginalClockPreservesPairing_of_closed_signedHamiltonian (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω) :
    actualBookOriginalClockPreservesPairing z Ω := by
  intro t p u v
  let f := actualBookAmbientClockPullbackPair z Ω p u v
  have hD (t₀ : ℝ) : HasDerivAt f 0 t₀ :=
    actualBookAmbientClockPullbackPair_hasDerivAt_zero_allTimes z hAct μ hμ Ω hHam hAlt hSmooth hClosed p u v t₀
  have hf : f t = f 0 := is_const_of_deriv_eq_zero
    (fun t₀ => (hD t₀).differentiableAt) (fun t₀ => (hD t₀).deriv) t 0
  let φ : M → M := fun q => actualBookUnitCircleRealAction z (0,q)
  have hI : φ = id := funext (actualBookUnitCircleRealAction_zero z)
  have hJ : (mfderiv IE IE φ p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    rw [hI,mfderiv_id]
    rfl
  have hF0 : f 0 = Ω p u v :=
    congrArg₂ (fun (q : M) (J : E →L[ℝ] E) => Ω q (J u) (J v)) (congrFun hI p) hJ
  exact hf.trans hF0

#print axioms actualBookAmbientClockPullbackPair_translate
#print axioms actualBookAmbientClockPullbackPair_hasDerivAt_zero_allTimes
#print axioms actualBookOriginalClockPreservesPairing_of_closed_signedHamiltonian
end CannasHarness.Chapter28ActualBookSignedAmbientClockPreservation
