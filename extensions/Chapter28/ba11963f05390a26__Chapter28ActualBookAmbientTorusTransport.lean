import CannasHarness.Chapter28ActualBookUnitTorusCoordinateClocks
import CannasHarness.Chapter28ActualBookSignedAmbientClockPreservation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookAmbientTorusTransport
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitTorusCoordinateClocks
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhasePairing
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
open CannasHarness.Chapter28ActualBookSignedAmbientClockPreservation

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

/-- Pointwise native pullback by the actual ambient element g. -/
def actualBookAmbientPhasePreservesPairing (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (g : T) : Prop :=
  ∀ (p : M) (u v : E),
    let φ := fun x : M => g • x
    let J : E →L[ℝ] E := mfderiv IE IE φ p
    Ω (φ p) (J u) (J v) = Ω p u v

theorem actualBookAmbientPhase_contMDiff
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (g : T) : ContMDiff IE IE ∞ (fun x : M => g • x) :=
  hAct.comp (contMDiff_const.prodMk contMDiff_id)

theorem actualBookAmbientIdentity_preserves_pairing
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) :
    actualBookAmbientPhasePreservesPairing Ω (1 : T) := by
  intro x u v
  let φ : M → M := fun y => (1:T) • y
  have h : φ = id := funext fun y => one_smul T y
  have hJ : (show E →L[ℝ] E from mfderiv IE IE φ x) = ContinuousLinearMap.id ℝ E := by
    rw [h,mfderiv_id]
    rfl
  exact congrArg₂ (fun (p : M) (L : E →L[ℝ] E) => Ω p (L u) (L v)) (congrFun h x) hJ

theorem actualBookAmbientPhase_mul_preserves_pairing
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    {a b : T} (ha : actualBookAmbientPhasePreservesPairing Ω a)
    (hb : actualBookAmbientPhasePreservesPairing Ω b) :
    actualBookAmbientPhasePreservesPairing Ω (a*b) := by
  intro x u v
  let f : M → M := fun y => a • y
  let g : M → M := fun y => b • y
  have e : (fun y : M => (a*b) • y) = f ∘ g := funext fun y => mul_smul a b y
  have hd : mfderiv IE IE (f ∘ g) x =
      (mfderiv IE IE f (g x)).comp (mfderiv IE IE g x) :=
    mfderiv_comp x ((actualBookAmbientPhase_contMDiff hAct a).mdifferentiableAt (by simp))
      ((actualBookAmbientPhase_contMDiff hAct b).mdifferentiableAt (by simp))
  change Ω ((fun y : M => (a*b) • y) x) (mfderiv IE IE (fun y : M => (a*b) • y) x u)
    (mfderiv IE IE (fun y : M => (a*b) • y) x v) = Ω x u v
  rw [e,hd]
  exact (ha (g x) (mfderiv IE IE g x u) (mfderiv IE IE g x v)).trans (hb x u v)

/-- Differentiate the equality of the two original orbit maps
given by abelian commutation. This uses the native original orbit
jet at the same identity, not any adjoint-chart hypothesis. -/
theorem actualBookAmbientPhase_pushes_original_generator
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (g : T) (x : M) (X : D) :
    (show E →L[ℝ] E from mfderiv IE IE (fun y : M => g • y) x)
      (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) =
      actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) (g • x) X := by
  let f : M → M := fun y => g • y
  let a : T → M := fun b => b • x
  have hA : ContMDiff IT IE ∞ a := hAct.comp (contMDiff_id.prodMk contMDiff_const)
  have e : (fun b : T => b • (g • x)) = f ∘ a := by
    funext b
    change b • (g • x) = g • (b • x)
    rw [← mul_smul,← mul_smul,mul_comm]
  have ha : a (1:T) = x := one_smul T x
  have hJ : (show D →L[ℝ] E from mfderiv IT IE (f ∘ a) 1) =
      (mfderiv IE IE f (a 1)).comp (mfderiv IT IE a (1:T)) :=
    mfderiv_comp (1:T) ((actualBookAmbientPhase_contMDiff hAct g).mdifferentiableAt (by simp))
      (hA.mdifferentiableAt (by simp))
  rw [ha] at hJ
  let K : D →L[ℝ] E := mfderiv IT IE a (1:T)
  let A : E →L[ℝ] E := mfderiv IE IE f x
  have hK : (show D →L[ℝ] E from mfderiv IT IE (fun b : T => b • (g • x)) 1) = A.comp K :=
    (congrArg (fun h : T → M => (show D →L[ℝ] E from mfderiv IT IE h 1)) e).trans hJ
  exact (congrArg (fun L : D →L[ℝ] E => L X) hK).symm

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

/-- Every actual torus element preserves the same two-slot pairing.
The only geometric input is the original signed Hamiltonian and
actual chartwise smooth closed form; coordinate clock invariance is
proved from these and assembled under the real chain rule. -/
theorem actualBookAmbientTorus_preserves_pairing_of_signedHamiltonian
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (g : T) : actualBookAmbientPhasePreservesPairing Ω g := by
  obtain ⟨v,rfl⟩ := actualBookUnitTorus_eq_coordinateProduct g
  have hC (i : Fin n) : actualBookAmbientPhasePreservesPairing Ω (actualBookCoordinatePhase i (v i)) :=
    actualBookOriginalClockPreservesPairing_of_closed_signedHamiltonian
      (Pi.single i (1:ℤ)) hAct μ hμ Ω hHam hAlt hSmooth hClosed (v i)
  have h (s : Finset (Fin n)) :
      actualBookAmbientPhasePreservesPairing Ω (∏ i ∈ s, actualBookCoordinatePhase i (v i)) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.prod_empty] using actualBookAmbientIdentity_preserves_pairing Ω
    | @insert i s his hs =>
        rw [Finset.prod_insert his]
        exact actualBookAmbientPhase_mul_preserves_pairing hAct Ω (hC i) hs
  exact h Finset.univ

#print axioms actualBookAmbientPhase_contMDiff
#print axioms actualBookAmbientIdentity_preserves_pairing
#print axioms actualBookAmbientPhase_mul_preserves_pairing
#print axioms actualBookAmbientPhase_pushes_original_generator
#print axioms actualBookAmbientTorus_preserves_pairing_of_signedHamiltonian
end CannasHarness.Chapter28ActualBookAmbientTorusTransport
