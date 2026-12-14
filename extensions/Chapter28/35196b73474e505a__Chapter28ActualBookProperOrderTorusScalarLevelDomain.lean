import CannasHarness.Chapter28ActualBookAmbientTorusMomentInvariance
import CannasHarness.Chapter28ActualBookProperOrderTorusComponentAction
import CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelDomain
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
open CannasHarness.Chapter28ActualBookAmbientTorusMomentInvariance
open CannasHarness.Chapter28ActualBookProperOrderTorusComponentAction

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- The scalar component height is literally evaluation of the
original vector moment. The original full-torus phase on the
unchanged connected component therefore preserves its exact height. -/
theorem actualBookProperOrderComponentHeight_preserved_by_original_phase
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m)
    (g : T) (x : connectedComponent p) :
    actualBookProperOrderComponentHeight z m μ p
      (actualBookProperOrderTorusOnComponent z m hAct p g x) =
      actualBookProperOrderComponentHeight z m μ p x := by
  let a : M := ((x:S z m):M)
  let X := actualBookIntegralLieEmbedding n z
  change μ (g • a) X = μ a X
  exact congrArg (fun a : V => a X)
    (actualBookAmbientTorus_moment_invariant_of_signedHamiltonian
      hAct μ hμ Ω hHam hAlt hSmooth hClosed g a)

/-- Transport neither the height center nor the component. Points
of the same literal scalar level are preserved, and vice versa. -/
theorem actualBookProperOrderScalarLevel_mem_iff_original_phase
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m)
    (q : connectedComponent p) (g : T) (x : connectedComponent p) :
    actualBookProperOrderTorusOnComponent z m hAct p g x ∈
        nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q ↔
      x ∈ nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q := by
  change actualBookProperOrderComponentHeight z m μ p
      (actualBookProperOrderTorusOnComponent z m hAct p g x) =
      actualBookProperOrderComponentHeight z m μ p q ↔
    actualBookProperOrderComponentHeight z m μ p x = actualBookProperOrderComponentHeight z m μ p q
  rw [actualBookProperOrderComponentHeight_preserved_by_original_phase
    z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p g x]

/-- The literal original full phase, now known to have values on
the same genuine height level, by the proved moment invariance. -/
def actualBookProperOrderScalarLevelTorusOnLevel
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m)
    (q : connectedComponent p) (g : T)
    (x : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q :=
  ⟨actualBookProperOrderTorusOnComponent z m hAct p g x.val,
    (actualBookProperOrderScalarLevel_mem_iff_original_phase
      z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g x.val).mpr x.property⟩

theorem actualBookProperOrderScalarLevelTorusOnLevel_physical
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m)
    (q : connectedComponent p) (g : T)
    (x : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    ((((actualBookProperOrderScalarLevelTorusOnLevel
      z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g x) : connectedComponent p):S z m):M) =
        g • (((x:connectedComponent p):S z m):M) := rfl

#print axioms actualBookProperOrderComponentHeight_preserved_by_original_phase
#print axioms actualBookProperOrderScalarLevel_mem_iff_original_phase
#print axioms actualBookProperOrderScalarLevelTorusOnLevel_physical
end CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelDomain
