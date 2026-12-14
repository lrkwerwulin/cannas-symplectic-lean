import CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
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
open CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelDomain
open CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelAction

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
/-- On the actual order-two scalar level both directions of the
literal inherited-topology homeomorphism agree with the same
original ambient phase and its actual inverse. -/
theorem raw_actual_order_two_original_fixed_level_phase_and_inverse
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z 2)
    (q : connectedComponent p) (g : T) :
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q
    let i := fun r : L => (((r:connectedComponent p):S z 2):M)
    let F := actualBookProperOrderScalarLevelTorusHomeomorph z 2 hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g
    ∀ (x : L), i (F x) = g • i x ∧ i (F.symm x) = g⁻¹ • i x ∧ F.symm (F x) = x := by
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q
  let i := fun r : L => (((r:connectedComponent p):S z 2):M)
  let F := actualBookProperOrderScalarLevelTorusHomeomorph z 2 hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g
  change ∀ (x : L), i (F x) = g • i x ∧ i (F.symm x) = g⁻¹ • i x ∧ F.symm (F x) = x
  intro x
  exact ⟨rfl,rfl,F.symm_apply_apply x⟩

#print axioms raw_actual_order_two_original_fixed_level_phase_and_inverse
