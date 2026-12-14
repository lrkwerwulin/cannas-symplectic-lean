import CannasHarness.Chapter28ActualBookProperOrderScalarOrbitResidualPhaseContinuity

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ActualBookScalarLevelPhysicalOrbitRelation
open CannasHarness.Chapter28ActualBookScalarLevelFixedPhaseOrbitTransfer
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookSignedAmbientClockPullback
open CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelDomain
open CannasHarness.Chapter28ActualBookProperOrderTorusScalarLevelAction
open CannasHarness.Chapter28ActualBookProperOrderScalarOrbitOriginalTorusAction

open CannasHarness.Chapter28ActualBookProperOrderScalarOrbitOriginalTorusContinuity
open CannasHarness.Chapter28ActualBookCircleImageQuotientTopology

open CannasHarness.Chapter28ActualBookProperOrderScalarOrbitResidualPhaseAction

open CannasHarness.Chapter28ActualBookProperOrderScalarOrbitResidualPhaseContinuity

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [T2Space M] [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n
/-- Order two on the original level: every actual projected group
representative acts by its original level translate, all actual clock
ambiguities are killed, and the resulting joint action is continuous. -/
theorem raw_actual_book_order_two_residual_phase_action
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z 2) (q : connectedComponent p) :
    let hm : 0<2 := by decide
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q
    let P := AddCircle (1/(2:ℝ))
    let Q := ClockOrbitQuotient P L
    letI := actualBookProperOrderScalarOrbitResidualPhaseMulAction z 2 hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    let κ := actualBookResidualPhaseProjection z
    let π := (clockOrbitProjection P : L → Q)
    let F := actualBookProperOrderScalarLevelTorusOnLevel z 2 hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    ContinuousSMul (ActualBookResidualPhaseGroup z) Q ∧
      (∀ (g : T) (x : L), (κ g) • π x = π (F g x)) ∧
        ∀ (g : T) (t : ℝ), κ (g * actualBookUnitCircleAlong z (actualBookUnitCircleClock t)) = κ g := by
  let hm : 0<2 := by decide
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q
  let P := AddCircle (1/(2:ℝ))
  let Q := ClockOrbitQuotient P L
  letI := actualBookProperOrderScalarOrbitResidualPhaseMulAction z 2 hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let κ := actualBookResidualPhaseProjection z
  let π := (clockOrbitProjection P : L → Q)
  let F := actualBookProperOrderScalarLevelTorusOnLevel z 2 hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change ContinuousSMul (ActualBookResidualPhaseGroup z) Q ∧
    (∀ (g : T) (x : L), (κ g) • π x = π (F g x)) ∧
      ∀ (g : T) (t : ℝ), κ (g * actualBookUnitCircleAlong z (actualBookUnitCircleClock t)) = κ g
  refine ⟨actualBookProperOrderScalarOrbitResidualPhase_continuousSMul z 2 hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q,
    actualBookProperOrderScalarOrbitResidualPhase_smul_representative z 2 hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q, ?_⟩
  intro g t
  exact ((actualBookResidualPhaseProjection_eq_iff_clock z g
    (g * actualBookUnitCircleAlong z (actualBookUnitCircleClock t))).mpr ⟨t, rfl⟩).symm

#print axioms raw_actual_book_order_two_residual_phase_action
