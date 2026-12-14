import CannasHarness.Chapter28ActualBookProperOrderScalarOrbitResidualPhaseAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarOrbitResidualPhaseContinuity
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
/-- Joint continuity holds in the inherited topology of the actual
group quotient and the actual orbit quotient. The group projection
times the identity is an open quotient map. -/
theorem actualBookProperOrderScalarOrbitResidualPhase_continuousSMul
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω) (hClosed : ActualBookOriginalPairingCyclicallyClosed Ω)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let P := AddCircle (1/(m:ℝ))
    let Q := ClockOrbitQuotient P L
    letI := actualBookProperOrderScalarOrbitResidualPhaseMulAction z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    ContinuousSMul (ActualBookResidualPhaseGroup z) Q := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  letI := actualBookProperOrderScalarOrbitResidualPhaseMulAction z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  letI := actualBookProperOrderScalarOrbitFullTorusMulAction z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let κ := actualBookResidualPhaseProjection z
  change ContinuousSMul (ActualBookResidualPhaseGroup z) Q
  let A : ActualBookResidualPhaseGroup z × Q → Q := fun a ↦ a.1 • a.2
  have hκ := actualBookResidualPhaseProjection_openQuotient z
  have hproj : IsOpenQuotientMap (Prod.map (κ : T → ActualBookResidualPhaseGroup z) (id : Q → Q)) :=
    hκ.prodMap (IsOpenQuotientMap.id (X := Q))
  refine ⟨hproj.isQuotientMap.continuous_iff.mpr ?_⟩
  have he : A ∘ Prod.map (κ : T → ActualBookResidualPhaseGroup z) (id : Q → Q) =
      (fun gb : T × Q ↦ gb.1 • gb.2) :=
    funext fun gb ↦ actualBookProperOrderScalarOrbitResidualPhase_smul_projected_group z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q gb.1 gb.2
  change Continuous (A ∘ Prod.map (κ : T → ActualBookResidualPhaseGroup z) (id : Q → Q))
  rw [he]
  exact actualBookProperOrderScalarOrbitFullTorusMulAction_continuous z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q

#print axioms actualBookProperOrderScalarOrbitResidualPhase_continuousSMul
end CannasHarness.Chapter28ActualBookProperOrderScalarOrbitResidualPhaseContinuity
