import CannasHarness.Chapter28ActualBookProperOrderScalarOrbitOriginalTorusContinuity
import CannasHarness.Chapter28ActualBookCircleImageQuotientTopology

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarOrbitResidualPhaseAction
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
/-- Every element of the literal original cocharacter subgroup fixes
every class of the same scalar-level orbit quotient. -/
theorem actualBookProperOrderScalarOrbitCircleImage_fixes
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
    let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    ∀ g ∈ actualBookCircleImage z, ∀ b : Q, A g b = b := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let π := (clockOrbitProjection P : L → Q)
  let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change ∀ g ∈ actualBookCircleImage z, ∀ b : Q, A g b = b
  intro g hg b
  change ∃ c : ActualBookUnitCircle, actualBookUnitCircleAlong z c = g at hg
  obtain ⟨c, rfl⟩ := hg
  obtain ⟨t, rfl⟩ := actualBookUnitCircleClock_surjective c
  refine Quotient.inductionOn b ?_
  intro x
  let g := actualBookUnitCircleAlong z (actualBookUnitCircleClock t)
  change A g (π x) = π x
  calc
    _ = π (F g x) := actualBookProperOrderScalarOrbitFullTorusMap_projection z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g x
    _ = π ((t:P) +ᵥ x) := congrArg π (actualBookProperOrderScalarLevelFullTorus_at_reciprocal_clock z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q t x)
    _ = π x := clockOrbitProjection_vadd (t:P) x

/-- The original action factors through the actual normal subgroup
quotient. This is an action on the unchanged scalar-level orbit space. -/
@[implicit_reducible] def actualBookProperOrderScalarOrbitResidualPhaseMulAction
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
    MulAction (ActualBookResidualPhaseGroup z) Q := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  letI := actualBookProperOrderScalarOrbitFullTorusMulAction z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change MulAction (ActualBookResidualPhaseGroup z) Q
  let φ : T →* Function.End Q := MulAction.toEndHom
  have hK : actualBookCircleImage z ≤ φ.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    exact funext (actualBookProperOrderScalarOrbitCircleImage_fixes z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g hg)
  exact MulAction.ofEndHom (QuotientGroup.lift (actualBookCircleImage z) φ hK)

/-- The genuine quotient-group action pulls back to the exact original
whole quotient action, at every original group element and every class. -/
theorem actualBookProperOrderScalarOrbitResidualPhase_smul_projected_group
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
    let κ := actualBookResidualPhaseProjection z
    let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    ∀ (g : T) (b : Q), (κ g) • b = A g b := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  letI := actualBookProperOrderScalarOrbitResidualPhaseMulAction z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let κ := actualBookResidualPhaseProjection z
  let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change ∀ (g : T) (b : Q), (κ g) • b = A g b
  exact fun _ _ => rfl

/-- The two projections give the exact original representative rule
for the actual residual action. -/
theorem actualBookProperOrderScalarOrbitResidualPhase_smul_representative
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
    let κ := actualBookResidualPhaseProjection z
    let π := (clockOrbitProjection P : L → Q)
    let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    ∀ (g : T) (x : L), (κ g) • π x = π (F g x) := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  letI := actualBookProperOrderScalarOrbitResidualPhaseMulAction z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let κ := actualBookResidualPhaseProjection z
  let π := (clockOrbitProjection P : L → Q)
  let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change ∀ (g : T) (x : L), (κ g) • π x = π (F g x)
  intro g x
  exact (actualBookProperOrderScalarOrbitResidualPhase_smul_projected_group z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g (π x)).trans
    (actualBookProperOrderScalarOrbitFullTorusMap_projection z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g x)

/-- The representative equation determines the action on every class
of the true group quotient and of the true orbit quotient. -/
theorem actualBookProperOrderScalarOrbitResidualPhase_unique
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
    let κ := actualBookResidualPhaseProjection z
    let π := (clockOrbitProjection P : L → Q)
    let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    ∀ f : ActualBookResidualPhaseGroup z → Q → Q,
      (∀ (g : T) (x : L), f (κ g) (π x) = π (F g x)) →
        f = (fun g b ↦ g • b) := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  letI := actualBookProperOrderScalarOrbitResidualPhaseMulAction z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let κ := actualBookResidualPhaseProjection z
  let π := (clockOrbitProjection P : L → Q)
  let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change ∀ f : ActualBookResidualPhaseGroup z → Q → Q,
    (∀ (g : T) (x : L), f (κ g) (π x) = π (F g x)) →
      f = (fun g b ↦ g • b)
  intro f hf
  funext a b
  have hs : Surjective κ := (actualBookResidualPhaseProjection_openQuotient z).surjective
  obtain ⟨g, rfl⟩ := hs a
  refine Quotient.inductionOn b ?_
  intro x
  exact (hf g x).trans
    (actualBookProperOrderScalarOrbitResidualPhase_smul_representative z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q g x).symm

#print axioms actualBookProperOrderScalarOrbitCircleImage_fixes
#print axioms actualBookProperOrderScalarOrbitResidualPhaseMulAction
#print axioms actualBookProperOrderScalarOrbitResidualPhase_smul_projected_group
#print axioms actualBookProperOrderScalarOrbitResidualPhase_smul_representative
#print axioms actualBookProperOrderScalarOrbitResidualPhase_unique
end CannasHarness.Chapter28ActualBookProperOrderScalarOrbitResidualPhaseAction
