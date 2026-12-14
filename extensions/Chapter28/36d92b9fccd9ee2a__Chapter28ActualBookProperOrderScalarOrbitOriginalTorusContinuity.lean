import CannasHarness.Chapter28ActualBookProperOrderScalarOrbitOriginalTorusAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarOrbitOriginalTorusContinuity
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
/-- At any original real clock time the full in-level action of
the corresponding original ambient torus element is the exact
old reciprocal-period action, with no time rescaling. -/
theorem actualBookProperOrderScalarLevelFullTorus_at_reciprocal_clock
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
    let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    ∀ (t : ℝ) (x : L),
      F (actualBookUnitCircleAlong z (actualBookUnitCircleClock t)) x = (t:P) +ᵥ x := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change ∀ (t : ℝ) (x : L),
    F (actualBookUnitCircleAlong z (actualBookUnitCircleClock t)) x = (t:P) +ᵥ x
  intro t x
  apply actualBookScalarLevelPhysicalInclusion_injective z m μ p q
  exact (actualBookProperOrderScalarLevelTorusOnLevel_physical z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    (actualBookUnitCircleAlong z (actualBookUnitCircleClock t)) x).trans
      (actualBookScalarLevelRealPhase_physical z m hm hAct μ hμ Ω hHam hAlt p q t x).symm

/-- Openness is derived on the actual quotient topology: each old
reciprocal phase has a real representative and is continuous because
it is an actual original ambient phase on the same level. -/
theorem actualBookProperOrderScalarOrbit_projection_open_quotient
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
    let π := (clockOrbitProjection P : L → Q)
    IsOpenQuotientMap π := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  let π := (clockOrbitProjection P : L → Q)
  let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  change IsOpenQuotientMap π
  have hF : Continuous (fun gx : T × L => F gx.1 gx.2) :=
    actualBookProperOrderScalarLevelTorusOnLevel_continuous z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  letI : ContinuousConstVAdd P L := ⟨fun a => by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective a
    let g : T := actualBookUnitCircleAlong z (actualBookUnitCircleClock t)
    have h : Continuous (F g) := hF.comp (continuous_const.prodMk continuous_id)
    exact h.congr (fun x =>
      actualBookProperOrderScalarLevelFullTorus_at_reciprocal_clock z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q t x)⟩
  have hs : Surjective π := by
    intro b
    refine Quotient.inductionOn b ?_
    intro x
    exact ⟨x,rfl⟩
  exact ⟨hs,clockOrbitProjection_continuous (G:=P) (N:=L),clockOrbitProjection_isOpen (G:=P) (N:=L)⟩

/-- Joint continuity on the actual quotient uses the product with
the proved open quotient map, not a product rule for arbitrary
quotient maps and not a claimed smooth quotient action. -/
theorem actualBookProperOrderScalarOrbitFullTorusMulAction_continuous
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
    letI := actualBookProperOrderScalarOrbitFullTorusMulAction z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
    Continuous (fun gb : T × Q => gb.1 • gb.2) := by
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let P := AddCircle (1/(m:ℝ))
  let Q := ClockOrbitQuotient P L
  letI := actualBookProperOrderScalarOrbitFullTorusMulAction z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let π := (clockOrbitProjection P : L → Q)
  let F := actualBookProperOrderScalarLevelTorusOnLevel z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let A := actualBookProperOrderScalarOrbitFullTorusMap z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  let act : T × Q → Q := fun gb => A gb.1 gb.2
  change Continuous act
  have hπ : IsOpenQuotientMap π :=
    actualBookProperOrderScalarOrbit_projection_open_quotient z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q
  have hP : IsOpenQuotientMap (Prod.map (id : T → T) π) :=
    (IsOpenQuotientMap.id (X:=T)).prodMap hπ
  apply hP.isQuotientMap.continuous_iff.mpr
  have he : act ∘ Prod.map (id : T → T) π =
      (fun gx : T × L => π (F gx.1 gx.2)) :=
    funext fun gx => actualBookProperOrderScalarOrbitFullTorusMap_projection z m hm hAct μ hμ Ω hHam hAlt hSmooth hClosed p q gx.1 gx.2
  rw [he]
  exact hπ.continuous.comp (actualBookProperOrderScalarLevelTorusOnLevel_continuous z m hAct μ hμ Ω hHam hAlt hSmooth hClosed p q)

#print axioms actualBookProperOrderScalarLevelFullTorus_at_reciprocal_clock
#print axioms actualBookProperOrderScalarOrbit_projection_open_quotient
#print axioms actualBookProperOrderScalarOrbitFullTorusMulAction_continuous
end CannasHarness.Chapter28ActualBookProperOrderScalarOrbitOriginalTorusContinuity
