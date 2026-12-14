import CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChartTransition
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircleNative
open CannasHarness.Chapter28NativeClockActualTransverseJet
open CannasHarness.Chapter28NativeClockLocalProduct
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelTransverseSlice
open CannasHarness.Chapter28NativeClockShortPeriodWindow
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology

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
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedProduct
open CannasHarness.Chapter28NativeClockSaturatedDiffeomorph

open CannasHarness.Chapter28CompactClockSaturatedOverlap
open CannasHarness.Chapter28NativeClockSaturatedOverlap

open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedDiffeomorph
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ClockOrbitQuotientChart

open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChart
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedOverlap

/-- The change of these two real quotient charts on its exact entire
source and target is the genuine native transverse comparison of
the corresponding original two-center saturated boxes. This does
not install an atlas on the quotient. -/
theorem actualBookProperOrderScalarLevelOrbitChartTransition
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p)
    (r₁ r₂ : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let L := nativeScalarHeightLevel H q
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    let τ : ℝ := 1/(m:ℝ)
    let hπ := actualBookProperOrderScalarLevelOrbitProjection_isOpen
      z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    ∀ (A₁ : NativeClockLocalProduct Γ r₁ (Y r₁))
      (B₁ : CompactClockSaturatedProduct (G:=AddCircle τ) r₁
        (nativeClockTransverseSlice r₁ A₁.functional) A₁.radius)
      (A₂ : NativeClockLocalProduct Γ r₂ (Y r₂))
      (B₂ : CompactClockSaturatedProduct (G:=AddCircle τ) r₂
        (nativeClockTransverseSlice r₂ A₂.functional) A₂.radius),
      let U₁ := clockSaturatedOverlapDisk B₁ B₂
      let U₂ := clockSaturatedOverlapDisk B₂ B₁
      letI : ChartedSpace A₁.functional.ker U₁ :=
        TopologicalSpace.Opens.instChartedSpace (H:=A₁.functional.ker) U₁
      letI : ChartedSpace A₂.functional.ker U₂ :=
        TopologicalSpace.Opens.instChartedSpace (H:=A₂.functional.ker) U₂
      let c := (clockOrbitChart B₁ hπ).symm.trans (clockOrbitChart B₂ hπ)
      ∃ k : Diffeomorph 𝓘(ℝ,A₁.functional.ker) 𝓘(ℝ,A₂.functional.ker) U₁ U₂ ∞,
        k.toEquiv = clockSaturatedOverlap_transverseEquiv B₁ B₂ ∧
        c.source = (U₁ : Set A₁.functional.ker) ∧ c.target = (U₂ : Set A₂.functional.ker) ∧
        ∀ w : U₁, c w.1 = (k w).1 := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let τ : ℝ := 1/(m:ℝ)
  let hπ := actualBookProperOrderScalarLevelOrbitProjection_isOpen
    z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  change ∀ (A₁ : NativeClockLocalProduct Γ r₁ (Y r₁))
    (B₁ : CompactClockSaturatedProduct (G:=AddCircle τ) r₁
      (nativeClockTransverseSlice r₁ A₁.functional) A₁.radius)
    (A₂ : NativeClockLocalProduct Γ r₂ (Y r₂))
    (B₂ : CompactClockSaturatedProduct (G:=AddCircle τ) r₂
      (nativeClockTransverseSlice r₂ A₂.functional) A₂.radius), _
  intro A₁ B₁ A₂ B₂
  obtain ⟨_,k,_,hK,_,_⟩ := actualBookProperOrderScalarLevelSaturatedOverlap
    z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r₁ r₂ A₁ B₁ A₂ B₂
  exact ⟨k,hK,clockOrbitChart_transition_source B₁ B₂ hπ, clockOrbitChart_transition_target B₁ B₂ hπ,fun w =>
    (clockOrbitChart_transition_apply B₁ B₂ hπ w).trans
      (congrArg (fun f : clockSaturatedOverlapDisk B₁ B₂ ≃ clockSaturatedOverlapDisk B₂ B₁ =>
        (f w : A₂.functional.ker)) hK).symm⟩

#print axioms actualBookProperOrderScalarLevelOrbitChartTransition
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChartTransition
