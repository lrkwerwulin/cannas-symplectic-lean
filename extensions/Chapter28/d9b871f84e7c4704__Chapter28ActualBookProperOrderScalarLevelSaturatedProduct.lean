import CannasHarness.Chapter28ActualBookProperOrderScalarLevelTransverseSlice
import CannasHarness.Chapter28NativeClockShortPeriodWindow
import CannasHarness.Chapter28CompactClockPhaseLocalProductTopology

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedProduct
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

/-- The true full reciprocal phase group times a smaller actual disk
is homeomorphic to its open saturated image in the original level.
No orbit quotient or replacement of the physical level is taken. -/
theorem exists_actualBookProperOrderScalarLevelSaturatedProduct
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
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let L := nativeScalarHeightLevel H q
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
    let τ : ℝ := 1/(m:ℝ)
    ∃ A : NativeClockLocalProduct Γ r Y, 2 * A.radius < τ ∧
      ∃ B : CompactClockSaturatedProduct (G:=AddCircle τ) r
          (nativeClockTransverseSlice r A.functional) A.radius,
        let O := range (compactClockLocalPhaseProduct (G:=AddCircle τ)
          (nativeClockTransverseSlice r A.functional) B.radius)
        ∀ (t : ℝ) (x : L), t +ᵥ x ∈ O ↔ x ∈ O := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  let τ : ℝ := 1/(m:ℝ)
  have hτ : 0<τ := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  letI : Fact (0 < τ) := ⟨hτ⟩
  letI := actualAddCircleChartedSpace τ hτ
  obtain ⟨A,hA,_,hRead⟩ := exists_actualBookProperOrderScalarLevelTransverseSlice
    z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  let σ := nativeClockTransverseSlice r A.functional
  let π : ℝ → AddCircle τ := fun t ↦ (t : AddCircle τ)
  have hπ : Continuous π := AddCircle.continuous_mk' τ
  have hπ0 : π 0 = 0 := rfl
  have hOpen : IsOpen (π '' Metric.ball (0:ℝ) A.radius) :=
    nativeClockShortPeriodWindow_phaseImage_open τ A.radius hτ hA
  have hCont : Continuous (fun x : AddCircle τ × L ↦ x.1 +ᵥ x.2) :=
    (actualBookProperOrderScalarLevelEffectiveCircleAddAction_contMDiffVAdd
      z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q).contMDiff_vadd.continuous
  have hFree (a : AddCircle τ) (ha : a +ᵥ r = r) : a = 0 :=
    (actualBookProperOrderScalarLevelEffectiveCircleAddAction_fixed_iff
      z m hm hAct μ hμ Ω hHam hAlt p q a r).mp ha
  obtain ⟨B⟩ := exists_compactClockSaturatedProduct hCont π hπ hπ0 r hFree A.radius
    A.radius_pos hOpen σ (nativeClockTransverseSlice_zero r A.functional) A.chart A.source_eq hRead
  change ∃ A : NativeClockLocalProduct Γ r Y, 2 * A.radius < τ ∧ _
  refine ⟨A,hA,B,?_⟩
  let O := range (compactClockLocalPhaseProduct (G:=AddCircle τ) σ B.radius)
  change ∀ (t : ℝ) (x : L), t +ᵥ x ∈ O ↔ x ∈ O
  intro t x
  have he : (t : AddCircle τ) +ᵥ x = t +ᵥ x := actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe
    z m hm hAct μ hμ Ω hHam hAlt p q t x
  rw [←he]
  exact B.saturated (t:AddCircle τ) x

#print axioms exists_actualBookProperOrderScalarLevelSaturatedProduct
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedProduct
