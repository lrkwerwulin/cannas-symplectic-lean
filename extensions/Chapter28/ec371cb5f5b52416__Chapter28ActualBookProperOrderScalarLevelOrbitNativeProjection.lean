import CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitIsManifold
import CannasHarness.Chapter28ClockOrbitNativeSection
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitNativeProjection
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

open CannasHarness.Chapter28ClockOrbitCommonModel
open CannasHarness.Chapter28ClockOrbitNativeAtlas

open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChartedSpace
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChartTransition
open CannasHarness.Chapter28ClockOrbitCommonChart

open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitIsManifold
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChartedSpace
open CannasHarness.Chapter28ClockOrbitNativeProjection
open CannasHarness.Chapter28ClockOrbitNativeSection

/-- Native smoothness of the actual reciprocal-circle quotient
projection on the original fixed height level and original atlas.
At every original point there is a true smooth local section in the
preferred quotient chart, through that point. The two actual
manifold derivatives compose to the identity. -/
theorem actualBookProperOrderScalarLevelOrbitNativeProjection
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let L := nativeScalarHeightLevel H q
    let τ : ℝ := 1/(m:ℝ)
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    let P := ClockOrbitCommonModel Kq
    let Q := ClockOrbitQuotient (AddCircle τ) L
    let π : L → Q := clockOrbitProjection (AddCircle τ)
    let IK := 𝓘(ℝ,Kq)
    let IP := 𝓘(ℝ,P)
    letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    ContMDiff IK IP ∞ π ∧ ∀ x : L,
      let y := π x
      let U := (chartAt P y).source
      ∃ s : Q → L, ContMDiffOn IP IK ∞ s U ∧ s y = x ∧ EqOn (π ∘ s) id U ∧
        (mfderiv IK IP π x).comp (mfderiv IP IK s y) = ContinuousLinearMap.id ℝ P := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).1
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let τ : ℝ := 1/(m:ℝ)
  let Kq := NativeScalarHeightKernel (E:=K z m p) H q
  let P := ClockOrbitCommonModel Kq
  let Q := ClockOrbitQuotient (AddCircle τ) L
  let π : L → Q := clockOrbitProjection (AddCircle τ)
  let IK := 𝓘(ℝ,Kq)
  let IP := 𝓘(ℝ,P)
  letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let F := actualBookProperOrderScalarLevelOrbitAtlasData z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let hπ := actualBookProperOrderScalarLevelOrbitProjection_isOpen
    z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  have hM : IsManifold IP ∞ Q :=
    actualBookProperOrderScalarLevelOrbit_isManifold z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  have hτ : 0<τ := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  letI := actualAddCircleChartedSpace τ hτ
  have hG : ContMDiff (ModelWithCorners.prod IR IK) IK ∞ (fun x : AddCircle τ × L => x.1 +ᵥ x.2) :=
    (actualBookProperOrderScalarLevelEffectiveCircleAddAction_contMDiffVAdd
      z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q).contMDiff_vadd
  have hI (y : Q) : clockSaturatedNativeInverseSmooth (E:=Kq) hτ (F y).full := by
    let d := F y
    have hR (v : ℝ × d.short.functional.ker) (hv : v ∈ d.short.chart.source) :
        d.short.chart v = (v.1 : AddCircle τ) +ᵥ nativeClockTransverseSlice d.base d.short.functional v.2 :=
      (d.short.readout v hv).trans (actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe
        z m hm hAct μ hμ Ω hHam hAlt p q v.1 (nativeClockTransverseSlice d.base d.short.functional v.2)).symm
    exact nativeClockSaturatedProduct_inverse_smooth hτ hG d.short d.full hR
  have hP : ContMDiff IK IP ∞ π := clockOrbitNativeProjection_smooth hπ F hτ hM hI
  exact ⟨hP,fun r => clockOrbitNativeProjection_section_split hπ F hτ hM hG hP r⟩

#print axioms actualBookProperOrderScalarLevelOrbitNativeProjection
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitNativeProjection
