import CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChartedSpace
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitIsManifold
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

/-- On the unchanged original reciprocal-circle orbit quotient the
actual all-center atlas is a native smooth atlas. Each hypothesis of
compatibility comes from that particular pair of real quotient
charts, using their already verified transverse comparison. -/
theorem actualBookProperOrderScalarLevelOrbit_isManifold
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
    letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    IsManifold 𝓘(ℝ,ClockOrbitCommonModel Kq) ∞ (ClockOrbitQuotient (AddCircle τ) L) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let τ : ℝ := 1/(m:ℝ)
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let hπ := actualBookProperOrderScalarLevelOrbitProjection_isOpen
    z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let Q := ClockOrbitQuotient (AddCircle τ) L
  let F : ∀ x : Q, ClockOrbitAtlasDatum (G:=AddCircle τ) Γ Y x :=
    actualBookProperOrderScalarLevelOrbitAtlasData z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  have h (x y : Q) : ClockOrbitNativeTransverseOverlap (F x).full (F y).full := by
    obtain ⟨k,hK,_,_,_⟩ := actualBookProperOrderScalarLevelOrbitChartTransition
      z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q (F x).base (F y).base
      (F x).short (F x).full (F y).short (F y).full
    exact ⟨k,hK⟩
  exact clockOrbitNativeAtlas_isManifold hπ F h

#print axioms actualBookProperOrderScalarLevelOrbit_isManifold
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitIsManifold
