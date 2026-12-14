import CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedOverlap
import CannasHarness.Chapter28ClockOrbitQuotientChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChart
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

/-- The canonical projection for the actual reciprocal-period action
on the original scalar level is open in the inherited stock quotient
topology. The continuity needed for stock openness comes from the
actual already-verified smooth action. -/
theorem actualBookProperOrderScalarLevelOrbitProjection_isOpen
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
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
    let τ : ℝ := 1/(m:ℝ)
    IsOpenMap (clockOrbitProjection (AddCircle τ) : L → ClockOrbitQuotient (AddCircle τ) L) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let L := nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q
  let τ : ℝ := 1/(m:ℝ)
  have hτ : 0<τ := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  letI := actualAddCircleChartedSpace τ hτ
  have hC : Continuous (fun x : AddCircle τ × L => x.1 +ᵥ x.2) :=
    (actualBookProperOrderScalarLevelEffectiveCircleAddAction_contMDiffVAdd
      z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q).contMDiff_vadd.continuous
  letI : ContinuousConstVAdd (AddCircle τ) L :=
    ⟨fun a => hC.comp (continuous_const.prodMk continuous_id)⟩
  exact clockOrbitProjection_isOpen

/-- Every actual quotient point has a literal quotient chart built
from its representative's existing native saturated phase/disk box.
The coordinate is its transverse disk coordinate and the inverse
is the orbit class of the same original zero-phase section. -/
theorem exists_actualBookProperOrderScalarLevelOrbitChart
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
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    let τ : ℝ := 1/(m:ℝ)
    let π : L → ClockOrbitQuotient (AddCircle τ) L := clockOrbitProjection (AddCircle τ)
    let hπ := actualBookProperOrderScalarLevelOrbitProjection_isOpen
      z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    ∀ y : ClockOrbitQuotient (AddCircle τ) L,
      ∃ r : L, π r = y ∧
      ∃ (A : NativeClockLocalProduct Γ r (Y r)), 2 * A.radius < τ ∧
      ∃ (B : CompactClockSaturatedProduct (G:=AddCircle τ) r
        (nativeClockTransverseSlice r A.functional) A.radius),
        let e := clockOrbitChart B hπ
        y ∈ e.source ∧ e.source = π '' (B.imageOpen : Set L) ∧ e.target = (B.diskOpen : Set A.functional.ker) ∧
        (∀ (a : AddCircle τ) (w : B.diskOpen), e (π (B.homeomorph (a,w) : L)) = w.1) ∧
        ∀ w : B.diskOpen, e.symm w.1 = π (nativeClockTransverseSlice r A.functional w.1) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let τ : ℝ := 1/(m:ℝ)
  let π : L → ClockOrbitQuotient (AddCircle τ) L := clockOrbitProjection (AddCircle τ)
  let hπ := actualBookProperOrderScalarLevelOrbitProjection_isOpen
    z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  change ∀ y : ClockOrbitQuotient (AddCircle τ) L, ∃ r : L, π r = y ∧
    ∃ A : NativeClockLocalProduct Γ r (Y r), 2 * A.radius < τ ∧ _
  intro y
  obtain ⟨r,hr⟩ := Quotient.exists_rep y
  change π r = y at hr
  obtain ⟨A,hA,B,_⟩ := exists_actualBookProperOrderScalarLevelSaturatedProduct
    z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  have hy : y ∈ (clockOrbitChart B hπ).source :=
    (clockOrbitChart_source B hπ).symm ▸ ⟨r,B.center_mem,hr⟩
  exact ⟨r,hr,A,hA,B,hy,clockOrbitChart_source B hπ,clockOrbitChart_target B hπ,
    clockOrbitChart_apply_product B hπ,clockOrbitChart_symm_apply B hπ⟩

#print axioms actualBookProperOrderScalarLevelOrbitProjection_isOpen
#print axioms exists_actualBookProperOrderScalarLevelOrbitChart
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChart
