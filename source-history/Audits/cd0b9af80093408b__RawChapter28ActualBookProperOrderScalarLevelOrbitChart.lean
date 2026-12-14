import CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChartTransition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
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
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity
open CannasHarness.Chapter28NativeClockActualTransverseJet
open CannasHarness.Chapter28NativeClockLocalProduct
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedProduct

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

open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedDiffeomorph

open CannasHarness.Chapter28CompactClockSaturatedOverlap
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedOverlap

open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ClockOrbitQuotientChart
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChart

/-- In the original order-two case every true stock quotient point
is covered, and every real time in its actual saturated physical
product gives exactly the same quotient chart coordinate. -/
theorem raw_actual_book_order_two_orbit_chart_forgets_real_clock
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z 2) (q : connectedComponent p) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    let τ : ℝ := 1/2
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let L := nativeScalarHeightLevel H q
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    let π : L → ClockOrbitQuotient (AddCircle τ) L := clockOrbitProjection (AddCircle τ)
    let hπ := actualBookProperOrderScalarLevelOrbitProjection_isOpen
      z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    ∀ y : ClockOrbitQuotient (AddCircle τ) L,
      ∃ (r : L) (A : NativeClockLocalProduct Γ r (Y r))
        (B : CompactClockSaturatedProduct (G:=AddCircle τ) r
           (nativeClockTransverseSlice r A.functional) A.radius),
        let c := clockOrbitChart B hπ
        y ∈ c.source ∧
        ∀ (t : ℝ) (a : AddCircle τ) (w : B.diskOpen),
          c (π (t +ᵥ (B.homeomorph (a,w) : L))) = w.1 := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  let τ : ℝ := 1/2
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let L := nativeScalarHeightLevel H q
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let π : L → ClockOrbitQuotient (AddCircle τ) L := clockOrbitProjection (AddCircle τ)
  let hπ := actualBookProperOrderScalarLevelOrbitProjection_isOpen
    z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  change ∀ y : ClockOrbitQuotient (AddCircle τ) L,
    ∃ (r : L) (A : NativeClockLocalProduct Γ r (Y r))
      (B : CompactClockSaturatedProduct (G:=AddCircle τ) r
        (nativeClockTransverseSlice r A.functional) A.radius), _
  intro y
  obtain ⟨r,_,A,_,B,hy,_,_,hRead,_⟩ := exists_actualBookProperOrderScalarLevelOrbitChart
    z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q y
  refine ⟨r,A,B,hy,?_⟩
  intro t a w
  let x := (B.homeomorph (a,w):L)
  have hC : (t:AddCircle τ) +ᵥ x = t +ᵥ x :=
    actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe z 2 hm hAct μ hμ Ω hHam hAlt p q t x
  have he : π (t +ᵥ x) = π x :=
    (congrArg π hC).symm.trans (clockOrbitProjection_vadd (t:AddCircle τ) x)
  exact (congrArg (clockOrbitChart B hπ) he).trans (hRead a w)

#print axioms raw_actual_book_order_two_orbit_chart_forgets_real_clock
