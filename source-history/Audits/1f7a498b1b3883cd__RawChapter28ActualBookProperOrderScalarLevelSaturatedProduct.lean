import CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedProduct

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

/-- A neighborhood of the actual order-two level point really
contains full real orbits, not merely the short clock arcs. -/
theorem raw_actual_book_order_two_full_open_saturation
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z 2) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let L := nativeScalarHeightLevel H q
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
    ∃ (A : NativeClockLocalProduct Γ r Y)
      (B : CompactClockSaturatedProduct (G:=AddCircle (1/2:ℝ)) r
        (nativeClockTransverseSlice r A.functional) A.radius),
      let O := range (compactClockLocalPhaseProduct (G:=AddCircle (1/2:ℝ))
        (nativeClockTransverseSlice r A.functional) B.radius)
      IsOpen O ∧ r ∈ O ∧ ∀ (t : ℝ) (x : L), t +ᵥ x ∈ O ↔ x ∈ O := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let L := nativeScalarHeightLevel H q
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  obtain ⟨A,_,B,hSat⟩ := exists_actualBookProperOrderScalarLevelSaturatedProduct
    z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  change ∃ (A : NativeClockLocalProduct Γ r Y)
    (B : CompactClockSaturatedProduct (G:=AddCircle (1/2:ℝ)) r
      (nativeClockTransverseSlice r A.functional) A.radius), _
  exact ⟨A,B,B.open_image,B.center_mem,hSat⟩

/-- At arbitrary real time, the true full-phase local homeomorphism
still projects to the original physical clock at the actual slice point. -/
theorem raw_actual_book_order_two_saturated_homeomorph_physical
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z 2) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let L := nativeScalarHeightLevel H q
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
    let i := fun v : L ↦ (((v:connectedComponent p):S z 2):M)
    ∃ (A : NativeClockLocalProduct Γ r Y)
      (B : CompactClockSaturatedProduct (G:=AddCircle (1/2:ℝ)) r
        (nativeClockTransverseSlice r A.functional) A.radius),
      ∀ (t : ℝ) (w : Metric.ball (0:A.functional.ker) B.radius),
        i (B.homeomorph ((t : AddCircle (1/2:ℝ)),w)).1 =
          actualBookUnitCircleRealAction z (t,i (nativeClockTransverseSlice r A.functional w.1)) := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let L := nativeScalarHeightLevel H q
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  obtain ⟨A,_,B,_⟩ := exists_actualBookProperOrderScalarLevelSaturatedProduct
    z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  let i := fun v : L ↦ (((v:connectedComponent p):S z 2):M)
  change ∃ (A : NativeClockLocalProduct Γ r Y)
    (B : CompactClockSaturatedProduct (G:=AddCircle (1/2:ℝ)) r
      (nativeClockTransverseSlice r A.functional) A.radius), _
  refine ⟨A,B,?_⟩
  intro t w
  have hP := B.homeomorph_apply ((t : AddCircle (1/2:ℝ)),w)
  have hC := actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe
    z 2 hm hAct μ hμ Ω hHam hAlt p q t (nativeClockTransverseSlice r A.functional w.1)
  have hA := actualBookProperOrderScalarLevelRealAddAction_physical
    z 2 hm hAct μ hμ Ω hHam hAlt p q t (nativeClockTransverseSlice r A.functional w.1)
  exact (congrArg i (hP.trans hC)).trans hA

#print axioms raw_actual_book_order_two_full_open_saturation
#print axioms raw_actual_book_order_two_saturated_homeomorph_physical
