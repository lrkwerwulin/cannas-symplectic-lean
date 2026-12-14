import CannasHarness.Chapter28ActualBookProperOrderScalarLevelTransverseSlice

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
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelTransverseSlice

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

/-- The slice chart projects to the original physical real clock on
the actual product window, shorter than the literal half period. -/
theorem raw_actual_book_order_two_transverse_chart_physical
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
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let L := nativeScalarHeightLevel H q
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
    let i := fun v : L ↦ (((v:connectedComponent p):S z 2):M)
    ∃ A : NativeClockLocalProduct Γ r Y, 2 * A.radius < (1/2:ℝ) ∧
      ∀ x ∈ A.chart.source,
        i (A.chart x) = actualBookUnitCircleRealAction z (x.1,i (nativeClockTransverseSlice r A.functional x.2)) := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let L := nativeScalarHeightLevel H q
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  let i := fun v : L ↦ (((v:connectedComponent p):S z 2):M)
  obtain ⟨A,hA,_,_⟩ := exists_actualBookProperOrderScalarLevelTransverseSlice
    z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  change ∃ A : NativeClockLocalProduct Γ r Y, 2 * A.radius < (1/2:ℝ) ∧ _
  refine ⟨A,hA,?_⟩
  intro x hx
  exact congrArg i (A.readout x hx)

/-- The same constructed chart contains the true original clock axis
and its real transverse slice has the literal intrinsic inclusion jet. -/
theorem raw_actual_book_order_two_transverse_slice_and_orbit_axis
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
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let L := nativeScalarHeightLevel H q
    let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
    ∃ A : NativeClockLocalProduct Γ r Y,
      HasMFDerivAt 𝓘(ℝ,A.functional.ker) 𝓘(ℝ,Kq)
        (nativeClockTransverseSlice r A.functional) 0 A.functional.ker.subtypeL ∧
      A.functional Y = 1 ∧
      ∀ t ∈ Metric.ball (0:ℝ) A.radius, A.chart (t,0) = Γ (t,r) := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z 2 hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let L := nativeScalarHeightLevel H q
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
  letI := (actualBookProperOrderScalarLevel_native z 2 hm hAct μ hμ Ω hHam hΩ hND p q).1
  obtain ⟨A,_,_,_⟩ := exists_actualBookProperOrderScalarLevelTransverseSlice
    z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  change ∃ A : NativeClockLocalProduct Γ r Y,
    HasMFDerivAt 𝓘(ℝ,A.functional.ker) 𝓘(ℝ,Kq)
      (nativeClockTransverseSlice r A.functional) 0 A.functional.ker.subtypeL ∧
    A.functional Y = 1 ∧ _
  refine ⟨A,(nativeClockTransverseSlice_geometry r A.functional).2.2.2,A.normalized,?_⟩
  intro t ht
  have h : (t,0) ∈ A.chart.source := A.source_eq.symm ▸ ⟨ht,Metric.mem_ball_self A.radius_pos⟩
  have hc := A.readout (t,0) h
  change A.chart (t,0) = Γ (t,nativeClockTransverseSlice r A.functional 0) at hc
  rwa [nativeClockTransverseSlice_zero] at hc

#print axioms raw_actual_book_order_two_transverse_chart_physical
#print axioms raw_actual_book_order_two_transverse_slice_and_orbit_axis
