import CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2450000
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
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarRegularLevelModels
open CannasHarness.Chapter28NativeScalarRegularLevelFixedCharts
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold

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

/-- Rank one of the genuine normal and every actual center-to-model
linear equivalence, without a connected-level assumption. -/
theorem raw_actual_book_order_two_scalar_level_fixed_kernel (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z 2) (q : connectedComponent p) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let F := K z 2 p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    1 + Module.finrank ℝ Kq = Module.finrank ℝ F ∧
      ∀ x : nativeScalarHeightLevel H q,
        Nonempty (NativeScalarHeightKernel (E:=F) H (x:connectedComponent p) ≃L[ℝ] Kq) := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  let H := actualBookProperOrderComponentHeight z 2 μ p
  have hR := actualBookProperOrderScalarLevel_regular z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  exact ⟨nativeScalarHeightKernel_finrank_succ H q (hR ⟨q,rfl⟩),
    fun x => ⟨nativeScalarHeightLevelKernelEquiv H q hR x⟩⟩

/-- The native order-two level is literally its subtype, and each
preferred centered model chart and actual physical inclusion work. -/
theorem raw_actual_book_order_two_scalar_level_native_centered_atlas (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z 2) (q : connectedComponent p) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let F := K z 2 p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    IsManifold 𝓘(ℝ,Kq) ∞ (nativeScalarHeightLevel H q) ∧
      ContMDiff 𝓘(ℝ,Kq) IE ∞ (fun x : nativeScalarHeightLevel H q =>
        cyclicStratumComponentInclusion p (x:connectedComponent p)) ∧
      ∀ x : nativeScalarHeightLevel H q, chartAt Kq x x = 0 := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := (actualBookCircleProperOrderComponent_native z 2 hm hAct p).1
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let hH := actualBookProperOrderComponentHeight_contMDiff z 2 hm hAct μ hμ p
  let hR := actualBookProperOrderScalarLevel_regular z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  obtain ⟨hM,_,hI⟩ := actualBookProperOrderScalarLevel_native z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  refine ⟨hM,hI,fun x => ?_⟩
  exact (nativeScalarHeightFixedLevelChart_center H q hH hR x).2

#print axioms raw_actual_book_order_two_scalar_level_fixed_kernel
#print axioms raw_actual_book_order_two_scalar_level_native_centered_atlas
