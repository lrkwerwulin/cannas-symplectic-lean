import CannasHarness.Chapter28ActualBookProperOrderScalarLevelSmoothPairing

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
open CannasHarness.Chapter28NativeCyclicFixedPairing
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelPairing
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSmoothPairing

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

/-- For order two, global coefficient smoothness means the literal
two-slot family in every actual preferred chart, only on its target. -/
theorem raw_actual_book_order_two_scalar_level_smooth_coefficients
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (hSmooth : CyclicNativeBilinearChartSmooth Ω)
    (p : S z 2) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
    let P := actualBookProperOrderScalarLevelPairing z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    let c := chartAt Kq r
    ContDiffOn ℝ ∞ (cyclicNativeBilinearInChart P c) c.target := by
  exact (actualBookProperOrderScalarLevelPairing_nativeSmooth z 2 (by decide) hAct μ hμ Ω hHam hΩ hND hSmooth p q) r

/-- The target component chart can be chosen at the actual image
of any real level chart point. No independent overlap witness
or invented target coordinates are used for the dual slot readout. -/
theorem raw_actual_book_order_two_scalar_level_coefficient_at_image_chart
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z 2) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let F := K z 2 p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
    let c := chartAt Kq r
    let P := actualBookProperOrderScalarLevelPairing z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    let B := actualBookProperOrderComponentPairing z 2 hm hAct Ω p
    ∀ x ∈ c.target,
      let b := chartAt F (j (c.symm x))
      let g := (b : connectedComponent p → F) ∘ (j ∘ c.symm)
      ∀ u v : Kq, cyclicNativeBilinearInChart P c x u v =
        cyclicNativeBilinearInChart B b (g x) (fderiv ℝ g x u) (fderiv ℝ g x v) := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let F := K z 2 p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
  let c := chartAt Kq r
  dsimp only
  intro x hx u v
  let s := j (c.symm x)
  let b := chartAt F s
  let U := c.target ∩ c.symm ⁻¹' (j ⁻¹' b.source)
  have hxU : x ∈ U := ⟨hx,mem_chart_source F s⟩
  have hEq := (actualBookProperOrderScalarLevelPairing_chartWindow z 2 hm hAct μ hμ Ω hHam hΩ hND p q r s).2.2.2.2
  exact congrArg (fun A : Kq →L[ℝ] Kq →L[ℝ] ℝ => A u v) (hEq hxU)

#print axioms raw_actual_book_order_two_scalar_level_smooth_coefficients
#print axioms raw_actual_book_order_two_scalar_level_coefficient_at_image_chart
