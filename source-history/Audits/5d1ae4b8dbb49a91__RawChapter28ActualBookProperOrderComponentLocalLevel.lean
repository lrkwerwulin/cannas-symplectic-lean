import CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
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
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevel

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

/-- Actual order two: original scalar level, an open actual kernel
target through zero, and the actual height readout at every inverse
slice point. No regular chart is part of the input. -/
theorem raw_actual_book_order_two_literal_level_slice (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (v : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) v =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) v)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (p : S z 2) (q : connectedComponent p)
    (hND : ∀ u, (∀ v, Ω ((q:S z 2):M) u v = 0) → u = 0) :
    letI := actualBookProperOrderComponentChartedSpace z 2 (by decide) hAct p
    let H := actualBookProperOrderComponentHeight z 2 μ p
    ∃ (A : NativeScalarHeightLocalChart (E:=K z 2 p) H q) (B : NativeScalarHeightLevelSlice A),
      IsOpen B.chart.target ∧ 0 ∈ B.chart.target ∧
      (∀ v ∈ B.chart.target, H (A.chart.symm (0,v)) = H q) ∧
      ContMDiffOn 𝓘(ℝ,NativeScalarHeightKernel (E:=K z 2 p) H q) 𝓘(ℝ,K z 2 p) ∞
        (fun v ↦ (B.chart.symm v : connectedComponent p)) B.chart.target := by
  letI := actualBookProperOrderComponentChartedSpace z 2 (by decide) hAct p
  obtain ⟨A,B,hB⟩ := exists_actualBookProperOrderComponentHeightLocalLevel z 2 (by decide)
    hAct μ hμ Ω hHam hΩ p q hND
  have hz := B.chart.map_source B.center_mem
  rw [B.center_zero] at hz
  refine ⟨A,B,B.chart.open_target,hz,?_,hB⟩
  intro v hv
  rw [←B.inverse_readout v hv]
  exact (B.chart.symm v).property

/-- The direct native IFT connects the literal scalar level to the
zero part of the true open target in both directions. -/
theorem raw_native_scalar_height_exact_zero_image
    {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold (modelWithCornersSelf ℝ F) ∞ N]
    (h : N → ℝ) (hh : ContMDiff 𝓘(ℝ,F) IR ∞ h) (q : N)
    (hd : Surjective (nativeScalarHeightJet (E:=F) h q)) :
    ∃ A : NativeScalarHeightLocalChart (E:=F) h q,
      A.chart '' (A.chart.source ∩ h ⁻¹' {h q}) =
        A.chart.target ∩ {y | y.1 = 0} := by
  obtain ⟨A⟩ := exists_nativeScalarHeightLocalChart h hh q hd
  exact ⟨A,nativeScalarHeightLocalChart_level_image A⟩

#print axioms raw_actual_book_order_two_literal_level_slice
#print axioms raw_native_scalar_height_exact_zero_image
