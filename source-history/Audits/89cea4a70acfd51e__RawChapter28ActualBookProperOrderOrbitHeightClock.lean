import CannasHarness.Chapter28ActualBookProperOrderOrbitInScalarSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2350000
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
open CannasHarness.Chapter28ActualBookProperOrderComponentOrbitCurve
open CannasHarness.Chapter28ActualBookProperOrderComponentGenerator
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
open CannasHarness.Chapter28ActualBookProperOrderOrbitInScalarSlice
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookProperOrderScalarSliceCharacteristic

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

/-- All positive and negative times on the order-two carrier, with
no nondegeneracy or phase-preservation input to height conservation. -/
theorem raw_actual_book_order_two_all_time_literal_height (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (p : S z 2) (q : connectedComponent p) :
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let g := actualBookProperOrderComponentOrbitCurve z 2 hAct p q
    (∀ t : ℝ, HasDerivAt (H ∘ g) 0 t) ∧ ∀ s t : ℝ, H (g (s-t)) = H q := by
  refine ⟨actualBookProperOrderComponentOrbitHeight_hasDerivAt_zero z 2 (by decide)
    hAct μ hμ Ω hHam hAlt p q,?_⟩
  intro s t
  exact actualBookProperOrderComponentOrbitHeight_constant z 2 (by decide)
    hAct μ hμ Ω hHam hAlt p q (s-t)

/-- On the unchanged actual slice, the positive-unit coordinate
derivative at time zero is nonzero and spans its literal radical
at the chosen true initial parameter, with the usual real derivative. -/
theorem raw_actual_book_order_two_slice_velocity_at_zero (z : Fin n → ℤ)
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
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let F := K z 2 p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    ∀ (A : NativeScalarHeightLocalChart (E:=F) H q) (B : NativeScalarHeightLevelSlice A)
      (v : Kq), v ∈ B.chart.target →
      let γ := actualBookProperOrderComponentOrbitInHeightLevel z 2 hm hAct μ hμ Ω hHam hAlt p q
        (B.chart.symm v)
      let g := (B.chart : nativeScalarHeightLevel H q → Kq) ∘ γ
      let Y := (show ℝ →L[ℝ] Kq from mfderiv IR 𝓘(ℝ,Kq) g 0) 1
      HasDerivAt g Y 0 ∧ Y ≠ 0 ∧
        (actualBookProperOrderScalarSlicePairing z 2 hm hAct μ p q Ω A B v).ker = Submodule.span ℝ {Y} := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let F := K z 2 p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  dsimp only
  intro A B v hv
  let γ := actualBookProperOrderComponentOrbitInHeightLevel z 2 hm hAct μ hμ Ω hHam hAlt p q
    (B.chart.symm v)
  let g := (B.chart : nativeScalarHeightLevel H q → Kq) ∘ γ
  obtain ⟨hU,h0,hg0,hg,hG⟩ := actualBookProperOrderScalarSliceClock_characteristic
    z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q A B v hv
  have hD := ((hg.contMDiffAt (hU.mem_nhds h0)).mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨_,_,_,_,hNZ,hRad⟩ := hG 0 h0
  have h0v : g 0 = v := hg0
  change (actualBookProperOrderScalarSlicePairing z 2 hm hAct μ p q Ω A B (g 0)).ker = _ at hRad
  rw [h0v] at hRad
  exact ⟨hD.hasFDerivAt.hasDerivAt,hNZ,hRad⟩

#print axioms raw_actual_book_order_two_all_time_literal_height
#print axioms raw_actual_book_order_two_slice_velocity_at_zero
