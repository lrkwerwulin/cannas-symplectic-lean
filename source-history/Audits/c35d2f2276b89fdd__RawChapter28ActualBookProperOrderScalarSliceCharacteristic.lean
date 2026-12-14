import CannasHarness.Chapter28ActualBookProperOrderScalarSlicePhysicalRadical

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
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
open CannasHarness.Chapter28ActualBookProperOrderComponentGenerator
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLevelSliceJet
open CannasHarness.Chapter28ActualBookProperOrderScalarSliceCharacteristic
open CannasHarness.Chapter28ActualBookProperOrderScalarSlicePhysicalRadical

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

/-- An actual order-two center gives an actual local chart whose
radical at its zero parameter has dimension one, and pushes to
the original ambient generator's line at the chosen original point. -/
theorem raw_actual_book_order_two_scalar_level_characteristic_center (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (p : S z 2) (q : connectedComponent p)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (hAlt : ∀ (x : M) u, Ω x u u = 0) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let F := K z 2 p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    ∃ (A : NativeScalarHeightLocalChart (E:=F) H q) (B : NativeScalarHeightLevelSlice A),
      let R := (actualBookProperOrderScalarSlicePairing z 2 hm hAct μ p q Ω A B 0).ker
      let L : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE
        (fun u ↦ cyclicStratumComponentInclusion p (B.chart.symm u : connectedComponent p)) 0
      0 ∈ B.chart.target ∧ Module.finrank ℝ R = 1 ∧
      R.map L.toLinearMap = Submodule.span ℝ {actualBookRealOrbitPhysicalGenerator (E:=E) z ((q:S z 2):M)} := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  obtain ⟨A,B,hB⟩ := exists_actualBookProperOrderHeightLevel_physical_characteristic
    z 2 hm hAct μ p q Ω hμ hHam hΩ hND hAlt
  have h0 := B.chart.map_source B.center_mem
  rw [B.center_zero] at h0
  have hc : (B.chart.symm 0 : connectedComponent p) = q := by
    have ee := congrArg Subtype.val (B.chart.left_inv B.center_mem)
    simpa only [B.center_zero] using ee
  obtain ⟨hDim,_,hRan⟩ := hB 0 h0
  change _ = Submodule.span ℝ {actualBookRealOrbitPhysicalGenerator (E:=E) z
    (cyclicStratumComponentInclusion p (B.chart.symm 0 : connectedComponent p))} at hRan
  rw [hc] at hRan
  exact ⟨A,B,h0,hDim,hRan⟩

/-- Evaluation uses the given original Ω and the actual composite
native derivative into M at the same inverse-slice point. -/
theorem raw_actual_book_scalar_level_pairing_is_native_physical_pullback
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    ∀ (A : NativeScalarHeightLocalChart (E:=F) H q) (B : NativeScalarHeightLevelSlice A)
      (v : Kq), v ∈ B.chart.target → ∀ u w : Kq,
        let f := fun j ↦ cyclicStratumComponentInclusion p (B.chart.symm j : connectedComponent p)
        let L : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE f v
        actualBookProperOrderScalarSlicePairing z m hm hAct μ p q Ω A B v u w =
          Ω (f v) (L u) (L w) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let H := actualBookProperOrderComponentHeight z m μ p
  let F := K z m p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  dsimp only
  intro A B v hv u w
  let i := cyclicStratumComponentInclusion p
  let P := fun j : Kq ↦ (B.chart.symm j : connectedComponent p)
  let L : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE (i ∘ P) v
  let J := nativeScalarHeightLevelSliceJet A B v
  let Ji : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) IE i (P v)
  have hi : ContMDiff 𝓘(ℝ,F) IE ∞ i := (actualBookCircleProperOrderComponent_native z m hm hAct p).2
  have hP := (nativeScalarHeightLevelSlice_hasMFDerivAt A B v hv).mdifferentiableAt
  have hL : L = Ji.comp J := mfderiv_comp v (hi.mdifferentiableAt (by simp)) hP
  change actualBookProperOrderScalarSlicePairing z m hm hAct μ p q Ω A B v u w =
    Ω (i (P v)) (L u) (L w)
  rw [hL]
  exact actualBookProperOrderScalarSlicePairing_apply z m hm hAct μ p q Ω A B v u w

#print axioms raw_actual_book_order_two_scalar_level_characteristic_center
#print axioms raw_actual_book_scalar_level_pairing_is_native_physical_pullback
