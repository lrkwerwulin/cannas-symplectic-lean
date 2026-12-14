import CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevelTangent

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarSliceCharacteristic
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentGenerator
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeCyclicFixedPairing
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLevelSliceJet
open CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevelTangent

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

/-- The literal two-slot pullback of the previously verified original
component pairing by the actual scalar-level inverse parameter. -/
def actualBookProperOrderScalarSlicePairing
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (p : S z m) (q : connectedComponent p) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) :
    letI := actualBookProperOrderComponentChartedSpace (E:=E) (M:=M) z m hm hAct p
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    (A : NativeScalarHeightLocalChart (E:=F) H q) → NativeScalarHeightLevelSlice A →
      Kq → Kq →L[ℝ] Kq →L[ℝ] ℝ :=
  letI := actualBookProperOrderComponentChartedSpace (E:=E) (M:=M) z m hm hAct p
  fun A B v => cyclicBilinearPullback
    (actualBookProperOrderComponentPairing z m hm hAct Ω p (B.chart.symm v : connectedComponent p))
    (nativeScalarHeightLevelSliceJet A B v)

/-- No new two-form is selected: the evaluated pairing is the original
ambient pairing with both vectors pushed by the actual two native jets. -/
theorem actualBookProperOrderScalarSlicePairing_apply
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (p : S z m) (q : connectedComponent p) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) :
    letI := actualBookProperOrderComponentChartedSpace (E:=E) (M:=M) z m hm hAct p
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    ∀ (A : NativeScalarHeightLocalChart (E:=F) H q) (B : NativeScalarHeightLevelSlice A)
      (v u w : Kq),
      let x := (B.chart.symm v : connectedComponent p)
      let J := nativeScalarHeightLevelSliceJet A B v
      let L : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) IE (cyclicStratumComponentInclusion p) x
      actualBookProperOrderScalarSlicePairing z m hm hAct μ p q Ω A B v u w =
        Ω (cyclicStratumComponentInclusion p x) (L (J u)) (L (J w)) := fun _ _ _ _ _ => rfl

/-- At every actual target point the whole radical is the unique
native slice lift of the original nonzero positive-clock generator's
line. The same true linear image and its dimension are identified. -/
theorem actualBookProperOrderScalarSlicePairing_characteristic
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (p : S z m) (q : connectedComponent p) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hμ : ContMDiff IE IV ∞ μ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    :
    letI := actualBookProperOrderComponentChartedSpace (E:=E) (M:=M) z m hm hAct p
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    ∀ (A : NativeScalarHeightLocalChart (E:=F) H q) (B : NativeScalarHeightLevelSlice A)
      (v : Kq), v ∈ B.chart.target →
      let x := (B.chart.symm v : connectedComponent p)
      (∀ u, (∀ w, Ω (cyclicStratumComponentInclusion p x) u w = 0) → u = 0) →
      (∀ u, Ω (cyclicStratumComponentInclusion p x) u u = 0) →
      let X := actualBookProperOrderComponentGenerator z m hm hAct p x
      let J := nativeScalarHeightLevelSliceJet A B v
      let R := (actualBookProperOrderScalarSlicePairing z m hm hAct μ p q Ω A B v).ker
      ∃ Y : Kq, Y ≠ 0 ∧ J Y = X ∧ (∀ u, J u = X → u = Y) ∧
        R = Submodule.span ℝ {Y} ∧ R.map J.toLinearMap = Submodule.span ℝ {X} ∧
        Module.finrank ℝ R = 1 := by
  letI := actualBookProperOrderComponentChartedSpace (E:=E) (M:=M) z m hm hAct p
  let H := actualBookProperOrderComponentHeight z m μ p
  let F := K z m p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  dsimp only
  intro A B v hv hND hAlt
  let x := (B.chart.symm v : connectedComponent p)
  let J := nativeScalarHeightLevelSliceJet A B
  let ωslice := actualBookProperOrderScalarSlicePairing z m hm hAct μ p q Ω A B
  let X := actualBookProperOrderComponentGenerator z m hm hAct p x
  let C := actualBookProperOrderComponentPairing z m hm hAct Ω p x
  let L : F →L[ℝ] ℝ := nativeScalarHeightJet (E:=F) H x
  have hPair (a b : Kq) : ωslice v a b = C (J v a) (J v b) := rfl
  obtain ⟨hJi,hJr⟩ := nativeScalarHeightLevelSlice_jet_injective_range A B v hv
  have hHamC (u : F) : C X u = L u :=
    actualBookProperOrderComponentHamiltonian z m hm hAct μ hμ Ω hHam p x u
  have hNDC (u : F) (hu : ∀ w, C u w = 0) : u = 0 :=
    actualBookProperOrderComponentPairing_nondegenerate z m hm hAct Ω hΩ p x hND u hu
  have hX : X ≠ 0 := actualBookProperOrderComponentGenerator_ne_zero z m hm hAct p x
  have hX0 : L X = 0 := by
    rw [←hHamC X]
    exact hAlt _
  have hXr : X ∈ (J v).toLinearMap.range := by
    rw [hJr]
    exact hX0
  obtain ⟨Y,hY⟩ := hXr
  change J v Y = X at hY
  have hY0 : Y ≠ 0 := by
    intro he
    rw [he,map_zero] at hY
    exact hX hY.symm
  let y : ℝ × Kq := (0,v)
  have hy : y ∈ A.chart.target := by
    rw [B.target_eq] at hv
    exact hv
  let R : (ℝ × Kq) →L[ℝ] F := mfderiv 𝓘(ℝ,ℝ × Kq) 𝓘(ℝ,F) A.chart.symm y
  let a : F := R (1,0)
  have hLa : L a = 1 := by
    change nativeScalarHeightJet (E:=F) H (B.chart.symm v : connectedComponent p) (R (1,0)) = 1
    rw [B.inverse_readout v hv]
    exact DFunLike.congr_fun (nativeScalarHeightLocalChart_inverse_heightJet A y hy) (1,0)
  have hK : (ωslice v).ker = Submodule.span ℝ {Y} := by
    ext u
    rw [Submodule.mem_span_singleton]
    change ωslice v u = 0 ↔ ∃ c : ℝ, c • Y = u
    constructor
    · intro hu
      let c := C (J v u) a
      have hC (w : F) : C (J v u) w = c * L w := by
        let w₀ := w - L w • a
        have hW : L w₀ = 0 := by
          dsimp only [w₀]
          rw [map_sub,map_smul,hLa,smul_eq_mul,mul_one,sub_self]
        have hWr : w₀ ∈ (J v).toLinearMap.range := by
          rw [hJr]
          exact hW
        obtain ⟨t,ht⟩ := hWr
        change J v t = w₀ at ht
        have hCt : C (J v u) (J v t) = 0 := by
          rw [← hPair u t,hu]
          rfl
        rw [ht] at hCt
        dsimp only [w₀] at hCt
        rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hCt
        exact hCt.trans (mul_comm _ _)
      have hLine : J v u - c • X = 0 := by
        apply hNDC
        intro w
        rw [map_sub,map_smul,sub_apply,smul_apply,
          smul_eq_mul,hHamC,hC,sub_self]
      refine ⟨c,hJi ?_⟩
      rw [map_smul,hY]
      exact (sub_eq_zero.mp hLine).symm
    · rintro ⟨c,rfl⟩
      apply ContinuousLinearMap.ext
      intro t
      have hLt : L (J v t) = 0 := by
        have ht : J v t ∈ (J v).toLinearMap.range := ⟨t,rfl⟩
        rw [hJr] at ht
        exact ht
      rw [hPair,map_smul,hY,map_smul,smul_apply,hHamC,hLt,smul_zero]
      rfl
  refine ⟨Y,hY0,hY,fun u hu => hJi (hu.trans hY.symm),hK,?_,?_⟩
  · rw [hK,Submodule.map_span,Set.image_singleton]
    change Submodule.span ℝ {J v Y} = _
    rw [hY]
  · rw [hK]
    exact finrank_span_singleton hY0

#print axioms actualBookProperOrderScalarSlicePairing
#print axioms actualBookProperOrderScalarSlicePairing_apply
#print axioms actualBookProperOrderScalarSlicePairing_characteristic
end CannasHarness.Chapter28ActualBookProperOrderScalarSliceCharacteristic
