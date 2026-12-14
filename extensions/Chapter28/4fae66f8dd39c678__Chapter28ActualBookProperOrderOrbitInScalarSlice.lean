import CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
import CannasHarness.Chapter28ActualBookProperOrderScalarSliceCharacteristic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderOrbitInScalarSlice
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
open CannasHarness.Chapter28ActualBookProperOrderTranslatedClock
open CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLevelSliceJet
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

/-- In the unchanged scalar-level slice, the coordinate of the literal
proper-order orbit is smooth on the indicated true open time window. Its actual velocity is the unique native
lift of the original clock velocity, hence spans the actual radical. -/
theorem actualBookProperOrderScalarSliceClock_characteristic
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let N := connectedComponent p
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    ∀ (A : NativeScalarHeightLocalChart (E:=F) H q) (B : NativeScalarHeightLevelSlice A)
      (v : Kq), v ∈ B.chart.target →
      let Γ := actualBookProperOrderComponentOrbitCurve z m hAct p (B.chart.symm v : N)
      let γ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q
        (B.chart.symm v)
      let U := Γ ⁻¹' A.chart.source
      let g := (B.chart : nativeScalarHeightLevel H q → Kq) ∘ γ
      IsOpen U ∧ 0 ∈ U ∧ g 0 = v ∧ ContMDiffOn IR 𝓘(ℝ,Kq) ∞ g U ∧
      ∀ t ∈ U,
        let J := nativeScalarHeightLevelSliceJet A B (g t)
        let X := actualBookProperOrderComponentGenerator z m hm hAct p (Γ t)
        let Y := (show ℝ →L[ℝ] Kq from mfderiv IR 𝓘(ℝ,Kq) g t) 1
        let R := (actualBookProperOrderScalarSlicePairing z m hm hAct μ p q Ω A B (g t)).ker
        g t ∈ B.chart.target ∧ (B.chart.symm (g t) : N) = Γ t ∧
        J Y = X ∧ (∀ w, J w = X → w = Y) ∧ Y ≠ 0 ∧ R = Submodule.span ℝ {Y} := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let N := connectedComponent p
  let H := actualBookProperOrderComponentHeight z m μ p
  let F := K z m p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let IF := 𝓘(ℝ,F)
  let IK := 𝓘(ℝ,Kq)
  dsimp only
  intro A B v hv
  let Γ := actualBookProperOrderComponentOrbitCurve z m hAct p (B.chart.symm v : N)
  let γ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q
    (B.chart.symm v)
  let U := Γ ⁻¹' A.chart.source
  let g := (B.chart : nativeScalarHeightLevel H q → Kq) ∘ γ
  let P := fun u : Kq ↦ (B.chart.symm u : N)
  have hΓ : ContMDiff IR IF ∞ Γ :=
    actualBookProperOrderComponentOrbitCurve_contMDiff z m hm hAct p (B.chart.symm v : N)
  have hU : IsOpen U := A.chart.open_source.preimage hΓ.continuous
  have hΓ0 : Γ 0 = (B.chart.symm v : N) :=
    actualBookProperOrderComponentOrbitCurve_zero z m hAct p (B.chart.symm v : N)
  have hγ0 : γ 0 = B.chart.symm v := Subtype.ext hΓ0
  have hU0 : (0:ℝ) ∈ U := by
    have h := B.chart.map_target hv
    rw [B.source_eq] at h
    change Γ 0 ∈ A.chart.source
    rw [hΓ0]
    exact h
  have hg0 : g 0 = v := by
    change B.chart (γ 0) = v
    rw [hγ0,B.chart.right_inv hv]
  have hSource (s : ℝ) (hs : s ∈ U) : γ s ∈ B.chart.source := by
    rw [B.source_eq]
    exact hs
  have hTarget (s : ℝ) (hs : s ∈ U) : g s ∈ B.chart.target := B.chart.map_source (hSource s hs)
  have hRead (s : ℝ) (hs : s ∈ U) : P (g s) = Γ s :=
    congrArg Subtype.val (B.chart.left_inv (hSource s hs))
  have hg : ContMDiffOn IR IK ∞ g U := by
    let pr : (ℝ × Kq) →L[ℝ] Kq := ContinuousLinearMap.snd ℝ ℝ Kq
    have hA : ContMDiffOn IR 𝓘(ℝ,ℝ × Kq) ∞ (A.chart ∘ Γ) U :=
      A.forward_smooth.comp hΓ.contMDiffOn (fun _ hs => hs)
    have hp : ContMDiff 𝓘(ℝ,ℝ × Kq) IK ∞ pr := pr.contDiff.contMDiff
    exact (hp.comp_contMDiffOn hA).congr (fun s _ => B.forward_readout (γ s))
  refine ⟨hU,hU0,hg0,hg,?_⟩
  intro t ht
  let J := nativeScalarHeightLevelSliceJet A B (g t)
  let X := actualBookProperOrderComponentGenerator z m hm hAct p (Γ t)
  let Dg : ℝ →L[ℝ] Kq := mfderiv IR IK g t
  let Y := Dg (1:ℝ)
  have hPJet : HasMFDerivAt IK IF P (g t) J :=
    (nativeScalarHeightLevelSlice_hasMFDerivAt A B (g t) (hTarget t ht)).mdifferentiableAt.hasMFDerivAt
  have hgJet : HasMFDerivAt IR IK g t Dg :=
    ((hg.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hEq : Γ =ᶠ[𝓝 t] P ∘ g := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact (hRead s hs).symm
  have hChain := ((hPJet.comp t hgJet).congr_of_eventuallyEq hEq).mfderiv
  have hVel := actualBookProperOrderComponentOrbitCurve_velocity
    z m hm hAct p (B.chart.symm v : N) t
  have hJY : J Y = X := (DFunLike.congr_fun hChain (1:ℝ)).symm.trans hVel
  obtain ⟨Y₀,hY₀,_,hUnique,hRad,_,_⟩ := actualBookProperOrderScalarSlicePairing_characteristic
    z m hm hAct μ p q Ω hμ hHam hΩ A B (g t) (hTarget t ht) (hND _) (hAlt _)
  have hXeq : X = actualBookProperOrderComponentGenerator z m hm hAct p (P (g t)) :=
    congrArg (actualBookProperOrderComponentGenerator z m hm hAct p) (hRead t ht).symm
  have hY : Y = Y₀ := hUnique Y (hJY.trans hXeq)
  refine ⟨hTarget t ht,hRead t ht,hJY,fun w hw => (hUnique w (hw.trans hXeq)).trans hY.symm,?_,?_⟩
  · change Y ≠ 0
    rw [hY]
    exact hY₀
  · change
      (actualBookProperOrderScalarSlicePairing z m hm hAct μ p q Ω A B (g t)).ker =
        Submodule.span ℝ {Y}
    rw [hY]
    exact hRad

#print axioms actualBookProperOrderScalarSliceClock_characteristic
end CannasHarness.Chapter28ActualBookProperOrderOrbitInScalarSlice
