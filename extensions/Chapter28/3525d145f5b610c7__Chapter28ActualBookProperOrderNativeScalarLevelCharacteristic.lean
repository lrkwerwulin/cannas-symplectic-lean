import CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelPairing
import CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity
import CannasHarness.Chapter28ActualBookProperOrderScalarSliceCharacteristic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelCharacteristic
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentGenerator
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLevelSliceJet
open CannasHarness.Chapter28NativeScalarRegularLevelModels
open CannasHarness.Chapter28NativeScalarRegularLevelFixedCharts
open CannasHarness.Chapter28NativeScalarFixedLevelInclusionJet
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookProperOrderScalarSliceCharacteristic
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelClock
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelPairing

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

/-- At every point of this same whole scalar level, the actual
intrinsic radical is the genuine positive-clock velocity line.
It is transported from the verified actual center slice via the
exact derivative of the fixed-model inclusion. -/
theorem actualBookProperOrderScalarLevelPairing_characteristic
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p)
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
    let i := cyclicStratumComponentInclusion p
    let d : Kq →L[ℝ] F := mfderiv 𝓘(ℝ,Kq) 𝓘(ℝ,F) j r
    let J : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE (i ∘ j) r
    let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
    let R := (actualBookProperOrderScalarLevelPairing z m hm hAct μ hμ Ω hHam hΩ hND p q r).ker
    Y ≠ 0 ∧ R = Submodule.span ℝ {Y} ∧ Module.finrank ℝ R = 1 ∧
      R.map d.toLinearMap = Submodule.span ℝ {actualBookProperOrderComponentGenerator z m hm hAct p (j r)} ∧
      R.map J.toLinearMap = Submodule.span ℝ
        {actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) (i (j r)) (actualBookIntegralLieEmbedding n z)} := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := (actualBookCircleProperOrderComponent_native z m hm hAct p).1
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let N := connectedComponent p
  let F := K z m p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let IF := 𝓘(ℝ,F)
  let IK := 𝓘(ℝ,Kq)
  let j := (Subtype.val : nativeScalarHeightLevel H q → N)
  let i := cyclicStratumComponentInclusion p
  let d : Kq →L[ℝ] F := mfderiv IK IF j r
  let J : Kq →L[ℝ] E := mfderiv IK IE (i ∘ j) r
  let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  let W := actualBookProperOrderScalarLevelPairing z m hm hAct μ hμ Ω hHam hΩ hND p q r
  let X := actualBookProperOrderComponentGenerator z m hm hAct p (j r)
  let Xp : E := actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) (i (j r)) (actualBookIntegralLieEmbedding n z)
  change Y ≠ 0 ∧ W.ker = Submodule.span ℝ {Y} ∧ Module.finrank ℝ W.ker = 1 ∧
    W.ker.map d.toLinearMap = Submodule.span ℝ {X} ∧ W.ker.map J.toLinearMap = Submodule.span ℝ {Xp}
  have hZero := actualBookProperOrderScalarLevelOrbit_zero z m hm hAct μ hμ Ω hHam hAlt p q r
  have hVel := actualBookProperOrderScalarLevelOrbit_velocity z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r 0
  dsimp only at hVel
  rw [hZero] at hVel
  have hdY : d Y = X := hVel.1
  have hYN : Y ≠ 0 := hVel.2.2.1
  have hJY : J Y = Xp := hVel.2.2.2
  let hH := actualBookProperOrderComponentHeight_contMDiff z m hm hAct μ hμ p
  let hR := actualBookProperOrderScalarLevel_regular z m hm hAct μ hμ Ω hHam hΩ hND p q
  let Kr := NativeScalarHeightKernel (E:=F) H (j r)
  let A := nativeScalarHeightFixedLevelAmbientChart (E:=F) H q hH hR r
  let B := nativeScalarHeightFixedLevelSlice (E:=F) H q hH hR r
  let e : Kq ≃L[ℝ] Kr := (nativeScalarHeightLevelKernelEquiv (E:=F) H q hR r).symm
  let L : Kr →L[ℝ] F := nativeScalarHeightLevelSliceJet A B 0
  let P : Kr →L[ℝ] Kr →L[ℝ] ℝ := actualBookProperOrderScalarSlicePairing z m hm hAct μ p (j r) Ω A B 0
  have hB0 : (0:Kr) ∈ B.chart.target := by
    have ht := B.chart.map_source B.center_mem
    rwa [B.center_zero] at ht
  have hPt : (B.chart.symm (0:Kr) : N) = j r := by
    have ht := congrArg Subtype.val (B.chart.left_inv B.center_mem)
    simpa only [B.center_zero] using ht
  have hd : d = L.comp e.toContinuousLinearMap := nativeScalarFixedLevelInclusion_mfderiv H q hH hR r
  have hdE (u : Kq) : d u = L (e u) := congrArg (fun C : Kq →L[ℝ] F => C u) hd
  have hPull (u v : Kq) : W u v = P (e u) (e v) := by
    let ωC := actualBookProperOrderComponentPairing z m hm hAct Ω p
    change ωC (j r) (d u) (d v) = ωC (B.chart.symm (0:Kr) : N) (L (e u)) (L (e v))
    rw [hPt,hdE u,hdE v]
  obtain ⟨Y₀,_,_,hU,hK,_,_⟩ := actualBookProperOrderScalarSlicePairing_characteristic
    z m hm hAct μ p (j r) Ω hμ hHam hΩ A B (0:Kr) hB0 (hND _) (hAlt _)
  have hXe : L (e Y) = actualBookProperOrderComponentGenerator z m hm hAct p (B.chart.symm (0:Kr) : N) := by
    rw [hPt]
    exact (hdE Y).symm.trans hdY
  have hEY : e Y = Y₀ := hU (e Y) hXe
  have hKr : P.ker = Submodule.span ℝ {Y₀} := hK
  have hMem (u : Kq) : u ∈ W.ker ↔ e u ∈ P.ker := by
    change W u = 0 ↔ P (e u) = 0
    constructor
    · intro hu
      apply ContinuousLinearMap.ext
      intro w
      obtain ⟨v,rfl⟩ := e.surjective w
      exact (hPull u v).symm.trans (congrArg (fun C : Kq →L[ℝ] ℝ => C v) hu)
    · intro hu
      apply ContinuousLinearMap.ext
      intro v
      exact (hPull u v).trans (congrArg (fun C : Kr →L[ℝ] ℝ => C (e v)) hu)
  have hRad : W.ker = Submodule.span ℝ {Y} := by
    ext u
    rw [hMem u,hKr]
    simp only [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨a,e.injective ?_⟩
      rw [map_smul,hEY,ha]
    · rintro ⟨a,ha⟩
      refine ⟨a,?_⟩
      have ha' := congrArg e ha
      rw [map_smul,hEY] at ha'
      exact ha'
  refine ⟨hYN,hRad,?_,?_,?_⟩
  · rw [hRad]
    exact finrank_span_singleton hYN
  · rw [hRad,Submodule.map_span,Set.image_singleton]
    change Submodule.span ℝ {d Y} = _
    rw [hdY]
  · rw [hRad,Submodule.map_span,Set.image_singleton]
    change Submodule.span ℝ {J Y} = _
    rw [hJY]

#print axioms actualBookProperOrderScalarLevelPairing_characteristic
end CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelCharacteristic
