import CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitNativeProjection
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitProjectionKernel
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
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
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircleNative
open CannasHarness.Chapter28NativeClockActualTransverseJet
open CannasHarness.Chapter28NativeClockLocalProduct
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelTransverseSlice
open CannasHarness.Chapter28NativeClockShortPeriodWindow
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology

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

open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedProduct
open CannasHarness.Chapter28NativeClockSaturatedDiffeomorph

open CannasHarness.Chapter28CompactClockSaturatedOverlap
open CannasHarness.Chapter28NativeClockSaturatedOverlap

open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedDiffeomorph
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ClockOrbitQuotientChart

open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChart
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelSaturatedOverlap

open CannasHarness.Chapter28ClockOrbitCommonModel
open CannasHarness.Chapter28ClockOrbitNativeAtlas

open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChartedSpace
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChartTransition
open CannasHarness.Chapter28ClockOrbitCommonChart

open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitIsManifold
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitChartedSpace
open CannasHarness.Chapter28ClockOrbitNativeProjection
open CannasHarness.Chapter28ClockOrbitNativeSection

open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelClock
open CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitNativeProjection

/-- The actual quotient derivative kills the literal nonzero
original real clock jet. The actual split and the rank-one
transverse-model calculation rule out any further kernel. -/
theorem actualBookProperOrderScalarLevelOrbitProjection_kernel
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
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let L := nativeScalarHeightLevel H q
    let τ : ℝ := 1/(m:ℝ)
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    let P := ClockOrbitCommonModel Kq
    let Q := ClockOrbitQuotient (AddCircle τ) L
    let π : L → Q := clockOrbitProjection (AddCircle τ)
    let IK := 𝓘(ℝ,Kq)
    let IP := 𝓘(ℝ,P)
    letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    let dπ : Kq →L[ℝ] P := mfderiv IK IP π r
    let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
    dπ.ker = Submodule.span ℝ {Y r} := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).1
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let τ : ℝ := 1/(m:ℝ)
  let Kq := NativeScalarHeightKernel (E:=K z m p) H q
  let P := ClockOrbitCommonModel Kq
  let Q := ClockOrbitQuotient (AddCircle τ) L
  let π : L → Q := clockOrbitProjection (AddCircle τ)
  let IK := 𝓘(ℝ,Kq)
  let IP := 𝓘(ℝ,P)
  letI := actualBookProperOrderScalarLevelOrbitChartedSpace z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let dπ : Kq →L[ℝ] P := mfderiv IK IP π r
  let γ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q r
  have hγ0 : γ 0 = r := actualBookProperOrderScalarLevelOrbit_zero z m hm hAct μ hμ Ω hHam hAlt p q r
  have hγ : HasMFDerivAt IR IK γ 0 (ContinuousLinearMap.toSpanSingleton ℝ (Y r)) := by
    have h : HasMFDerivAt IR IK γ 0 (ContinuousLinearMap.toSpanSingleton ℝ (Y (γ 0))) :=
      actualBookProperOrderScalarLevelOrbit_hasMFDerivAt z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r 0
    rw [hγ0] at h
    exact h
  have hYn₀ : Y (γ 0) ≠ 0 :=
    (actualBookProperOrderScalarLevelOrbit_velocity z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r 0).2.2.1
  have hYn : Y r ≠ 0 := by rwa [hγ0] at hYn₀
  obtain ⟨hP,hSplit⟩ := actualBookProperOrderScalarLevelOrbitNativeProjection
    z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  have hDπ : HasMFDerivAt IK IP π (γ 0) dπ := by
    rw [hγ0]
    exact (hP.mdifferentiableAt (by simp)).hasMFDerivAt
  have hEq : π ∘ γ = fun _ : ℝ => π r := by
    funext t
    change π (t +ᵥ r) = π r
    have h : (t:AddCircle τ) +ᵥ r = t +ᵥ r :=
      actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe z m hm hAct μ hμ Ω hHam hAlt p q t r
    exact (congrArg π h).symm.trans (clockOrbitProjection_vadd (t:AddCircle τ) r)
  have hz : mfderiv IR IP (π ∘ γ) 0 = 0 := by rw [hEq,mfderiv_const]
  have hD : dπ.comp (ContinuousLinearMap.toSpanSingleton ℝ (Y r)) = 0 :=
    (hDπ.comp (0:ℝ) hγ).mfderiv.symm.trans hz
  have hDY : dπ (Y r) = 0 := by
    have h := congrArg (fun A : ℝ →L[ℝ] P => A 1) hD
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply_one,
      zero_apply] using h
  obtain ⟨s,_,_,_,hs⟩ := hSplit r
  have hSurj : Surjective dπ := fun w =>
    ⟨(mfderiv IP IK s (π r)) w,congrArg (fun A : P →L[ℝ] P => A w) hs⟩
  have hRange : dπ.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  have hRN := dπ.toLinearMap.finrank_range_add_finrank_ker
  rw [hRange,finrank_top] at hRN
  have hDim : Module.finrank ℝ P = Module.finrank ℝ Kq - 1 := Module.finrank_fin_fun (R:=ℝ)
  let F := actualBookProperOrderScalarLevelOrbitAtlasData z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let a := (F (π r)).short
  have hNorm : 1 + Module.finrank ℝ a.functional.ker = Module.finrank ℝ Kq :=
    clockOrbitFunctional_ker_finrank_add_one a.functional (Y (F (π r)).base) a.normalized
  have hKpos : 0 < Module.finrank ℝ Kq := by
    rw [←hNorm]
    omega
  have hRN' : Module.finrank ℝ P + Module.finrank ℝ dπ.ker = Module.finrank ℝ Kq := hRN
  have hKer : Module.finrank ℝ dπ.ker = 1 := by
    rw [hDim] at hRN'
    omega
  have hSpan : Module.finrank ℝ (Submodule.span ℝ {Y r}) = 1 := finrank_span_singleton hYn
  have hLe : Submodule.span ℝ {Y r} ≤ dπ.ker := by
    apply Submodule.span_le.mpr
    intro w hw
    have he : w = Y r := Set.mem_singleton_iff.mp hw
    have hW : dπ w = 0 := he.symm ▸ hDY
    exact LinearMap.mem_ker.mpr hW
  exact (Submodule.eq_of_le_of_finrank_le hLe (hKer.trans hSpan.symm).le).symm

#print axioms actualBookProperOrderScalarLevelOrbitProjection_kernel
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelOrbitProjectionKernel
