import CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity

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
open CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelClock
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity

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

/-- In the actual order-two level atlas the real orbit is an immersion
at every time; the derivative statement is not global injectivity of
the real clock, which has the original period returns. -/
theorem raw_actual_book_order_two_native_level_clock_immersed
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
    let Kq := NativeScalarHeightKernel (E:=K z 2 p) (actualBookProperOrderComponentHeight z 2 μ p) q
    let γ := actualBookProperOrderComponentOrbitInHeightLevel z 2 hm hAct μ hμ Ω hHam hAlt p q r
    ContMDiff IR 𝓘(ℝ,Kq) ∞ γ ∧
      ∀ t : ℝ, Injective (show ℝ →L[ℝ] Kq from mfderiv IR 𝓘(ℝ,Kq) γ t) := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  let Kq := NativeScalarHeightKernel (E:=K z 2 p) (actualBookProperOrderComponentHeight z 2 μ p) q
  let IK := 𝓘(ℝ,Kq)
  let γ := actualBookProperOrderComponentOrbitInHeightLevel z 2 hm hAct μ hμ Ω hHam hAlt p q r
  refine ⟨actualBookProperOrderScalarLevelOrbit_contMDiff z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r,?_⟩
  intro t
  have hJ := (actualBookProperOrderScalarLevelOrbit_hasMFDerivAt z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r t).mfderiv
  have hY := (actualBookProperOrderScalarLevelOrbit_velocity z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r t).2.2.1
  change Injective (show ℝ →L[ℝ] Kq from mfderiv IR IK γ t)
  rw [hJ]
  exact smul_left_injective ℝ hY

/-- Read the physically pushed positive tangent at every real time,
including nonzero times, directly from the original unscaled torus jet. -/
theorem raw_actual_book_order_two_native_clock_physical_positive_unit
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
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q) (t : ℝ) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    let Kq := NativeScalarHeightKernel (E:=K z 2 p) (actualBookProperOrderComponentHeight z 2 μ p) q
    let j := (Subtype.val : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q → connectedComponent p)
    let i := cyclicStratumComponentInclusion p
    let γ := actualBookProperOrderComponentOrbitInHeightLevel z 2 hm hAct μ hμ Ω hHam hAlt p q r
    let x := γ t
    let J : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE (i ∘ j) x
    J ((show ℝ →L[ℝ] Kq from mfderiv IR 𝓘(ℝ,Kq) γ t) 1) =
      actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) (i (j x)) (actualBookIntegralLieEmbedding n z) := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
  let γ := actualBookProperOrderComponentOrbitInHeightLevel z 2 hm hAct μ hμ Ω hHam hAlt p q r
  let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q (γ t)
  let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
  let i := cyclicStratumComponentInclusion p
  let J : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE (i ∘ j) (γ t)
  let d : ℝ →L[ℝ] Kq := mfderiv IR 𝓘(ℝ,Kq) γ t
  have hJ : d = ContinuousLinearMap.toSpanSingleton ℝ Y :=
    (actualBookProperOrderScalarLevelOrbit_hasMFDerivAt z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r t).mfderiv
  have hv : d 1 = Y := (congrArg (fun A : ℝ →L[ℝ] Kq => A 1) hJ).trans
    (ContinuousLinearMap.toSpanSingleton_apply_one ℝ Y)
  change J (d 1) = _
  exact (congrArg J hv).trans
    (actualBookProperOrderScalarLevelOrbit_velocity z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r t).2.2.2

#print axioms raw_actual_book_order_two_native_level_clock_immersed
#print axioms raw_actual_book_order_two_native_clock_physical_positive_unit
