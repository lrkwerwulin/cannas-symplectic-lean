import CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelCharacteristic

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
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelPairing
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelCharacteristic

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

/-- The actual order-two characteristic at an arbitrary clock point
is precisely the image of the same actual intrinsic time derivative. -/
theorem raw_actual_book_order_two_intrinsic_radical_is_clock_image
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
    (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q)  (t : ℝ) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
    let γ := actualBookProperOrderComponentOrbitInHeightLevel z 2 hm hAct μ hμ Ω hHam hAlt p q r
    let R := (actualBookProperOrderScalarLevelPairing z 2 hm hAct μ hμ Ω hHam hΩ hND p q (γ t)).ker
    R = (show ℝ →L[ℝ] Kq from mfderiv IR 𝓘(ℝ,Kq) γ t).toLinearMap.range := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
  let γ := actualBookProperOrderComponentOrbitInHeightLevel z 2 hm hAct μ hμ Ω hHam hAlt p q r
  let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q (γ t)
  let d : ℝ →L[ℝ] Kq := mfderiv IR 𝓘(ℝ,Kq) γ t
  let P := actualBookProperOrderScalarLevelPairing z 2 hm hAct μ hμ Ω hHam hΩ hND p q (γ t)
  change P.ker = d.toLinearMap.range
  have hR : P.ker = Submodule.span ℝ {Y} :=
    (actualBookProperOrderScalarLevelPairing_characteristic z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q (γ t)).2.1
  have hD : d = ContinuousLinearMap.toSpanSingleton ℝ Y :=
    (actualBookProperOrderScalarLevelOrbit_hasMFDerivAt z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r t).mfderiv
  have hS : (ContinuousLinearMap.toSpanSingleton ℝ Y).toLinearMap.range = Submodule.span ℝ {Y} :=
    LinearMap.range_toSpanSingleton Y
  exact hR.trans (hS.symm.trans (congrArg (fun A : ℝ →L[ℝ] Kq => A.toLinearMap.range) hD.symm))

/-- On the original order-two level, being annihilated by the original
ambient pairing against every actual physical tangent vector is precisely
being a real multiple of the actual intrinsic positive clock. -/
theorem raw_actual_book_order_two_ambient_pairing_characteristic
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
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
    let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
    let i := cyclicStratumComponentInclusion p
    let J : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE (i ∘ j) r
    let γ := actualBookProperOrderComponentOrbitInHeightLevel z 2 hm hAct μ hμ Ω hHam hAlt p q r
    ∀ v : Kq, (∀ w : Kq, Ω (i (j r)) (J v) (J w) = 0) ↔
      ∃ a : ℝ, a • ((show ℝ →L[ℝ] Kq from mfderiv IR 𝓘(ℝ,Kq) γ 0) 1) = v := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let Kq := NativeScalarHeightKernel (E:=K z 2 p) H q
  let j := (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p)
  let i := cyclicStratumComponentInclusion p
  let J : Kq →L[ℝ] E := mfderiv 𝓘(ℝ,Kq) IE (i ∘ j) r
  let Y := actualBookProperOrderScalarLevelGenerator z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
  let P := actualBookProperOrderScalarLevelPairing z 2 hm hAct μ hμ Ω hHam hΩ hND p q r
  change ∀ v : Kq, (∀ w : Kq, Ω (i (j r)) (J v) (J w) = 0) ↔ ∃ a : ℝ, a • Y = v
  intro v
  have hR : P.ker = Submodule.span ℝ {Y} :=
    (actualBookProperOrderScalarLevelPairing_characteristic z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q r).2.1
  have hP (w : Kq) : P v w = Ω (i (j r)) (J v) (J w) :=
    actualBookProperOrderScalarLevelPairing_apply z 2 hm hAct μ hμ Ω hHam hΩ hND p q r v w
  have hM : (∀ w : Kq, Ω (i (j r)) (J v) (J w) = 0) ↔ v ∈ P.ker := by
    change (∀ w : Kq, Ω (i (j r)) (J v) (J w) = 0) ↔ P v = 0
    constructor
    · intro hh
      apply ContinuousLinearMap.ext
      intro w
      exact (hP w).trans (hh w)
    · intro hh w
      exact (hP w).symm.trans (congrArg (fun A : Kq →L[ℝ] ℝ => A w) hh)
  rw [hM,hR]
  exact Submodule.mem_span_singleton

#print axioms raw_actual_book_order_two_intrinsic_radical_is_clock_image
#print axioms raw_actual_book_order_two_ambient_pairing_characteristic
