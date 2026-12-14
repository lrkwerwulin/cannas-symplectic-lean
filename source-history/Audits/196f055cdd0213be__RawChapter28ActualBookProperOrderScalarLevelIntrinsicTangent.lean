import CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhysicalTangent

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
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookRationalPhaseJetRigidity
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28NativeCyclicWeightedAverage
open CannasHarness.Chapter28NativeCyclicFixedProjection
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelIntrinsicTangent
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelPhysicalTangent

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

/-- Membership in the actual global order-two level inclusion's
tangent image is precisely the original scalar derivative equation
in the same component, at each literal level point. -/
theorem raw_actual_book_order_two_intrinsic_scalar_level_tangent (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z 2) (q : connectedComponent p) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    let N := connectedComponent p
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let F := K z 2 p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    let j := (Subtype.val : nativeScalarHeightLevel H q → N)
    ∀ r : nativeScalarHeightLevel H q, ∀ u : F,
      (∃ v : Kq, (mfderiv 𝓘(ℝ,Kq) 𝓘(ℝ,F) j r) v = u) ↔ (mfderiv 𝓘(ℝ,F) IR H (j r)) u = 0 := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  let N := connectedComponent p
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let F := K z 2 p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let j := (Subtype.val : nativeScalarHeightLevel H q → N)
  dsimp only
  intro r u
  obtain ⟨_,_,_,hR⟩ := actualBookProperOrderScalarLevel_i_hasMFDerivAt_and_range z 2 hm
    hAct μ hμ Ω hHam hΩ hND p q r
  change u ∈ (show Kq →L[ℝ] F from mfderiv 𝓘(ℝ,Kq) 𝓘(ℝ,F) j r).toLinearMap.range ↔ _
  rw [hR]
  rfl

/-- The physical tangent image has both genuine linear equations:
fixing by the derivative of the actual half-turn and vanishing
of the literal original scalar moment differential. -/
theorem raw_actual_book_order_two_physical_level_tangent_eqs (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z 2) (q : connectedComponent p) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
    let N := connectedComponent p
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let F := K z 2 p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    let j := (Subtype.val : nativeScalarHeightLevel H q → N)
    let i := cyclicStratumComponentInclusion p
    ∀ r : nativeScalarHeightLevel H q, ∀ u : E,
      (∃ v : Kq, (mfderiv 𝓘(ℝ,Kq) IE (i ∘ j) r) v = u) ↔
        nativeCyclicJet (E:=E) (actualBookRationalOrbitMap z 1 2) (i (j r)) u = u ∧
        (mfderiv IE IR (actualBookScalarMomentAlong μ z) (i (j r))) u = 0 := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z 2 hm hAct μ hμ Ω hHam hΩ hND p q
  let N := connectedComponent p
  let H := actualBookProperOrderComponentHeight z 2 μ p
  let F := K z 2 p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let j := (Subtype.val : nativeScalarHeightLevel H q → N)
  let i := cyclicStratumComponentInclusion p
  dsimp only
  intro r u
  have hR := (actualBookProperOrderScalarLevel_physical_tangent z 2 hm hAct μ hμ Ω hHam hΩ hND p q r).2.2
  change u ∈ (show Kq →L[ℝ] E from mfderiv 𝓘(ℝ,Kq) IE (i ∘ j) r).toLinearMap.range ↔ _
  rw [hR]
  exact and_congr (mem_nativeCyclicFixedSubspace _ u) Iff.rfl

#print axioms raw_actual_book_order_two_intrinsic_scalar_level_tangent
#print axioms raw_actual_book_order_two_physical_level_tangent_eqs
