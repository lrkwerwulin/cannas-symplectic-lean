import CannasHarness.Chapter28NativeScalarRegularLevelManifold
import CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarRegularLevelModels
open CannasHarness.Chapter28NativeScalarRegularLevelFixedCharts
open CannasHarness.Chapter28NativeScalarRegularLevelManifold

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

/-- Every point of this exact original scalar level has surjective
native scalar derivative, from the signed original Hamiltonian input. -/
theorem actualBookProperOrderScalarLevel_regular
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    NativeScalarHeightRegularOnLevel (E:=K z m p) (actualBookProperOrderComponentHeight z m μ p) q := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  intro x
  exact (actualBookProperOrderComponentHeight_regular z m hm hAct μ hμ Ω hHam hΩ p
    (x:connectedComponent p) (hND _)).2

/-- Actual fixed-model atlas on the whole literal scalar level within
the same original proper-order component, not on a replacement fiber. -/
@[reducible] def actualBookProperOrderScalarLevelChartedSpace
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let H := actualBookProperOrderComponentHeight z m μ p
    ChartedSpace (NativeScalarHeightKernel (E:=K z m p) H q) (nativeScalarHeightLevel H q) :=
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := (actualBookCircleProperOrderComponent_native z m hm hAct p).1
  nativeScalarHeightFixedLevelChartedSpace (actualBookProperOrderComponentHeight z m μ p) q
    (actualBookProperOrderComponentHeight_contMDiff z m hm hAct μ hμ p)
    (actualBookProperOrderScalarLevel_regular z m hm hAct μ hμ Ω hHam hΩ hND p q)

/-- On the literal original level with the actual fixed-kernel atlas,
both the original component inclusion and physical inclusion into the
original ambient manifold are native C∞. -/
theorem actualBookProperOrderScalarLevel_native
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    IsManifold 𝓘(ℝ,Kq) ∞ (nativeScalarHeightLevel H q) ∧
      ContMDiff 𝓘(ℝ,Kq) 𝓘(ℝ,F) ∞ (Subtype.val : nativeScalarHeightLevel H q → connectedComponent p) ∧
      ContMDiff 𝓘(ℝ,Kq) IE ∞ (fun x : nativeScalarHeightLevel H q =>
        cyclicStratumComponentInclusion p (x:connectedComponent p)) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := (actualBookCircleProperOrderComponent_native z m hm hAct p).1
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  let hH := actualBookProperOrderComponentHeight_contMDiff z m hm hAct μ hμ p
  let hR := actualBookProperOrderScalarLevel_regular z m hm hAct μ hμ Ω hHam hΩ hND p q
  let H := actualBookProperOrderComponentHeight z m μ p
  have hM := nativeScalarHeightFixedLevel_isManifold H q hH hR
  have hi := nativeScalarHeightFixedLevel_inclusion_contMDiff H q hH hR
  exact ⟨hM,hi,(actualBookCircleProperOrderComponent_native z m hm hAct p).2.comp hi⟩

#print axioms actualBookProperOrderScalarLevel_regular
#print axioms actualBookProperOrderScalarLevelChartedSpace
#print axioms actualBookProperOrderScalarLevel_native
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
