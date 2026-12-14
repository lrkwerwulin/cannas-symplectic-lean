import CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevel
import CannasHarness.Chapter28NativeScalarHeightLevelSliceJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevelTangent
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice

open CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevel
open CannasHarness.Chapter28NativeScalarHeightLevelSliceJet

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

/-- In the unchanged actual proper-order component, the literal scalar level
admits a native open kernel chart whose original inverse slice parametrization
has at every point the proved exact derivative factor, injectivity, and image
in the true current scalar-moment kernel. -/
theorem exists_actualBookProperOrderComponentHeightLocalLevel_tangent
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (v : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) v =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) v)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (p : S z m) (q : connectedComponent p)
    (hND : ∀ u, (∀ v, Ω ((q:S z m):M) u v = 0) → u = 0) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let H := actualBookProperOrderComponentHeight z m μ p
    let N := connectedComponent p
    let F := K z m p
    let Kq := NativeScalarHeightKernel (E:=F) H q
    ∃ (A : NativeScalarHeightLocalChart (E:=F) H q) (B : NativeScalarHeightLevelSlice A),
      ContMDiffOn 𝓘(ℝ,Kq) 𝓘(ℝ,F) ∞ (fun v ↦ (B.chart.symm v : N)) B.chart.target ∧
      ∀ v ∈ B.chart.target,
        let Q := NativeScalarHeightKernel (E:=F) H (B.chart.symm v : N)
        let J : Kq →L[ℝ] F := mfderiv 𝓘(ℝ,Kq) 𝓘(ℝ,F) (fun u ↦ (B.chart.symm u : N)) v
        Injective J ∧ J.toLinearMap.range = Q ∧
        ∃ e : Kq ≃L[ℝ] Q, HasMFDerivAt 𝓘(ℝ,Kq) 𝓘(ℝ,F)
          (fun u ↦ (B.chart.symm u : N)) v (Q.subtypeL.comp e.toContinuousLinearMap) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let H := actualBookProperOrderComponentHeight z m μ p
  obtain ⟨A,B,hB⟩ := exists_actualBookProperOrderComponentHeightLocalLevel z m hm
    hAct μ hμ Ω hHam hΩ p q hND
  refine ⟨A,B,hB,?_⟩
  intro v hv
  obtain ⟨hInj,hRan⟩ := nativeScalarHeightLevelSlice_jet_injective_range A B v hv
  obtain ⟨F,hF⟩ := nativeScalarHeightLevelSlice_jet_exact_factor A B v hv
  have hD := nativeScalarHeightLevelSlice_hasMFDerivAt A B v hv
  have hD' := hD.mdifferentiableAt.hasMFDerivAt
  change HasMFDerivAt _ _ _ _ (nativeScalarHeightLevelSliceJet A B v) at hD'
  rw [hF] at hD'
  exact ⟨hInj,hRan,F,hD'⟩

#print axioms exists_actualBookProperOrderComponentHeightLocalLevel_tangent
end CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevelTangent
