import CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
import CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevel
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

/-- The literal scalar level at this actual point of the already
constructed connected component, with inherited topology. -/
abbrev ActualBookProperOrderComponentHeightLevel (z : Fin n → ℤ) (m : ℕ)
    (μ : M → V) (p : S z m) (q : connectedComponent p) : Set (connectedComponent p) :=
  nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q

/-- The verified Hamiltonian regularity supplies the native actual
submersion chart for the original scalar height, together with
its true zero slice in that same connected component. -/
theorem exists_actualBookProperOrderComponentHeightLocalLevel (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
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
    ∃ (A : NativeScalarHeightLocalChart (E:=K z m p) H q) (B : NativeScalarHeightLevelSlice A),
      ContMDiffOn 𝓘(ℝ,NativeScalarHeightKernel (E:=K z m p) H q) 𝓘(ℝ,K z m p) ∞
        (fun v ↦ (B.chart.symm v : connectedComponent p)) B.chart.target := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := (actualBookCircleProperOrderComponent_native z m hm hAct p).1
  letI : CompleteSpace (K z m p) := FiniteDimensional.complete ℝ (K z m p)
  let H := actualBookProperOrderComponentHeight z m μ p
  have hH : ContMDiff 𝓘(ℝ,K z m p) IR ∞ H :=
    actualBookProperOrderComponentHeight_contMDiff z m hm hAct μ hμ p
  have hReg : Surjective (nativeScalarHeightJet (E:=K z m p) H q) :=
    (actualBookProperOrderComponentHeight_regular z m hm hAct μ hμ Ω hHam hΩ p q hND).2
  obtain ⟨A⟩ := exists_nativeScalarHeightLocalChart H hH q hReg
  obtain ⟨B⟩ := exists_nativeScalarHeightLevelSlice A
  exact ⟨A,B,nativeScalarHeightLevelSlice_parameter_contMDiffOn A B⟩

#print axioms exists_actualBookProperOrderComponentHeightLocalLevel
end CannasHarness.Chapter28ActualBookProperOrderComponentLocalLevel
