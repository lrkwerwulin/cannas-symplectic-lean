import CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
import CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelClock
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentOrbitCurve
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderTranslatedClock
open CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarRegularLevelModels
open CannasHarness.Chapter28NativeScalarRegularLevelFixedCharts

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

/-- Recenter the literal level-valued clock, within the same original
level subtype and the same connected proper-order component. -/
theorem actualBookProperOrderScalarLevelOrbit_add
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) (s t : ℝ) :
    let γ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q
    γ r (s+t) = γ (γ r t) s :=
  Subtype.ext (actualBookProperOrderComponentOrbitCurve_add z m hAct p r.1 s t)

theorem actualBookProperOrderScalarLevelOrbit_zero
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q r 0 = r :=
  Subtype.ext (actualBookProperOrderComponentOrbitCurve_zero z m hAct p r.1)

/-- The actual all-real orbit is smooth into the entire installed
scalar level, not only into the component or a single local slice.
At each real time use the actual preferred level chart there. -/
theorem actualBookProperOrderScalarLevelOrbit_contMDiff
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p) (r : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    let Kq := NativeScalarHeightKernel (E:=K z m p) (actualBookProperOrderComponentHeight z m μ p) q
    ContMDiff IR 𝓘(ℝ,Kq) ∞ (actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q r) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := (actualBookCircleProperOrderComponent_native z m hm hAct p).1
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).1
  let H := actualBookProperOrderComponentHeight z m μ p
  let N := connectedComponent p
  let γ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q
  let F := K z m p
  let IF := 𝓘(ℝ,F)
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let IK := 𝓘(ℝ,Kq)
  let hH := actualBookProperOrderComponentHeight_contMDiff z m hm hAct μ hμ p
  let hR := actualBookProperOrderScalarLevel_regular z m hm hAct μ hμ Ω hHam hΩ hND p q
  let Γ := actualBookProperOrderComponentOrbitCurve z m hAct p r.1
  have hΓ : ContMDiff IR IF ∞ Γ :=
    actualBookProperOrderComponentOrbitCurve_contMDiff z m hm hAct p r.1
  have hγ : Continuous (γ r) := hΓ.continuous.subtype_mk (fun t => (γ r t).property)
  change ContMDiff IR IK ∞ (γ r)
  intro t
  let x := γ r t
  let Kx := NativeScalarHeightKernel (E:=F) H (x:N)
  let c := nativeScalarHeightFixedLevelChart (E:=F) H q hH hR x
  let A := nativeScalarHeightFixedLevelAmbientChart (E:=F) H q hH hR x
  let B := nativeScalarHeightLevelKernelEquiv (E:=F) H q hR x
  let P : (ℝ × Kx) →L[ℝ] Kx := ContinuousLinearMap.snd ℝ ℝ Kx
  have hA : ContMDiffAt IF 𝓘(ℝ,ℝ × Kx) ∞ A.chart (Γ t) :=
    A.forward_smooth.contMDiffAt (A.chart.open_source.mem_nhds A.center_mem)
  have hP : ContMDiff 𝓘(ℝ,ℝ × Kx) 𝓘(ℝ,Kx) ∞ P := P.contDiff.contMDiff
  have hB : ContMDiff 𝓘(ℝ,Kx) IK ∞ B := B.contDiff.contMDiff
  apply contMDiffAt_iff_target.mpr
  refine ⟨hγ.continuousAt,?_⟩
  change ContMDiffAt IR IK ∞ (c ∘ γ r) t
  have hEq : (c ∘ γ r) = B ∘ (P ∘ (A.chart ∘ Γ)) :=
    funext fun s => nativeScalarHeightFixedLevelChart_forward (E:=F) H q hH hR x (γ r s)
  rw [hEq]
  exact hB.contMDiffAt.comp t (hP.contMDiffAt.comp t (hA.comp t (hΓ t)))

#print axioms actualBookProperOrderScalarLevelOrbit_add
#print axioms actualBookProperOrderScalarLevelOrbit_zero
#print axioms actualBookProperOrderScalarLevelOrbit_contMDiff
end CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelClock
