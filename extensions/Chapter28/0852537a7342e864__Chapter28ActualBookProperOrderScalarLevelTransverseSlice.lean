import CannasHarness.Chapter28NativeClockLocalProduct
import CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircleNative
import CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelTransverseSlice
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
open CannasHarness.Chapter28NativeScalarRegularLevelFixedCharts
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelClock
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelVelocity
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
open CannasHarness.Chapter28NativeClockActualTransverseJet
open CannasHarness.Chapter28NativeClockLocalProduct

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

/-- At every actual point of the original fixed native level construct
a genuine transverse disk and its open local clock product chart.
It reads the original reciprocal phase at the literal real time
throughout a true source shorter than a full period. -/
theorem exists_actualBookProperOrderScalarLevelTransverseSlice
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
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
    let Y := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r
    let τ : ℝ := 1/(m:ℝ)
    ∃ A : NativeClockLocalProduct Γ r Y, 2 * A.radius < τ ∧
      (∀ w ∈ Metric.ball (0:A.functional.ker) A.radius,
         (chartAt Kq r) (nativeClockTransverseSlice r A.functional w) = (w:Kq)) ∧
      ∀ x ∈ A.chart.source,
        A.chart x = (x.1 : AddCircle τ) +ᵥ nativeClockTransverseSlice r A.functional x.2 := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := (actualBookCircleProperOrderComponent_native z m hm hAct p).1
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).1
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let F := K z m p
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let IK := 𝓘(ℝ,Kq)
  let Γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Yf := actualBookProperOrderScalarLevelGenerator z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q
  let Y := Yf r
  let τ : ℝ := 1/(m:ℝ)
  let γ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q
  have hΓ : ContMDiff (ModelWithCorners.prod IR IK) IK ∞ Γ :=
    (actualBookProperOrderScalarLevelRealAddAction_contMDiffVAdd z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q).contMDiff_vadd
  have h0 (x : L) : Γ (0,x) = x := zero_vadd ℝ x
  have hγ0 : γ r 0 = r := actualBookProperOrderScalarLevelOrbit_zero z m hm hAct μ hμ Ω hHam hAlt p q r
  have hY : HasMFDerivAt IR IK (fun t : ℝ ↦ Γ (t,r)) 0 (ContinuousLinearMap.toSpanSingleton ℝ Y) := by
    have h : HasMFDerivAt IR IK (γ r) 0 (ContinuousLinearMap.toSpanSingleton ℝ (Yf (γ r 0))) :=
      actualBookProperOrderScalarLevelOrbit_hasMFDerivAt z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r 0
    rw [hγ0] at h
    exact h
  have hY₀ : Yf (γ r 0) ≠ 0 :=
    (actualBookProperOrderScalarLevelOrbit_velocity z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q r 0).2.2.1
  have hYN : Y ≠ 0 := by
    rwa [hγ0] at hY₀
  have hτ : 0<τ := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  obtain ⟨A,hA⟩ := exists_nativeClockLocalProduct Γ hΓ h0 r Y hYN hY (τ/2) (half_pos hτ)
  refine ⟨A,by linarith,?_,?_⟩
  · intro w hw
    let c := chartAt Kq r
    let hH := actualBookProperOrderComponentHeight_contMDiff z m hm hAct μ hμ p
    let hR := actualBookProperOrderScalarLevel_regular z m hm hAct μ hμ Ω hHam hΩ hND p q
    have hc0 : c r = 0 := (nativeScalarHeightFixedLevelChart_center (E:=F) H q hH hR r).2
    have hw' : c r + (w:Kq) ∈ c.target := A.slice_in_chart hw
    change c (c.symm (c r + (w:Kq))) = (w:Kq)
    rw [c.right_inv hw',hc0,zero_add]
  · intro x hx
    have h := A.readout x hx
    change A.chart x = x.1 +ᵥ nativeClockTransverseSlice r A.functional x.2 at h
    exact h.trans (actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe
      z m hm hAct μ hμ Ω hHam hAlt p q x.1 (nativeClockTransverseSlice r A.functional x.2)).symm

#print axioms exists_actualBookProperOrderScalarLevelTransverseSlice
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelTransverseSlice
