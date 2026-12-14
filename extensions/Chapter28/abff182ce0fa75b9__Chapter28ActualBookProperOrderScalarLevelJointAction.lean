import CannasHarness.Chapter28ActualBookProperOrderComponentJointClock
import CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelClock
import Mathlib.Geometry.Manifold.Algebra.SMul

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2750000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentJointClock
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelManifold
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarRegularLevelModels
open CannasHarness.Chapter28NativeScalarRegularLevelFixedCharts
open CannasHarness.Chapter28ActualBookProperOrderNativeScalarLevelClock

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

/-- The native level's actual additive real action is the exact original
height-preserving clock, for both varying time and varying initial point.
Its group law is the checked original in-level recentering identity. -/
@[reducible] def actualBookProperOrderScalarLevelRealAddAction
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) :
    AddAction ℝ (nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q) where
  vadd t r := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q r t
  zero_vadd := actualBookProperOrderScalarLevelOrbit_zero z m hm hAct μ hμ Ω hHam hAlt p q
  add_vadd s t r := actualBookProperOrderScalarLevelOrbit_add z m hm hAct μ hμ Ω hHam hAlt p q r s t

/-- Its physical projection is exactly the original real clock at
the original physical starting point, not a replacement action. -/
theorem actualBookProperOrderScalarLevelRealAddAction_physical
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let i := fun r : nativeScalarHeightLevel H q ↦ (((r:connectedComponent p):S z m):M)
    ∀ (t : ℝ) (r : nativeScalarHeightLevel H q), i (t +ᵥ r) = actualBookUnitCircleRealAction z (t,i r) :=
  fun _ _ => rfl

/-- True joint smoothness into the entire same fixed-model scalar
level. The source product uses the very same level atlas as the
target; no separate-data smoothness or new fiber model appears. -/
theorem actualBookProperOrderScalarLevelRealAddAction_contMDiffVAdd
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ x : M, ∀ u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
    letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    ContMDiffVAdd IR 𝓘(ℝ,Kq) ∞ ℝ (nativeScalarHeightLevel H q) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := (actualBookCircleProperOrderComponent_native z m hm hAct p).1
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).1
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let H := actualBookProperOrderComponentHeight z m μ p
  let N := connectedComponent p
  let L := nativeScalarHeightLevel H q
  let F := K z m p
  let IF := 𝓘(ℝ,F)
  let Kq := NativeScalarHeightKernel (E:=F) H q
  let IK := 𝓘(ℝ,Kq)
  let IP := ModelWithCorners.prod IR IK
  let hH := actualBookProperOrderComponentHeight_contMDiff z m hm hAct μ hμ p
  let hR := actualBookProperOrderScalarLevel_regular z m hm hAct μ hμ Ω hHam hΩ hND p q
  let j := (Subtype.val : L → N)
  let γ : ℝ × L → L := fun x ↦ x.1 +ᵥ x.2
  let Γ : ℝ × L → N := fun x ↦ actualBookProperOrderComponentJointClock z m hAct p (x.1,j x.2)
  have hj : ContMDiff IK IF ∞ j :=
    (actualBookProperOrderScalarLevel_native z m hm hAct μ hμ Ω hHam hΩ hND p q).2.1
  have hΓ : ContMDiff IP IF ∞ Γ :=
    (actualBookProperOrderComponentJointClock_contMDiff z m hm hAct p).comp
      (contMDiff_fst.prodMk (hj.comp contMDiff_snd))
  have hγ : Continuous γ := hΓ.continuous.subtype_mk (fun x => (γ x).property)
  change ContMDiffVAdd IR IK ∞ ℝ L
  refine ⟨?_⟩
  change ContMDiff IP IK ∞ γ
  intro t
  let x := γ t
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
  change ContMDiffAt IP IK ∞ (c ∘ γ) t
  have hEq : c ∘ γ = B ∘ (P ∘ (A.chart ∘ Γ)) :=
    funext fun s => nativeScalarHeightFixedLevelChart_forward (E:=F) H q hH hR x (γ s)
  rw [hEq]
  exact hB.contMDiffAt.comp t (hP.contMDiffAt.comp t (hA.comp t (hΓ t)))

#print axioms actualBookProperOrderScalarLevelRealAddAction
#print axioms actualBookProperOrderScalarLevelRealAddAction_physical
#print axioms actualBookProperOrderScalarLevelRealAddAction_contMDiffVAdd
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
