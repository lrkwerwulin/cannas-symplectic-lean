import CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle
import CannasHarness.Chapter23ActualAddCircleAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircleNative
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
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelJointAction
open CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircle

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

/-- The actual preferred chart gives a real representative on its own
true source, for this original AddCircle topology and interval atlas. -/
theorem effectiveCirclePreferredChart_realRepresentative (τ : ℝ) (hτ : 0<τ) (a : AddCircle τ) :
    letI := actualAddCircleChartedSpace τ hτ
    ∀ b ∈ (chartAt ℝ a).source, ((chartAt ℝ a) b : AddCircle τ) = b := by
  letI := actualAddCircleChartedSpace τ hτ
  change ∀ b ∈ (chartAt ℝ a).source, ((chartAt ℝ a) b : AddCircle τ) = b
  intro b hb
  let c := chartAt ℝ a
  let w := actualCircleWindow τ hτ (Quotient.out a - τ/2)
  have hb' : b ∈ w.target := hb
  exact (actualCircleWindow_apply τ hτ (Quotient.out a - τ/2) (c b)).symm.trans (w.right_inv hb')

/-- Real smoothness of the unchanged level action passes to its actual
reciprocal-period AddCircle action. Near each phase use the genuine
local real representative on the actual open source of its chart. -/
theorem actualBookProperOrderScalarLevelEffectiveCircleAddAction_contMDiffVAdd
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
    let τ : ℝ := 1/(m:ℝ)
    letI := actualAddCircleChartedSpace τ (one_div_pos.mpr (Nat.cast_pos.mpr hm))
    letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
    let H := actualBookProperOrderComponentHeight z m μ p
    let Kq := NativeScalarHeightKernel (E:=K z m p) H q
    ContMDiffVAdd IR 𝓘(ℝ,Kq) ∞ (AddCircle τ) (nativeScalarHeightLevel H q) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  letI := actualBookProperOrderScalarLevelChartedSpace z m hm hAct μ hμ Ω hHam hΩ hND p q
  letI := actualBookProperOrderScalarLevelRealAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  letI := actualBookProperOrderScalarLevelEffectiveCircleAddAction z m hm hAct μ hμ Ω hHam hAlt p q
  let τ : ℝ := 1/(m:ℝ)
  have hτ : 0<τ := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  letI := actualAddCircleChartedSpace τ hτ
  letI := actualAddCircle_isManifold τ hτ
  let H := actualBookProperOrderComponentHeight z m μ p
  let L := nativeScalarHeightLevel H q
  let Kq := NativeScalarHeightKernel (E:=K z m p) H q
  let IK := 𝓘(ℝ,Kq)
  let IP := ModelWithCorners.prod IR IK
  let Γ : ℝ × L → L := fun x => x.1 +ᵥ x.2
  let γ : AddCircle τ × L → L := fun x => x.1 +ᵥ x.2
  have hΓ : ContMDiff IP IK ∞ Γ :=
    (actualBookProperOrderScalarLevelRealAddAction_contMDiffVAdd z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q).contMDiff_vadd
  change ContMDiffVAdd IR IK ∞ (AddCircle τ) L
  refine ⟨?_⟩
  change ContMDiff IP IK ∞ γ
  intro x
  let c := chartAt ℝ x.1
  let U : Set (AddCircle τ × L) := Prod.fst ⁻¹' c.source
  let v : AddCircle τ × L → ℝ × L := fun y ↦ (c y.1,y.2)
  have hU : IsOpen U := c.open_source.preimage continuous_fst
  have hx : x ∈ U := mem_chart_source ℝ x.1
  have hc : ContMDiffAt IR IR ∞ c x.1 :=
    (contMDiffOn_chart (I:=IR) (n:=∞)).contMDiffAt (c.open_source.mem_nhds hx)
  have hv : ContMDiffAt IP IP ∞ v x := (hc.comp x contMDiffAt_fst).prodMk contMDiffAt_snd
  have hEq : γ =ᶠ[𝓝 x] Γ ∘ v := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hR : ((c y.1 : ℝ) : AddCircle τ) = y.1 :=
      effectiveCirclePreferredChart_realRepresentative τ hτ x.1 y.1 hy
    change y.1 +ᵥ y.2 = (c y.1) +ᵥ y.2
    exact (congrArg (fun a : AddCircle τ => a +ᵥ y.2) hR).symm.trans
      (actualBookProperOrderScalarLevelEffectiveCircleAddAction_coe z m hm hAct μ hμ Ω hHam hAlt p q (c y.1) y.2)
  exact (hΓ.contMDiffAt.comp x hv).congr_of_eventuallyEq hEq

#print axioms effectiveCirclePreferredChart_realRepresentative
#print axioms actualBookProperOrderScalarLevelEffectiveCircleAddAction_contMDiffVAdd
end CannasHarness.Chapter28ActualBookProperOrderScalarLevelEffectiveCircleNative
