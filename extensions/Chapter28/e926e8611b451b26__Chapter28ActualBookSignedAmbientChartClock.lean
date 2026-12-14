import CannasHarness.Chapter28SignedHamiltonianClosedLocalClock
import CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
import CannasHarness.Chapter28NativeCyclicBilinearChartTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookSignedAmbientChartClock
open CannasHarness.Ch18ActualLieInsertion
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualBookProperOrderComponentGenerator
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
open CannasHarness.Chapter28NativeCyclicFixedPairing
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => ModelWithCorners.prod IR IE
local notation "IEP" => 𝓘(ℝ,ℝ × E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- The genuine original integer clock in an actual preferred chart,
with both physical input and output on the unchanged manifold. -/
def actualBookAmbientClockInChart (z : Fin n → ℤ) (p : M) (tx : ℝ × E) : E :=
  let c := chartAt E p
  c (actualBookUnitCircleRealAction z (tx.1,c.symm tx.2))

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

theorem actualBookAmbientClockInChart_smoothAt (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : M) (t : ℝ) (x : E) (hx : x ∈ (chartAt E p).target)
    (ht : actualBookUnitCircleRealAction z (t,(chartAt E p).symm x) ∈ (chartAt E p).source) :
    ContDiffAt ℝ ∞ (actualBookAmbientClockInChart z p) (t,x) := by
  let c := chartAt E p
  let Γ := actualBookUnitCircleRealAction (M:=M) z
  have hi : ContMDiffAt IE IE ∞ c.symm x :=
    (contMDiffOn_chart_symm (I:=IE) (n:=∞)).contMDiffAt (c.open_target.mem_nhds hx)
  have ho : ContMDiffAt IE IE ∞ c (Γ (t,c.symm x)) :=
    (contMDiffOn_chart (I:=IE) (n:=∞)).contMDiffAt (c.open_source.mem_nhds ht)
  have hΓ : ContMDiff IP IE ∞ Γ := actualBookUnitCircleRealAction_contMDiff z hAct
  have h₁ : ContMDiffAt IEP IR ∞ (fun u : ℝ × E => u.1) (t,x) :=
    contDiff_fst.contDiffAt.contMDiffAt
  have h₂ : ContMDiffAt IEP IE ∞ (fun u : ℝ × E => u.2) (t,x) :=
    contDiff_snd.contDiffAt.contMDiffAt
  have hIn : ContMDiffAt IEP IP ∞ (fun u : ℝ × E => (u.1,c.symm u.2)) (t,x) :=
    h₁.prodMk (hi.comp (t,x) h₂)
  exact (ho.comp (t,x) (hΓ.contMDiffAt.comp (t,x) hIn)).contDiffAt

/-- The chart velocity pushed by the actual chart inverse equals
the original signed integer Lie direction, with scale one. -/
theorem actualBookAmbientClockInChart_initialVelocity (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : M) (x : E) (hx : x ∈ (chartAt E p).target) :
    let c := chartAt E p
    let q := c.symm x
    let J : E →L[ℝ] E := mfderiv IE IE c.symm x
    J (initialVelocity (actualBookAmbientClockInChart z p) x) =
      actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) q (actualBookIntegralLieEmbedding n z) := by
  let c := chartAt E p
  let q := c.symm x
  let ρ : ℝ × E → E := actualBookAmbientClockInChart z p
  let F : ℝ → M := fun t => actualBookUnitCircleRealAction z (t,q)
  let J : E →L[ℝ] E := mfderiv IE IE c.symm x
  let C : E →L[ℝ] E := mfderiv IE IE c q
  have hq : q ∈ c.source := c.map_target hx
  have hF0 : F 0 = q := actualBookUnitCircleRealAction_zero z q
  have hF0S : F 0 ∈ c.source := hF0.symm ▸ hq
  have hρ : ContDiffAt ℝ ∞ ρ (0,x) := actualBookAmbientClockInChart_smoothAt z hAct p 0 x hx hF0S
  have hT := hasDerivAt_timePoint (hρ.differentiableAt (by simp))
  have hChartD := (mdifferentiable_chart (I:=IE) p).mdifferentiableAt hF0S
  have hF := (actualBookRealOrbit_hasMFDerivAt_zero z q hAct).mdifferentiableAt
  have he := mfderiv_comp (0:ℝ) hChartD hF
  rw [mfderiv_eq_fderiv] at he
  have hr := congrArg (fun L : ℝ →L[ℝ] E => L 1) he
  change deriv (fun t => ρ (t,x)) 0 =
    (mfderiv IE IE c (F 0)) (actualBookRealOrbitPhysicalGenerator (E:=E) z q) at hr
  rw [hF0,actualBookRealOrbitPhysicalGenerator_eq z q hAct] at hr
  let X : E := actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) q (actualBookIntegralLieEmbedding n z)
  have hVel : initialVelocity ρ x = C X := hT.deriv.symm.trans hr
  have hInv := (mdifferentiable_chart (I:=IE) p).symm_comp_deriv hq
  change (mfderiv IE IE c.symm (c q) : E →L[ℝ] E).comp C = ContinuousLinearMap.id ℝ E at hInv
  have hcx : c q = x := c.right_inv hx
  rw [hcx] at hInv
  change J (initialVelocity ρ x) = X
  exact (congrArg J hVel).trans (congrArg (fun A : E →L[ℝ] E => A X) hInv)

/-- Exact moment differential in the true ambient coordinates.
The literal chart velocity is paired with the same original form
applied to the genuine inverse-chart tangent in each slot. -/
theorem actualBookAmbientClockInChart_signedHamiltonian
    (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (p : M) (x : E) (hx : x ∈ (chartAt E p).target) (v : E) :
    let c := chartAt E p
    let F := actualBookScalarMomentAlong μ z ∘ c.symm
    cyclicNativeBilinearInChart Ω c x (initialVelocity (actualBookAmbientClockInChart z p) x) v =
      fderiv ℝ F x v := by
  let c := chartAt E p
  let q := c.symm x
  let H := actualBookScalarMomentAlong μ z
  let J : E →L[ℝ] E := mfderiv IE IE c.symm x
  let w := initialVelocity (actualBookAmbientClockInChart z p) x
  let X : E := actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) q (actualBookIntegralLieEmbedding n z)
  have hJ : J w = X := actualBookAmbientClockInChart_initialVelocity z hAct p x hx
  have hH : ContMDiff IE IR ∞ H := actualBookScalarMomentAlong_native_contMDiff z μ hμ
  have hi := (mdifferentiable_chart (I:=IE) p).mdifferentiableAt_symm hx
  have hDx := mfderiv_comp x (hH.mdifferentiableAt (x:=q) (by simp)) hi
  rw [mfderiv_eq_fderiv] at hDx
  have he := congrArg (fun L : E →L[ℝ] ℝ => L v) hDx
  change Ω q (J w) (J v) = fderiv ℝ (H ∘ c.symm) x v
  change fderiv ℝ (H ∘ c.symm) x v = (mfderiv IE IR H q) (J v) at he
  rw [hJ]
  exact (hHam q (actualBookIntegralLieEmbedding n z) (J v)).trans he.symm

#print axioms actualBookAmbientClockInChart_smoothAt
#print axioms actualBookAmbientClockInChart_initialVelocity
#print axioms actualBookAmbientClockInChart_signedHamiltonian
end CannasHarness.Chapter28ActualBookSignedAmbientChartClock
