import CannasHarness.Chapter18ActualCompactBandFullEndpointTensor
import CannasHarness.Chapter27ActualLocalPullbackSmooth
import CannasHarness.Chapter16LocalExteriorCalculus
import CannasHarness.Chapter28ActualOpenRadialPrimitive

/-! The section term in the true normalized pullback is the actual
closed two-form coming from the original ambient Ω. An original
convex radial integral gives its primitive, with no assumption that
the section or its value at the center is Lagrangian. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch27ActualPullback Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive
open CannasHarness.Chapter28ActualOpenRadialPrimitive

variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "A₁" => (Y [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (Y [⋀^Fin 2]→L[ℝ]ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)
variable {c : Fin n → ℝ}
variable (D : JointRegularAtlasData (E := E) (Fin n → ℝ) (actualJointIntegralMap H.f) c)

omit [T2Space M] in
theorem actualRegularSectionSymplecticPullback_closedOn
    (p : H.level c) {U : Set Y} (hU : IsOpen U) (hUS : U⊆D.actualNearbyLevelSectionDomain p) :
    let B : Y→A₂ := fun b => H.actualRegularSectionSymplecticPullback D p b
    ContDiffOn ℝ ∞ B U ∧ ∀ b∈U, extDeriv B b=0 := by
  let σ := D.actualNearbyLevelSection p
  let B : Form Y Y 2 := H.actualRegularSectionSymplecticPullback D p
  have hσ : ContMDiffOn IY IM ∞ σ U := (D.actualNearbyLevelSection_smooth_section p).1.mono hUS
  constructor
  · intro b hb
    exact (actual_local_pullback_contDiffAt H.form.form H.form.isSymplectic.1 σ hU hσ b hb).contDiffWithinAt
  · intro b hb
    change extDeriv B b=0
    rw [← exteriorDerivative_model B b]
    change Form.exteriorDerivative (Form.pullback (E := Y) (F := E) σ H.form.form) b=0
    rw [exteriorDerivative_pullback_onOpen σ hU hσ H.form.form H.form.isSymplectic.1 b hb]
    have hΩ₀ : Form.exteriorDerivative H.form.form (σ b)=0 := by
      let q := σ b
      let e := chartAt E q
      let L : E→L[ℝ]E := mfderiv IM IM (e : M→E) q
      have h : extDerivWithin (Form.inChart H.form.form q) e.target (e q)=0 :=
        H.form.isSymplectic.2.1 q (e q) (e.map_source (mem_chart_source E q))
      have he := congrArg (fun X : E [⋀^Fin 3]→L[ℝ]ℝ => X.compContinuousLinearMap L) h
      exact he.trans (by
        apply ContinuousAlternatingMap.ext
        intro u
        rfl)
    rw [hΩ₀]
    apply ContinuousAlternatingMap.ext
    intro u
    rfl

omit [T2Space M] in
/-- Primitive with exactly the sign needed for the later phase shift:
its ordinary exterior derivative is minus the true section term. -/
theorem actualRegularSection_negativeRadialPrimitive
    (p : H.level c) {U : Set Y} (hU : IsOpen U) (hc : c∈U)
    (hUS : U⊆D.actualNearbyLevelSectionDomain p) :
    ∃ r > (0:ℝ), Metric.closedBall c r⊆U ∧
      let B : Y→A₂ := fun b => H.actualRegularSectionSymplecticPullback D p b
      let a : Y→A₁ := actualConvexRadialOneForm (-B) c
      ContDiffOn ℝ ∞ a (Metric.ball c r) ∧ a c=0 ∧
        ∀ b∈Metric.ball c r, extDeriv a b= -B b := by
  let B : Y→A₂ := fun b => H.actualRegularSectionSymplecticPullback D p b
  let a : Y→A₁ := actualConvexRadialOneForm (-B) c
  obtain ⟨hB,hBC⟩ := H.actualRegularSectionSymplecticPullback_closedOn D p hU hUS
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hU c hc
  let r := ε/2
  let W := Metric.closedBall c r
  have hr : 0<r := half_pos hε
  have hrε : r<ε := half_lt_self hε
  have hWU : W⊆U := (Metric.closedBall_subset_ball hrε).trans hεU
  have hWo : IsClosed W := Metric.isClosed_closedBall
  have hWv : Convex ℝ W := convex_closedBall c r
  have hInt : (interior W).Nonempty :=
    ⟨c,Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)⟩
  have hcW : c∈W := Metric.mem_closedBall_self hr.le
  have hSm : ContDiffOn ℝ ∞ (-B) W := (hB.mono hWU).neg
  have hCl (x : Y) (hx : x∈W) : extDerivWithin (-B) W x=0 := by
    have hd : DifferentiableAt ℝ (-B) x :=
      ((hB.contDiffAt (hU.mem_nhds (hWU hx))).neg).differentiableAt (by simp : (∞ : WithTop ℕ∞)≠0)
    change ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ (-B) W x)=0
    rw [hd.fderivWithin (uniqueDiffOn_convex hWv hInt x hx)]
    change extDeriv (-B) x=0
    rw [show -B = (-1:ℝ) • B from (neg_one_smul ℝ B).symm,extDeriv_smul,
      show extDeriv B x=0 from hBC x (hWU hx),smul_zero]
  refine ⟨r,hr,hWU,(actualConvexRadialOneForm_smooth W hWo hWv hInt (-B) hSm c hcW).mono
    (Metric.ball_subset_closedBall),actualConvexRadialOneForm_center (-B) c,?_⟩
  intro x hx
  have h := actualConvexRadialOneForm_extDerivWithin W hWo hWv hInt (-B) hSm hCl c x hcW
    (Metric.ball_subset_closedBall hx)
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ a W x)= -B x at h
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (Metric.ball_subset_interior_closedBall hx))] at h
  exact h

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actualRegularSectionSymplecticPullback_closedOn
#print axioms ActualJointHamiltonianData.actualRegularSection_negativeRadialPrimitive
end CannasHarness.Smooth.Ch18JointRegular
