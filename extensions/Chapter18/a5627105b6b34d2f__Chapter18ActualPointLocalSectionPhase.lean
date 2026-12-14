import CannasHarness.Chapter18ActualCompactBandPhaseGaugeExterior
import CannasHarness.Chapter27ActualLocalPullbackSmooth
import CannasHarness.Chapter28ActualOpenRadialPrimitive

/-! A genuine smooth local section has a closed original pullback.
The actual radial primitive fixes its central phase and gives the
negative section term in the original integral coordinates (the
identity base change). No compact family enters this phase choice. -/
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

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "A₁" => (Y [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (Y [⋀^Fin 2]→L[ℝ]ℝ)

private def pointLocalIdentityBase : PartialDiffeomorph IY IY Y Y ∞ :=
  { toPartialEquiv := PartialEquiv.refl Y
    open_source := isOpen_univ
    open_target := isOpen_univ
    contMDiffOn_toFun := contMDiff_id.contMDiffOn
    contMDiffOn_invFun := contMDiff_id.contMDiffOn }

theorem actualPointLocalSection_original_phase (Ω : SymplecticForm E M)
    {U : Set Y} (hU : IsOpen U) {c : Y} (hc : c∈U) (σ : Y→M)
    (hσ : ContMDiffOn IY IM ∞ σ U) :
    ∃ r > (0:ℝ), Metric.ball c r⊆U ∧ ∃ γ : Y→Y,
      ContDiffOn ℝ ∞ γ (Metric.ball c r) ∧ γ c=0 ∧
      ∀ b∈Metric.ball c r, ∀ u v : Y,
        (∑ i : Fin n, (fderiv ℝ (fun x=>γ x i) b u*v i -
          fderiv ℝ (fun x=>γ x i) b v*u i)) =
          - Form.eval₂ (Form.pullback (E:=Y) (F:=E) σ Ω.form) b u v := by
  let B : Y→A₂ := Form.pullback (E:=Y) (F:=E) σ Ω.form
  have hB : ContDiffOn ℝ ∞ B U := by
    intro b hb
    exact (actual_local_pullback_contDiffAt Ω.form Ω.isSymplectic.1 σ hU hσ b hb).contDiffWithinAt
  have hBC : ∀ b∈U, extDeriv B b=0 := by
    intro b hb
    rw [←exteriorDerivative_model B b]
    change Form.exteriorDerivative (Form.pullback (E:=Y) (F:=E) σ Ω.form) b=0
    rw [exteriorDerivative_pullback_onOpen σ hU hσ Ω.form Ω.isSymplectic.1 b hb]
    have hΩ : Form.exteriorDerivative Ω.form (σ b)=0 := by
      let q := σ b
      let e := chartAt E q
      let L : E→L[ℝ]E := mfderiv IM IM (e : M→E) q
      have h : extDerivWithin (Form.inChart Ω.form q) e.target (e q)=0 :=
        Ω.isSymplectic.2.1 q (e q) (e.map_source (mem_chart_source E q))
      have hEq := congrArg (fun W : E[⋀^Fin 3]→L[ℝ]ℝ => W.compContinuousLinearMap L) h
      exact hEq.trans (by ext u; rfl)
    rw [hΩ]
    ext u
    rfl
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hU c hc
  let r := ε/2
  let W := Metric.closedBall c r
  let V := Metric.ball c r
  have hr : 0<r := half_pos hε
  have hWU : W⊆U := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεU
  have hCV : Convex ℝ W := convex_closedBall c r
  have hInt : (interior W).Nonempty :=
    ⟨c,Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)⟩
  have hcW : c∈W := Metric.mem_closedBall_self hr.le
  have hSm : ContDiffOn ℝ ∞ (-B) W := (hB.mono hWU).neg
  have hNeg (x : Y) (hx : x∈W) : extDerivWithin (-B) W x=0 := by
    have hd : DifferentiableAt ℝ (-B) x :=
      ((hB.contDiffAt (hU.mem_nhds (hWU hx))).neg).differentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
    change ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ (-B) W x)=0
    rw [hd.fderivWithin (uniqueDiffOn_convex hCV hInt x hx)]
    change extDeriv (-B) x=0
    rw [show -B = (-1:ℝ) • B from (neg_one_smul ℝ B).symm,extDeriv_smul,hBC x (hWU hx),smul_zero]
  let α : Y→A₁ := actualConvexRadialOneForm (-B) c
  have hα : ContDiffOn ℝ ∞ α V :=
    (actualConvexRadialOneForm_smooth W Metric.isClosed_closedBall hCV hInt (-B) hSm c hcW).mono
      Metric.ball_subset_closedBall
  have hαD (b : Y) (hb : b∈V) : extDeriv α b= -B b := by
    have h := actualConvexRadialOneForm_extDerivWithin W Metric.isClosed_closedBall hCV hInt (-B)
      hSm hNeg c b hcW (Metric.ball_subset_closedBall hb)
    change ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ α W b) = -B b at h
    rw [fderivWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp (Metric.ball_subset_interior_closedBall hb))] at h
    exact h
  let e := pointLocalIdentityBase (n:=n)
  have hVS : V⊆e.source := subset_univ _
  let γ := actualPhaseTranslationFromActionChart e α
  have hγ : ContDiffOn ℝ ∞ γ V := actualPhaseTranslationFromActionChart_smoothOn e α hVS hα
  have hγ0 : γ c=0 := by
    funext i
    change α c ![_] = 0
    rw [show α c=0 from actualConvexRadialOneForm_center (-B) c]
    rfl
  refine ⟨r,hr,Metric.ball_subset_closedBall.trans hWU,γ,hγ,hγ0,?_⟩
  intro b hb u v
  have h := actualPhaseTranslationFromActionChart_exterior_eq e α Metric.isOpen_ball hVS hα b hb u v
  have hId (i : Fin n) : fderiv ℝ (fun x=>e x i) b=(ContinuousLinearMap.proj i : Y→L[ℝ]ℝ) :=
    (ContinuousLinearMap.proj i : Y→L[ℝ]ℝ).hasFDerivAt.fderiv
  dsimp only at h
  simp only [hId,ContinuousLinearMap.proj_apply] at h
  change _= -(B b ![u,v])
  rw [←h,hαD b hb]
  rfl

#print axioms actualPointLocalSection_original_phase
end CannasHarness.Smooth.Ch18JointRegular
