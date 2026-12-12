import CannasHarness.Chapter18ActualClockClosedFormCancellation
import CannasHarness.Chapter16LocalExteriorCalculus
import CannasHarness.Chapter27ActualLocalPullbackSmooth

/-! Actual spacetime pullback of the original symplectic form.
Smoothness and closedness follow from the native atlas and the
verified exterior calculus. Exact clock contraction follows from
the native flow derivative and the original equation i_X ω=dH. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18ActualFlowPreservation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Z" => (ℝ×E)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => 𝓘(ℝ,Z)
local notation "IP" => ModelWithCorners.prod IR IE
local notation "clock" => ((1,0) : Z)
local notation "xslot" => (fun u : E => ((0,u) : Z))

/-- Literal native Hamiltonian contraction, as in p113 b007. -/
def ActualOriginalHamiltonianEquation (w : SymplecticForm E M) (H : M→ℝ)
    (X : (x : M) → TangentSpace IE x) : Prop :=
  ∀ (x : M) (u : TangentSpace IE x), Form.eval₂ w.form x (X x) u=mfderiv IE IR H x u

/-- The real ODE law of the native time curves. In particular this
is not an assumption about the time derivative of the tensor. -/
def ActualOriginalHamiltonianFlowODE (Φ : ℝ×M→M)
    (X : (x : M)→TangentSpace IE x) : Prop :=
  ∀ (t : ℝ) (x : M), HasMFDerivAt IR IE (fun r : ℝ => Φ (r,x)) t
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (X (Φ (t,x))))

def actualFlowChartCylinder (Φ : ℝ×M→M) (p : M) : Z→M :=
  fun q => Φ (q.1,(chartAt E p).symm q.2)

def actualFlowChartCylinderForm (w : SymplecticForm E M) (Φ : ℝ×M→M) (p : M) :
    Z→Z [⋀^Fin 2]→L[ℝ]ℝ :=
  fun q => Form.pullback (E:=Z) (F:=E) (actualFlowChartCylinder Φ p) w.form q

omit [FiniteDimensional ℝ E] in
theorem actual_flow_chart_cylinder_smoothOn (Φ : ℝ×M→M) (hΦ : ContMDiff IP IE ∞ Φ)
    (p : M) :
    ContMDiffOn IZ IE ∞ (actualFlowChartCylinder Φ p) ((univ : Set ℝ)×ˢ(chartAt E p).target) := by
  let c := chartAt E p
  let U := (univ : Set ℝ)×ˢc.target
  have h1 : ContMDiff IZ IR ∞ (Prod.fst : Z→ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contMDiff
  have h2 : ContMDiff IZ IE ∞ (Prod.snd : Z→E) :=
    (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contMDiff
  have h3 : ContMDiffOn IZ IE ∞ (c.symm ∘ Prod.snd) U :=
    (contMDiffOn_chart_symm (I:=IE) (x:=p)).comp h2.contMDiffOn (fun _ hy => hy.2)
  exact hΦ.comp_contMDiffOn (h1.contMDiffOn.prodMk h3)

private theorem original_closed_native_two_form_exterior_zero (w : SymplecticForm E M) :
    Form.exteriorDerivative w.form=0 := by
  funext x
  ext v
  change extDerivWithin (Form.inChart w.form x) (chartAt E x).target ((chartAt E x) x)
    (mfderiv IE IE (chartAt E x) x ∘ v)=0
  rw [w.isSymplectic.2.1 x ((chartAt E x) x) (mem_chart_target E x)]
  rfl

theorem actual_flow_chart_cylinder_form_smooth_closed
    (w : SymplecticForm E M) (Φ : ℝ×M→M) (hΦ : ContMDiff IP IE ∞ Φ)
    (p : M) (q : Z) (hq : q.2∈(chartAt E p).target) :
    ContDiffAt ℝ ∞ (actualFlowChartCylinderForm w Φ p) q ∧
      extDeriv (actualFlowChartCylinderForm w Φ p) q=0 := by
  let U := (univ : Set ℝ)×ˢ(chartAt E p).target
  have hU : IsOpen U := isOpen_univ.prod (chartAt E p).open_target
  have hq' : q∈U := ⟨mem_univ _,hq⟩
  have hS := actual_flow_chart_cylinder_smoothOn Φ hΦ p
  refine ⟨Ch27ActualPullback.actual_local_pullback_contDiffAt w.form w.isSymplectic.1 _ hU hS q hq',?_⟩
  have h := Ch16LocalExteriorCalculus.exteriorDerivative_pullback_onOpen
    (E:=Z) (F:=E) (actualFlowChartCylinder Φ p) hU hS w.form w.isSymplectic.1 q hq'
  rw [Ch16LocalExteriorCalculus.exteriorDerivative_model,original_closed_native_two_form_exterior_zero] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem actual_flow_chart_cylinder_clock_velocity
    (Φ : ℝ×M→M) (hΦ : ContMDiff IP IE ∞ Φ)
    (X : (x : M)→TangentSpace IE x) (hODE : ActualOriginalHamiltonianFlowODE Φ X)
    (p : M) (q : Z) (hq : q.2∈(chartAt E p).target) :
    mfderiv IZ IE (actualFlowChartCylinder Φ p) q clock=X (actualFlowChartCylinder Φ p q) := by
  let c := chartAt E p
  let f : Z→M := actualFlowChartCylinder (E:=E) Φ p
  let j : ℝ→Z := fun r => (r,q.2)
  have hq0 : q∈(univ : Set ℝ)×ˢc.target := ⟨mem_univ _,hq⟩
  have hU : IsOpen ((univ : Set ℝ)×ˢc.target) := isOpen_univ.prod c.open_target
  have hF : ContMDiffAt IZ IE ∞ f q :=
    (actual_flow_chart_cylinder_smoothOn Φ hΦ p).contMDiffAt (hU.mem_nhds hq0)
  have hJ : HasFDerivAt j (ContinuousLinearMap.inl ℝ ℝ E) q.1 :=
    hasFDerivAt_prodMk_left q.1 q.2
  have hJ' : MDifferentiableAt IR IZ j q.1 := hJ.differentiableAt.mdifferentiableAt
  have hd := mfderiv_comp (f:=j) (g:=f) q.1 (show MDifferentiableAt IZ IE f (j q.1) from
      hF.mdifferentiableAt (by simp)) hJ'
  rw [mfderiv_eq_fderiv,hJ.fderiv] at hd
  have hTime' := (hODE q.1 (c.symm q.2)).mfderiv
  have hTime : mfderiv IR IE (f ∘ j) q.1 =
    (ContinuousLinearMap.id ℝ ℝ).smulRight (show E from X (f q)) := hTime'
  have he : (mfderiv IZ IE f q : Z→L[ℝ]E).comp (ContinuousLinearMap.inl ℝ ℝ E) =
    (ContinuousLinearMap.id ℝ ℝ).smulRight (show E from X (f q)) := hd.symm.trans hTime
  have hh := DFunLike.congr_fun he (1:ℝ)
  change (mfderiv IZ IE f q : Z→L[ℝ]E) (1,0) = (1:ℝ) • (show E from X (f q)) at hh
  exact hh.trans (one_smul ℝ (show E from X (f q)))

omit [FiniteDimensional ℝ E] in
theorem actual_flow_chart_cylinder_scalar_smooth
    (Φ : ℝ×M→M) (hΦ : ContMDiff IP IE ∞ Φ)
    (H : M→ℝ) (hH : ContMDiff IE IR ∞ H)
    (p : M) (q : Z) (hq : q.2∈(chartAt E p).target) :
    ContDiffAt ℝ ∞ (H ∘ actualFlowChartCylinder Φ p) q := by
  have hU : IsOpen ((univ : Set ℝ)×ˢ(chartAt E p).target) := isOpen_univ.prod (chartAt E p).open_target
  have hq' : q∈(univ : Set ℝ)×ˢ(chartAt E p).target := ⟨mem_univ _,hq⟩
  have hF := (actual_flow_chart_cylinder_smoothOn Φ hΦ p).contMDiffAt (hU.mem_nhds hq')
  exact (hH.contMDiffAt.comp q hF).contDiffAt

theorem actual_flow_chart_cylinder_exact_clock
    (w : SymplecticForm E M) (H : M→ℝ) (hH : ContMDiff IE IR ∞ H)
    (X : (x : M)→TangentSpace IE x) (hHam : ActualOriginalHamiltonianEquation w H X)
    (Φ : ℝ×M→M) (hΦ : ContMDiff IP IE ∞ Φ) (hODE : ActualOriginalHamiltonianFlowODE Φ X)
    (p : M) (q : Z) (hq : q.2∈(chartAt E p).target) (u : E) :
    actualFlowChartCylinderForm w Φ p q ![clock,xslot u] =
      fderiv ℝ (H ∘ actualFlowChartCylinder Φ p) q (xslot u) := by
  let f : Z→M := actualFlowChartCylinder (E:=E) Φ p
  let D : Z→L[ℝ]E := mfderiv IZ IE f q
  have hU : IsOpen ((univ : Set ℝ)×ˢ(chartAt E p).target) := isOpen_univ.prod (chartAt E p).open_target
  have hq' : q∈(univ : Set ℝ)×ˢ(chartAt E p).target := ⟨mem_univ _,hq⟩
  have hF := (actual_flow_chart_cylinder_smoothOn Φ hΦ p).contMDiffAt (hU.mem_nhds hq')
  have hChain := mfderiv_comp q (hH.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hChain
  change w.form (f q) (D ∘ (![clock,xslot u] : Fin 2→Z)) =
    fderiv ℝ (H ∘ f) q (xslot u)
  have hPair : D ∘ (![clock,xslot u] : Fin 2→Z) = ![D clock,D (xslot u)] := by
    funext i
    fin_cases i <;> rfl
  have hD : D clock=X (f q) := actual_flow_chart_cylinder_clock_velocity Φ hΦ X hODE p q hq
  rw [hPair,hD]
  exact (hHam (f q) (D (xslot u))).trans (DFunLike.congr_fun hChain (xslot u)).symm

#print axioms actual_flow_chart_cylinder_smoothOn
#print axioms actual_flow_chart_cylinder_form_smooth_closed
#print axioms actual_flow_chart_cylinder_clock_velocity
#print axioms actual_flow_chart_cylinder_scalar_smooth
#print axioms actual_flow_chart_cylinder_exact_clock
end CannasHarness.Smooth.Ch18ActualFlowPreservation
