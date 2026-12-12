import CannasHarness.Chapter18ActualHamiltonianFlowCylinder
import CannasHarness.Chapter30ActualLiteralLiouvilleSupport
import Mathlib.Analysis.Calculus.MeanValue

/-! Cannas §18.1 p113, actual smooth Hamiltonian flow preserves the
original symplectic form. The proof uses the closed spacetime pullback,
not a supplied Cartan identity, evolution, or tensor-preservation law. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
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

/-- Exact horizontal readout on the original spatial coordinates. -/
theorem actual_flow_chart_cylinder_horizontal_readout
    (w : SymplecticForm E M) (Φ : ℝ×M→M) (hΦ : ContMDiff IP IE ∞ Φ)
    (p : M) (t : ℝ) (y : E) (hy : y∈(chartAt E p).target) (u v : E) :
    actualFlowChartCylinderForm w Φ p (t,y) ![(0,u),(0,v)] =
      Form.pullback (fun x : M => Φ (t,x)) w.form ((chartAt E p).symm y)
        ![mfderiv IE IE (chartAt E p).symm y u,mfderiv IE IE (chartAt E p).symm y v] := by
  let c := chartAt E p
  let f : Z→M := actualFlowChartCylinder (E:=E) Φ p
  let τ : M→M := fun x => Φ (t,x)
  let j : E→Z := fun z => (t,z)
  let D : Z→L[ℝ]E := mfderiv IZ IE f (t,y)
  let B : E→L[ℝ]E := mfderiv IE IE c.symm y
  let T : E→L[ℝ]E := mfderiv IE IE τ (c.symm y)
  have hc : ContMDiffAt IE IE ∞ c.symm y :=
    (contMDiffOn_chart_symm (I:=IE) (x:=p)).contMDiffAt (c.open_target.mem_nhds hy)
  have hτ : ContMDiff IE IE ∞ τ := hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hU : IsOpen ((univ : Set ℝ)×ˢc.target) := isOpen_univ.prod c.open_target
  have hq : (t,y)∈(univ : Set ℝ)×ˢc.target := ⟨mem_univ _,hy⟩
  have hf : ContMDiffAt IZ IE ∞ f (j y) :=
    (actual_flow_chart_cylinder_smoothOn Φ hΦ p).contMDiffAt (hU.mem_nhds hq)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have hl := mfderiv_comp (f:=j) (g:=f) y (hf.mdifferentiableAt (by simp))
    hj.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hj.fderiv] at hl
  have hr := mfderiv_comp (f:=c.symm) (g:=τ) y
    (hτ.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  have hSame : f ∘ j=τ ∘ c.symm := rfl
  rw [hSame] at hl
  have hDer : D.comp (ContinuousLinearMap.inr ℝ ℝ E)=T.comp B := hl.symm.trans hr
  have hDerPoint (a : E) : D (0,a)=T (B a) := DFunLike.congr_fun hDer a
  change w.form (f (t,y)) (D ∘ (![ (0,u),(0,v) ] : Fin 2→Z)) =
    w.form (τ (c.symm y)) (T ∘ (![B u,B v] : Fin 2→E))
  congr 1
  funext i
  fin_cases i
  · exact hDerPoint u
  · exact hDerPoint v

theorem actual_hamiltonian_horizontal_flow_chart_constant
    (w : SymplecticForm E M) (H : M→ℝ) (hH : ContMDiff IE IR ∞ H)
    (X : (x : M)→TangentSpace IE x) (hHam : ActualOriginalHamiltonianEquation w H X)
    (Φ : ℝ×M→M) (hΦ : ContMDiff IP IE ∞ Φ) (hODE : ActualOriginalHamiltonianFlowODE Φ X)
    (p : M) (y : E) (hy : y∈(chartAt E p).target) (u v : E) (s t : ℝ) :
    actualFlowChartCylinderForm w Φ p (t,y) ![(0,u),(0,v)] =
      actualFlowChartCylinderForm w Φ p (s,y) ![(0,u),(0,v)] := by
  let U := (univ : Set ℝ)×ˢ(chartAt E p).target
  let A := actualFlowChartCylinderForm w Φ p
  let K : Z→ℝ := H ∘ actualFlowChartCylinder (E:=E) Φ p
  have hU : IsOpen U := isOpen_univ.prod (chartAt E p).open_target
  have hAC (q : Z) (hq : q∈U) : ContDiffAt ℝ ∞ A q ∧ extDeriv A q=0 :=
    actual_flow_chart_cylinder_form_smooth_closed w Φ hΦ p q hq.2
  have hD (r : ℝ) : HasDerivAt (fun a : ℝ => A (a,y) ![(0,u),(0,v)]) 0 r :=
    actual_spacetime_closed_exact_clock_zero_temporal_derivative A K U hU
      (fun q hq => (hAC q hq).1.differentiableAt (by simp))
      (fun q hq => (hAC q hq).2)
      (fun q hq => actual_flow_chart_cylinder_scalar_smooth Φ hΦ H hH p q hq.2)
      (fun q hq a => actual_flow_chart_cylinder_exact_clock w H hH X hHam Φ hΦ hODE p q hq.2 a)
      r y u v ⟨mem_univ _,hy⟩
  exact is_const_of_deriv_eq_zero (fun r => (hD r).differentiableAt) (fun r => (hD r).deriv) t s

/-- Original p113 b007–b010: every native smooth Hamiltonian time
map starting at the identity preserves the original two-form. -/
theorem actual_original_hamiltonian_flow_pullback_eq
    (w : SymplecticForm E M) (H : M→ℝ) (hH : ContMDiff IE IR ∞ H)
    (X : (x : M)→TangentSpace IE x) (hHam : ActualOriginalHamiltonianEquation w H X)
    (Φ : ℝ×M→M) (hΦ : ContMDiff IP IE ∞ Φ) (hODE : ActualOriginalHamiltonianFlowODE Φ X)
    (s : ℝ) (hStart : ∀ x, Φ (s,x)=x) (t : ℝ) :
    Form.pullback (fun x : M => Φ (t,x)) w.form=w.form := by
  have hId : (fun x : M => Φ (s,x))=id := funext hStart
  have h0 : Form.pullback (id : M→M) w.form=w.form := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro z
    change w.form x (mfderiv IE IE (id : M→M) x ∘ z)=w.form x z
    rw [mfderiv_id]
    rfl
  funext p
  apply ContinuousAlternatingMap.ext
  intro z
  let c := chartAt E p
  let y := c p
  let B : E→L[ℝ]E := mfderiv IE IE c.symm y
  have hy : y∈c.target := mem_chart_target E p
  have hp : c.symm y=p := c.left_inv (mem_chart_source E p)
  have hB : Surjective B :=
    (Ch30LiteralLiouville.actual_original_inverse_chart_derivative_bijective p y hy).2
  obtain ⟨u,hu⟩ := hB (z 0)
  obtain ⟨v,hv⟩ := hB (z 1)
  have hz : ![B u,B v]=z := by
    funext i
    fin_cases i
    · exact hu
    · exact hv
  have hT := actual_flow_chart_cylinder_horizontal_readout w Φ hΦ p t y hy u v
  have hS := actual_flow_chart_cylinder_horizontal_readout w Φ hΦ p s y hy u v
  change actualFlowChartCylinderForm w Φ p (t,y) ![(0,u),(0,v)] =
    Form.pullback (fun x : M => Φ (t,x)) w.form (c.symm y) ![B u,B v] at hT
  change actualFlowChartCylinderForm w Φ p (s,y) ![(0,u),(0,v)] =
    Form.pullback (fun x : M => Φ (s,x)) w.form (c.symm y) ![B u,B v] at hS
  rw [hp,hz] at hT hS
  rw [hId,h0] at hS
  exact hT.symm.trans ((actual_hamiltonian_horizontal_flow_chart_constant w H hH X hHam Φ hΦ hODE p y hy u v s t).trans hS)

#print axioms actual_flow_chart_cylinder_horizontal_readout
#print axioms actual_hamiltonian_horizontal_flow_chart_constant
#print axioms actual_original_hamiltonian_flow_pullback_eq
end CannasHarness.Smooth.Ch18ActualFlowPreservation
