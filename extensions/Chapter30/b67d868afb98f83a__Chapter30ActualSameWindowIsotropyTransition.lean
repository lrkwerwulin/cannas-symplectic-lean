import CannasHarness.Chapter30ActualOpenOverlapFormGerms

/-! Within a single true slice level, an actual finite group
element provides a genuine chart-to-chart overlap lift and its
inverse. The lift respects the literal original anchor and both
native forms on the precise open domains. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowIsotropyOverlap
open Ch30ActualLiteralSliceIsotropy Ch30ActualLevelIsotropyLinearization

variable {H E L Y : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
local notation "IE" => 𝓘(ℝ,E)

def ActualSameWindowIsotropyTransition {x₁ x₂ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂)
    (h : H) (β : Form E L 2) (anchor : L→Y) : Prop :=
  ∃ Q : PartialDiffeomorph IE IE E E ∞,
    Q.source=C₁.chart.target ∩ (fun v : E=>h•C₁.chart.symm v) ⁻¹' (C₂.neighborhood.carrier:Set L) ∧
    Q.target=C₂.chart.target ∩ (fun v : E=>h⁻¹•C₂.chart.symm v) ⁻¹' (C₁.neighborhood.carrier:Set L) ∧
    (∀ v : E,Q v=C₂.chart (h•C₁.chart.symm v)) ∧
    (∀ v : E,Q.symm v=C₁.chart (h⁻¹•C₂.chart.symm v)) ∧
    ActualNativeOverlapFormsEqOn (Form.pullback (E:=E) (Q : E→E) (Form.pullback (E:=E) (C₂.chart.symm : E→L) β))
      (Form.pullback (E:=E) (C₁.chart.symm : E→L) β) Q.source ∧
    ActualNativeOverlapFormsEqOn (Form.pullback (E:=E) (Q.symm : E→E) (Form.pullback (E:=E) (C₁.chart.symm : E→L) β))
      (Form.pullback (E:=E) (C₂.chart.symm : E→L) β) Q.target ∧
    EqOn (fun v=>anchor (C₂.chart.symm (Q v))) (fun v=>anchor (C₁.chart.symm v)) Q.source ∧
    ∀ (u : C₁.neighborhood.carrier) (v : C₂.neighborhood.carrier),h•u.val=v.val →
      C₁.chart u.val∈Q.source ∧ C₂.chart v.val∈Q.target ∧
      Q (C₁.chart u.val)=C₂.chart v.val ∧ Q.symm (C₂.chart v.val)=C₁.chart u.val

theorem actual_overlap_diffeomorph_inverse_is_inv_action
    (h : H) (T : Diffeomorph IE IE L L ∞) (hT : (T : L→L)=fun u=>h•u) :
    (T.symm : L→L)=fun u=>h⁻¹•u := by
  funext u
  apply T.injective
  calc
    T (T.symm u)=u := T.apply_symm_apply u
    _ = T (h⁻¹•u) := by rw [congrFun hT (h⁻¹•u),smul_inv_smul]

theorem actual_same_window_isotropy_transition {x₁ x₂ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂)
    (h : H) (β : Form E L 2) (anchor : L→Y)
    (T : Diffeomorph IE IE L L ∞) (hT : (T : L→L)=fun u=>h•u)
    (hβ : Form.pullback (E:=E) (T : L→L) β=β)
    (hβ' : Form.pullback (E:=E) (fun u : L=>h⁻¹•u) β=β)
    (hA : ∀ u : L,anchor (h•u)=anchor u) :
    ActualSameWindowIsotropyTransition C₁ C₂ h β anchor := by
  let Q := actualIsotropyChartOverlapLift C₁.chart C₂.chart T
  have hI := actual_overlap_diffeomorph_inverse_is_inv_action h T hT
  have hP : Form.pullback (E:=E) (T.symm : L→L) β=β := hI.symm ▸ hβ'
  refine ⟨Q,?_,?_,?_,?_,
    actual_overlap_transition_pulls_back_local_form C₁.chart C₂.chart T β hβ,
    actual_overlap_inverse_pulls_back_local_form C₁.chart C₂.chart T β hP,?_,?_⟩
  · calc
      Q.source = C₁.chart.target ∩ (fun v : E=>T (C₁.chart.symm v)) ⁻¹' C₂.chart.source :=
        actual_isotropy_overlap_lift_source C₁.chart C₂.chart T
      _ = _ := by rw [hT,C₂.source_eq]
  · calc
      Q.target = C₂.chart.target ∩ (fun v : E=>T.symm (C₂.chart.symm v)) ⁻¹' C₁.chart.source :=
        actual_isotropy_overlap_lift_target C₁.chart C₂.chart T
      _ = _ := by rw [hI,C₁.source_eq]
  · intro v
    exact congrArg (fun u : L=>C₂.chart u) (congrFun hT (C₁.chart.symm v))
  · intro v
    exact congrArg (fun u : L=>C₁.chart u) (congrFun hI (C₂.chart.symm v))
  · intro v hv
    have hv' : T (C₁.chart.symm v)∈C₂.chart.source :=
      (show v∈C₁.chart.target ∩ (fun z : E=>T (C₁.chart.symm z)) ⁻¹' C₂.chart.source from
        actual_isotropy_overlap_lift_source C₁.chart C₂.chart T ▸ hv).2
    exact (congrArg anchor (C₂.chart.left_inv hv')).trans
      ((congrArg anchor (congrFun hT (C₁.chart.symm v))).trans (hA _))
  · intro u v hEq
    exact actual_isotropy_overlap_lift_rep C₁.chart C₂.chart T u.val v.val
      (C₁.source_eq.symm ▸ u.property) (C₂.source_eq.symm ▸ v.property)
      ((congrFun hT u.val).trans hEq)

#print axioms actual_overlap_diffeomorph_inverse_is_inv_action
#print axioms actual_same_window_isotropy_transition
end CannasHarness.Smooth.Ch30ActualSameWindowIsotropyOverlap
