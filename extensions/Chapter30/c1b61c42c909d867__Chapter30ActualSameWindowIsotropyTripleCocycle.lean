import CannasHarness.Chapter30ActualTripleOverlapFormCocycle
import CannasHarness.Chapter30ActualSameWindowIsotropyTransition

/-! On a true literal level, the two translated lifts compose
with the actual group product in the required order. They agree
with its direct lift on their exact triple source and inverse
target, with true quotient representatives and local forms. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowIsotropyCocycle
open Ch30ActualLevelIsotropyLinearization Ch30ActualSameWindowIsotropyOverlap

variable {H E L Y : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
local notation "IE" => 𝓘(ℝ,E)

def ActualSameWindowIsotropyTripleCocycle {x₁ x₂ x₃ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂)
    (C₃ : ActualSeparatedIsotropyLinearization H E x₃) (h k : H)
    (β : Form E L 2) (anchor : L→Y) : Prop :=
  ∃ T S : Diffeomorph IE IE L L ∞,
    (T : L→L)=(fun u=>h•u) ∧ (S : L→L)=(fun u=>k•u) ∧
    (T.trans S : L→L)=(fun u=>(k*h)•u) ∧
    let F := actualIsotropyChartOverlapLift C₁.chart C₂.chart T
    let D := actualIsotropyChartOverlapLift C₁.chart C₃.chart (T.trans S)
    let Q := actualIsotropyTripleOverlapLift C₁.chart C₂.chart C₃.chart T S
    Q.source=C₁.chart.target ∩ (fun z : E=>h•C₁.chart.symm z) ⁻¹' (C₂.neighborhood.carrier:Set L) ∩
      (fun z : E=>(k*h)•C₁.chart.symm z) ⁻¹' (C₃.neighborhood.carrier:Set L) ∧
    Q.target=C₃.chart.target ∩ (fun z : E=>k⁻¹•C₃.chart.symm z) ⁻¹' (C₂.neighborhood.carrier:Set L) ∩
      (fun z : E=>(k*h)⁻¹•C₃.chart.symm z) ⁻¹' (C₁.neighborhood.carrier:Set L) ∧
    Q.source⊆D.source ∧ Q.target⊆D.target ∧
    EqOn (Q : E→E) (D : E→E) Q.source ∧ EqOn (Q.symm : E→E) (D.symm : E→E) Q.target ∧
    EqOn (fun z=>anchor (C₂.chart.symm (F z))) (fun z=>anchor (C₁.chart.symm z)) Q.source ∧
    EqOn (fun z=>anchor (C₃.chart.symm (Q z))) (fun z=>anchor (C₁.chart.symm z)) Q.source ∧
    EqOn (fun z=>anchor (C₁.chart.symm (Q.symm z))) (fun z=>anchor (C₃.chart.symm z)) Q.target ∧
    ActualNativeOverlapFormsEqOn
      (Form.pullback (E:=E) (Q : E→E) (Form.pullback (E:=E) (C₃.chart.symm : E→L) β))
      (Form.pullback (E:=E) (C₁.chart.symm : E→L) β) Q.source ∧
    ActualNativeOverlapFormsEqOn
      (Form.pullback (E:=E) (Q.symm : E→E) (Form.pullback (E:=E) (C₁.chart.symm : E→L) β))
      (Form.pullback (E:=E) (C₃.chart.symm : E→L) β) Q.target ∧
    ∀ (u : C₁.neighborhood.carrier) (v : C₂.neighborhood.carrier) (w : C₃.neighborhood.carrier),
      h•u.val=v.val → k•v.val=w.val →
      C₁.chart u.val∈Q.source ∧ C₃.chart w.val∈Q.target ∧
      F (C₁.chart u.val)=C₂.chart v.val ∧ Q (C₁.chart u.val)=C₃.chart w.val ∧
      D (C₁.chart u.val)=C₃.chart w.val ∧ Q.symm (C₃.chart w.val)=C₁.chart u.val

theorem actual_same_window_isotropy_triple_cocycle {x₁ x₂ x₃ : L}
    (C₁ : ActualSeparatedIsotropyLinearization H E x₁)
    (C₂ : ActualSeparatedIsotropyLinearization H E x₂)
    (C₃ : ActualSeparatedIsotropyLinearization H E x₃) (h k : H)
    (β : Form E L 2) (anchor : L→Y)
    (T S : Diffeomorph IE IE L L ∞)
    (hT : (T : L→L)=fun u=>h•u) (hS : (S : L→L)=fun u=>k•u)
    (hβ : ∀ a : H,Form.pullback (E:=E) (fun u : L=>a•u) β=β)
    (hA : ∀ (a : H) (u : L),anchor (a•u)=anchor u) :
    ActualSameWindowIsotropyTripleCocycle C₁ C₂ C₃ h k β anchor := by
  let F := actualIsotropyChartOverlapLift C₁.chart C₂.chart T
  let G := actualIsotropyChartOverlapLift C₂.chart C₃.chart S
  let D := actualIsotropyChartOverlapLift C₁.chart C₃.chart (T.trans S)
  let Q := actualIsotropyTripleOverlapLift C₁.chart C₂.chart C₃.chart T S
  have hProd (u : L) : S (T u)=(k*h)•u :=
    ((congrArg (fun v : L=>S v) (congrFun hT u)).trans (congrFun hS (h•u))).trans (mul_smul k h u).symm
  have hTS : (T.trans S : L→L)=fun u=>(k*h)•u := funext hProd
  have hSI := actual_overlap_diffeomorph_inverse_is_inv_action k S hS
  have hTSI := actual_overlap_diffeomorph_inverse_is_inv_action (k*h) (T.trans S) hTS
  have hOS : Q.source=C₁.chart.target ∩ (fun z : E=>h•C₁.chart.symm z) ⁻¹' (C₂.neighborhood.carrier:Set L) ∩
      (fun z : E=>(k*h)•C₁.chart.symm z) ⁻¹' (C₃.neighborhood.carrier:Set L) := by
    rw [actual_isotropy_triple_overlap_source]
    have hc : (fun z : E=>S (T (C₁.chart.symm z)))=fun z=>(k*h)•C₁.chart.symm z :=
      funext fun z=>hProd (C₁.chart.symm z)
    rw [hc,hT,C₂.source_eq,C₃.source_eq]
  have hOT : Q.target=C₃.chart.target ∩ (fun z : E=>k⁻¹•C₃.chart.symm z) ⁻¹' (C₂.neighborhood.carrier:Set L) ∩
      (fun z : E=>(k*h)⁻¹•C₃.chart.symm z) ⁻¹' (C₁.neighborhood.carrier:Set L) := by
    rw [actual_isotropy_triple_overlap_target]
    have hc : (fun z : E=>T.symm (S.symm (C₃.chart.symm z)))=fun z=>(k*h)⁻¹•C₃.chart.symm z :=
      funext fun z=>congrFun hTSI (C₃.chart.symm z)
    rw [hc,hSI,C₂.source_eq,C₁.source_eq]
  have hF := actual_isotropy_triple_overlap_forward_cocycle C₁.chart C₂.chart C₃.chart T S
  have hB := actual_isotropy_triple_overlap_inverse_cocycle C₁.chart C₂.chart C₃.chart T S
  have hMiddle : EqOn (fun z=>anchor (C₂.chart.symm (F z))) (fun z=>anchor (C₁.chart.symm z)) Q.source := by
    intro z hz
    rw [actual_isotropy_triple_overlap_source] at hz
    have he : C₂.chart.symm (F z)=T (C₁.chart.symm z) := C₂.chart.left_inv hz.1.2
    exact (congrArg anchor he).trans ((congrArg anchor (congrFun hT _)).trans (hA h _))
  have hEnd : EqOn (fun z=>anchor (C₃.chart.symm (Q z))) (fun z=>anchor (C₁.chart.symm z)) Q.source := by
    intro z hz
    have hc := hF hz
    rw [actual_isotropy_triple_overlap_source] at hz
    have he : C₃.chart.symm (D z)=S (T (C₁.chart.symm z)) := C₃.chart.left_inv hz.2
    exact (congrArg (fun v : E=>anchor (C₃.chart.symm v)) hc).trans
      ((congrArg anchor he).trans ((congrArg anchor (hProd _)).trans (hA (k*h) _)))
  have hReverse : EqOn (fun z=>anchor (C₁.chart.symm (Q.symm z)))
      (fun z=>anchor (C₃.chart.symm z)) Q.target := by
    intro z hz
    exact (hEnd (Q.map_target hz)).symm.trans
      (congrArg (fun v : E=>anchor (C₃.chart.symm v)) (Q.right_inv hz))
  have hP : Form.pullback (E:=E) (T.trans S : L→L) β=β := hTS.symm ▸ hβ (k*h)
  have hPI : Form.pullback (E:=E) ((T.trans S).symm : L→L) β=β := hTSI.symm ▸ hβ ((k*h)⁻¹)
  refine ⟨T,S,hT,hS,hTS,hOS,hOT,
    actual_isotropy_triple_source_subset_direct C₁.chart C₂.chart C₃.chart T S,
    actual_isotropy_triple_target_subset_direct C₁.chart C₂.chart C₃.chart T S,
    hF,hB,hMiddle,hEnd,hReverse,
    actual_isotropy_triple_forward_form_cocycle C₁.chart C₂.chart C₃.chart T S β hP,
    actual_isotropy_triple_inverse_form_cocycle C₁.chart C₂.chart C₃.chart T S β hPI,?_⟩
  intro u v w huv hvw
  have hu : u.val∈C₁.chart.source := C₁.source_eq.symm ▸ u.property
  have hv : v.val∈C₂.chart.source := C₂.source_eq.symm ▸ v.property
  have hw : w.val∈C₃.chart.source := C₃.source_eq.symm ▸ w.property
  obtain ⟨h₁,_,hf,_⟩ := actual_isotropy_overlap_lift_rep C₁.chart C₂.chart T u.val v.val
    hu hv ((congrFun hT _).trans huv)
  obtain ⟨h₂,_,hg,_⟩ := actual_isotropy_overlap_lift_rep C₂.chart C₃.chart S v.val w.val
    hv hw ((congrFun hS _).trans hvw)
  have hi : C₁.chart u.val∈Q.source := by
    change C₁.chart u.val∈F.source ∧ F (C₁.chart u.val)∈G.source
    exact ⟨h₁,hf.symm ▸ h₂⟩
  have he : Q (C₁.chart u.val)=C₃.chart w.val :=
    (congrArg (fun p : E=>G p) hf).trans hg
  exact ⟨hi,he ▸ Q.map_source hi,hf,he,(hF hi).symm.trans he,he ▸ Q.left_inv hi⟩

#print axioms actual_same_window_isotropy_triple_cocycle
end CannasHarness.Smooth.Ch30ActualSameWindowIsotropyCocycle
