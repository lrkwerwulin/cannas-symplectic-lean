import CannasHarness.Chapter30ActualIsotropyTripleOverlapDomains
import CannasHarness.Chapter30ActualOpenOverlapFormGerms

/-! The same signed slice form is transported on the exact triple
open subsets. Compare the composite and direct maps as native
germs before taking their pullbacks; no global chart regularity
is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2750000
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowIsotropyCocycle
open Ch30ActualSameWindowIsotropyOverlap

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L]
variable (C₁ C₂ C₃ : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) L E ∞)
  (T S : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) L L ∞) (β : Form E L 2)

theorem actual_isotropy_triple_forward_form_cocycle
    (hβ : Form.pullback (E:=E) (T.trans S : L→L) β=β) :
    let Q := actualIsotropyTripleOverlapLift (E:=E) (L:=L) C₁ C₂ C₃ T S
    ActualNativeOverlapFormsEqOn
      (Form.pullback (E:=E) (Q : E→E) (Form.pullback (E:=E) (C₃.symm : E→L) β))
      (Form.pullback (E:=E) (C₁.symm : E→L) β) Q.source := by
  let Q := actualIsotropyTripleOverlapLift C₁ C₂ C₃ T S
  let D := actualIsotropyChartOverlapLift C₁ C₃ (T.trans S)
  let β₃ : Form E E 2 := Form.pullback (E:=E) (C₃.symm : E→L) β
  change ActualNativeOverlapFormsEqOn (Form.pullback (E:=E) (Q : E→E) β₃)
    (Form.pullback (E:=E) (C₁.symm : E→L) β) Q.source
  intro p hp
  have he : (Q : E→E)=ᶠ[𝓝 p](D : E→E) :=
    Filter.eventuallyEq_of_mem (Q.open_source.mem_nhds hp)
      (fun _ hv=>actual_isotropy_triple_overlap_forward_cocycle C₁ C₂ C₃ T S hv)
  exact (actual_overlap_form_pullback_eq_of_germ Q D p β₃ he).trans
    (actual_overlap_transition_pulls_back_local_form C₁ C₃ (T.trans S) β hβ p
      (actual_isotropy_triple_source_subset_direct C₁ C₂ C₃ T S hp))

theorem actual_isotropy_triple_inverse_form_cocycle
    (hβ : Form.pullback (E:=E) ((T.trans S).symm : L→L) β=β) :
    let Q := actualIsotropyTripleOverlapLift (E:=E) (L:=L) C₁ C₂ C₃ T S
    ActualNativeOverlapFormsEqOn
      (Form.pullback (E:=E) (Q.symm : E→E) (Form.pullback (E:=E) (C₁.symm : E→L) β))
      (Form.pullback (E:=E) (C₃.symm : E→L) β) Q.target := by
  let Q := actualIsotropyTripleOverlapLift C₁ C₂ C₃ T S
  let D := actualIsotropyChartOverlapLift C₁ C₃ (T.trans S)
  let β₁ : Form E E 2 := Form.pullback (E:=E) (C₁.symm : E→L) β
  change ActualNativeOverlapFormsEqOn (Form.pullback (E:=E) (Q.symm : E→E) β₁)
    (Form.pullback (E:=E) (C₃.symm : E→L) β) Q.target
  intro p hp
  have he : (Q.symm : E→E)=ᶠ[𝓝 p](D.symm : E→E) :=
    Filter.eventuallyEq_of_mem (Q.open_target.mem_nhds hp)
      (fun _ hv=>actual_isotropy_triple_overlap_inverse_cocycle C₁ C₂ C₃ T S hv)
  exact (actual_overlap_form_pullback_eq_of_germ Q.symm D.symm p β₁ he).trans
    (actual_overlap_inverse_pulls_back_local_form C₁ C₃ (T.trans S) β hβ p
      (actual_isotropy_triple_target_subset_direct C₁ C₂ C₃ T S hp))

#print axioms actual_isotropy_triple_forward_form_cocycle
#print axioms actual_isotropy_triple_inverse_form_cocycle
end CannasHarness.Smooth.Ch30ActualSameWindowIsotropyCocycle
