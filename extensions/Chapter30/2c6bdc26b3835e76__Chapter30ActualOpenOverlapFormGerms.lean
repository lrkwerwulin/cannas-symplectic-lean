import CannasHarness.Chapter30ActualIsotropyChartOverlapLift
import CannasHarness.CodexAIGCChapter01Manifold

/-! Native form naturality is used only at points of the actual
open overlap. It uses differentiability there and equality of
germs there, never a fake global smoothness of a totalized chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSameWindowIsotropyOverlap

section Germs
variable {E X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
  [TopologicalSpace Z] [ChartedSpace E Z]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_overlap_form_pullback_comp_at {k : ℕ}
    (f : X→Y) (g : Y→Z) (p : X) (A : Form E Z k)
    (hf : MDifferentiableAt IE IE f p) (hg : MDifferentiableAt IE IE g (f p)) :
    (Form.pullback (E:=E) f (Form.pullback (E:=E) g A)) p=
      (Form.pullback (E:=E) (g∘f) A) p := by
  apply ContinuousAlternatingMap.ext
  intro v
  change A (g (f p)) ((mfderiv IE IE g (f p) : E→L[ℝ]E) ∘ (mfderiv IE IE f p : E→L[ℝ]E) ∘ v)=
    A (g (f p)) ((mfderiv IE IE (g∘f) p : E→L[ℝ]E) ∘ v)
  rw [mfderiv_comp p hg hf]
  rfl

omit [TopologicalSpace Z] [ChartedSpace E Z] in
theorem actual_overlap_form_pullback_eq_of_germ {k : ℕ}
    (f g : X→Y) (p : X) (A : Form E Y k) (h : f=ᶠ[𝓝 p]g) :
    (Form.pullback (E:=E) f A) p=(Form.pullback (E:=E) g A) p := by
  apply ContinuousAlternatingMap.ext
  intro v
  change A (f p) ((mfderiv IE IE f p : E→L[ℝ]E)∘v)=
    A (g p) ((mfderiv IE IE g p : E→L[ℝ]E)∘v)
  rw [h.eq_of_nhds,h.mfderiv_eq (I:=IE) (I':=IE)]
end Germs

/-- Equality of the two native (point-dependent) form fibers on the exact open. -/
def ActualNativeOverlapFormsEqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Form E E 2) (U : Set E) : Prop :=
  ∀ p ∈ U,A p=B p

section Overlap
variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L]
local notation "IE" => 𝓘(ℝ,E)
variable (C₁ C₂ : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) L E ∞)
  (T : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) L L ∞)
  (β : Form E L 2)

theorem actual_overlap_transition_pulls_back_local_form
    (hβ : Form.pullback (E:=E) (T : L→L) β=β) :
    let Q := actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T
    ActualNativeOverlapFormsEqOn (Form.pullback (E:=E) (Q : E→E) (Form.pullback (E:=E) (C₂.symm : E→L) β))
      (Form.pullback (E:=E) (C₁.symm : E→L) β) Q.source := by
  let Q := actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T
  change ActualNativeOverlapFormsEqOn
    (Form.pullback (E:=E) (Q : E→E) (Form.pullback (E:=E) (C₂.symm : E→L) β))
    (Form.pullback (E:=E) (C₁.symm : E→L) β) Q.source
  intro p hp
  have hp₁ : p∈C₁.target := by
    have hx := hp
    rw [actual_isotropy_overlap_lift_source] at hx
    exact hx.1
  have hp₂ : Q p∈C₂.target := by
    have hx := Q.map_source hp
    rw [actual_isotropy_overlap_lift_target] at hx
    exact hx.1
  have hg : (C₂.symm : E→L)∘Q=ᶠ[𝓝 p](T : L→L)∘(C₁.symm : E→L) := by
    refine Filter.eventuallyEq_of_mem (Q.open_source.mem_nhds hp) (fun v hv=>?_ )
    rw [actual_isotropy_overlap_lift_source] at hv
    exact C₂.left_inv hv.2
  calc
    (Form.pullback (E:=E) (Q : E→E) (Form.pullback (E:=E) (C₂.symm : E→L) β)) p =
        (Form.pullback (E:=E) ((C₂.symm : E→L)∘Q) β) p :=
      actual_overlap_form_pullback_comp_at Q C₂.symm p β
        (Q.mdifferentiableAt (by simp) hp) (C₂.symm.mdifferentiableAt (by simp) hp₂)
    _ = (Form.pullback (E:=E) ((T : L→L)∘(C₁.symm : E→L)) β) p :=
      actual_overlap_form_pullback_eq_of_germ _ _ p β hg
    _ = (Form.pullback (E:=E) (C₁.symm : E→L) (Form.pullback (E:=E) (T : L→L) β)) p :=
      (actual_overlap_form_pullback_comp_at C₁.symm T p β
        (C₁.symm.mdifferentiableAt (by simp) hp₁) (T.contMDiff.mdifferentiableAt (by simp))).symm
    _ = (Form.pullback (E:=E) (C₁.symm : E→L) β) p := by rw [hβ]

theorem actual_overlap_inverse_pulls_back_local_form
    (hβ : Form.pullback (E:=E) (T.symm : L→L) β=β) :
    let Q := actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T
    ActualNativeOverlapFormsEqOn (Form.pullback (E:=E) (Q.symm : E→E) (Form.pullback (E:=E) (C₁.symm : E→L) β))
      (Form.pullback (E:=E) (C₂.symm : E→L) β) Q.target := by
  let Q := actualIsotropyChartOverlapLift (E:=E) (L:=L) C₁ C₂ T
  change ActualNativeOverlapFormsEqOn
    (Form.pullback (E:=E) (Q.symm : E→E) (Form.pullback (E:=E) (C₁.symm : E→L) β))
    (Form.pullback (E:=E) (C₂.symm : E→L) β) Q.target
  intro p hp
  exact actual_overlap_transition_pulls_back_local_form C₂ C₁ T.symm β hβ p
    ((actual_isotropy_overlap_lift_symm_source C₁ C₂ T p).mpr hp)
end Overlap

#print axioms actual_overlap_form_pullback_comp_at
#print axioms actual_overlap_form_pullback_eq_of_germ
#print axioms actual_overlap_transition_pulls_back_local_form
#print axioms actual_overlap_inverse_pulls_back_local_form
end CannasHarness.Smooth.Ch30ActualSameWindowIsotropyOverlap
