import CannasHarness.CodexAIGCChapter27UnconditionalLipschitzSquare

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27ChosenSquareBranch

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem existsBranch (q : V →L[ℝ] V →L[ℝ] V) (d : V)
    (hl : ∀ w, q d w = w) (hr : ∀ w, q w d = w) :
    ∃ e : OpenPartialHomeomorph V V, d ∈ e.source ∧ d ∈ e.target ∧
      (∀ x, e x = q x x) ∧
      ∀ x ∈ e.target, ∀ y ∈ e.target, ‖e.symm x - e.symm y‖ ≤ ‖x - y‖ :=
  Ch27UnconditionalLipschitzSquare.exists_lipschitz_square_inverse q d hl hr

/-- A named branch with all the later properties referring to the same choice. -/
noncomputable def branch (q : V →L[ℝ] V →L[ℝ] V) (d : V)
    (hl : ∀ w, q d w = w) (hr : ∀ w, q w d = w) : OpenPartialHomeomorph V V := Classical.choose (existsBranch q d hl hr)

theorem branch_mem_target (q : V →L[ℝ] V →L[ℝ] V) (d : V)
    (hl : ∀ w, q d w = w) (hr : ∀ w, q w d = w) : d ∈ (branch q d hl hr).target :=
  (Classical.choose_spec (existsBranch q d hl hr)).2.1

theorem branch_symm_center (q : V →L[ℝ] V →L[ℝ] V) (d : V)
    (hl : ∀ w, q d w = w) (hr : ∀ w, q w d = w) : (branch q d hl hr).symm d = d := by
  have h := Classical.choose_spec (existsBranch q d hl hr)
  have hd : branch q d hl hr d = d := (h.2.2.1 d).trans (hl d)
  simpa only [hd] using (branch q d hl hr).left_inv h.1

theorem branch_root_spec (q : V →L[ℝ] V →L[ℝ] V) (d : V)
    (hl : ∀ w, q d w = w) (hr : ∀ w, q w d = w) (A : V) (hA : A ∈ (branch q d hl hr).target) :
    q ((branch q d hl hr).symm A) ((branch q d hl hr).symm A) = A := by
  have h := (Classical.choose_spec (existsBranch q d hl hr)).2.2.1
  exact (h ((branch q d hl hr).symm A)).symm.trans ((branch q d hl hr).right_inv hA)

theorem branch_norm_sub_le (q : V →L[ℝ] V →L[ℝ] V) (d : V)
    (hl : ∀ w, q d w = w) (hr : ∀ w, q w d = w) (A B : V)
    (hA : A ∈ (branch q d hl hr).target) (hB : B ∈ (branch q d hl hr).target) :
    ‖(branch q d hl hr).symm A - (branch q d hl hr).symm B‖ ≤ ‖A - B‖ :=
  (Classical.choose_spec (existsBranch q d hl hr)).2.2.2 A hA B hB

end CannasHarness.Smooth.Ch27ChosenSquareBranch
