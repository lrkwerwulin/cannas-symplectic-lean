import CannasHarness.CodexAIGCChapter27LipschitzActionChart

set_option autoImplicit false
open Set Topology
namespace CannasHarness.Smooth.Ch27LipschitzActionHomeomorph

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The normalized operator coefficient gives an actual fiber-preserving
chart around the zero section, with inverse preserving the first coordinate
on its true target. -/
theorem exists_actionChart (a : E × V → V →L[ℝ] V) (u : E) (r L : ℝ)
    (hr : 0 < r) (hL : 0 ≤ L) (ha : a (u, 0) = ContinuousLinearMap.id ℝ V)
    (hlip : ∀ x ∈ Metric.ball (u, 0) r, ∀ y ∈ Metric.ball (u, 0) r,
      ‖a x - a y‖ ≤ L * ‖x - y‖) :
    ∃ e : OpenPartialHomeomorph (E × V) (E × V),
      (u, 0) ∈ e.source ∧ (u, 0) ∈ e.target ∧
      (∀ x : E × V, e x = (x.1, a x x.2)) ∧
      (∀ b : E, e (b, 0) = (b, 0)) ∧
      ∀ y ∈ e.target, (e.symm y).1 = y.1 := by
  let F : E × V → E × V := fun x ↦ (x.1, a x x.2)
  have h : HasStrictFDerivAt F
      ((ContinuousLinearEquiv.refl ℝ (E × V)) : (E × V) →L[ℝ] (E × V)) (u, 0) :=
    Ch27LipschitzActionChart.actionChart_hasStrictFDerivAt a u r L hr hL ha hlip
  let e := h.toOpenPartialHomeomorph F
  have hs : (u, 0) ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  have he (x : E × V) : e x = (x.1, a x x.2) := rfl
  have hz (b : E) : e (b, 0) = (b, 0) := by rw [he]; simp
  refine ⟨e, hs, hz u ▸ e.mapsTo hs, he, hz, ?_⟩
  intro y hy
  have ht : ((e.symm y).1, a (e.symm y) (e.symm y).2) = y :=
    (he (e.symm y)).symm.trans (e.right_inv hy)
  have hf := congrArg (fun z : E × V ↦ z.1) ht
  exact hf

end CannasHarness.Smooth.Ch27LipschitzActionHomeomorph
