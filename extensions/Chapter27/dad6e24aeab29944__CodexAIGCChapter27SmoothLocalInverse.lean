import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section

attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup

namespace CannasHarness.Chapter27SmoothLocalInverse

open Set Filter
open scoped Topology ContDiff ENat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Restrict a partial homeomorphism so both maps are smooth on the entire
restricted domains, rather than only smooth at one center. -/
theorem smooth_restriction (e : OpenPartialHomeomorph E E) (U : Set E) (ho : IsOpen U)
    (h : ContDiffOn ℝ ∞ e U) (x : E) (hx : x ∈ e.source) (hxU : x ∈ U)
    (hu : IsUnit (fderiv ℝ e x)) :
    ∃ r : OpenPartialHomeomorph E E, x ∈ r.source ∧ r.source ⊆ e.source ∩ U ∧
      (r : E → E) = e ∧ (r.symm : E → E) = e.symm ∧
      ContDiffOn ℝ ∞ r r.source ∧ ContDiffOn ℝ ∞ r.symm r.target := by
  let V : Set E := U ∩ (fderiv ℝ e) ⁻¹' {T : E →L[ℝ] E | IsUnit T}
  have hUn : IsOpen {T : E →L[ℝ] E | IsUnit T} := Units.isOpen
  have hc : ContinuousOn (fderiv ℝ e) U := h.continuousOn_fderiv_of_isOpen ho (by simp)
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact inter_mem (ho.mem_nhds hy.1)
      (((hc y hy.1).continuousAt (ho.mem_nhds hy.1)).tendsto (hUn.mem_nhds hy.2))
  let r := e.restrOpen V hV
  refine ⟨r, ⟨hx,hxU,hu⟩, fun _ hy ↦ ⟨hy.1,hy.2.1⟩, rfl, rfl, ?_, ?_⟩
  · exact h.mono (fun _ hy ↦ hy.2.1)
  · intro y hy
    have hys := r.map_target hy
    have hAt := h.contDiffAt (ho.mem_nhds hys.2.1)
    obtain ⟨u, uh⟩ := hys.2.2
    let eqv : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit u
    have hdf : HasFDerivAt r (eqv : E →L[ℝ] E) (r.symm y) := by
      change HasFDerivAt e (u : E →L[ℝ] E) (e.symm y)
      rw [uh]
      exact (hAt.differentiableAt (by simp)).hasFDerivAt
    exact (r.contDiffAt_symm hy hdf hAt).contDiffWithinAt

/-- An invertible derivative at the center gives a genuine smooth partial
inverse on an open neighborhood on which the original function is smooth. -/
theorem smooth_local_inverse (f : E → E) (U : Set E) (ho : IsOpen U)
    (x : E) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (d : E ≃L[ℝ] E) (hd : HasFDerivAt f (d : E →L[ℝ] E) x) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧ e.source ⊆ U ∧
      (e : E → E) = f ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let h := hf.contDiffAt (ho.mem_nhds hx)
  let hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := h.toOpenPartialHomeomorph f hd hn
  have hxe : x ∈ e.source := h.mem_toOpenPartialHomeomorph_source hd hn
  have hunit : IsUnit (fderiv ℝ e x) := by
    change IsUnit (fderiv ℝ f x)
    rw [hd.fderiv]
    exact ⟨d.toUnit, rfl⟩
  obtain ⟨r, hr, hsub, heq, _, hs, ht⟩ :=
    smooth_restriction e U ho hf x hxe hx hunit
  exact ⟨r,hr,fun _ hy ↦ (hsub hy).2,heq,hs,ht⟩

end CannasHarness.Chapter27SmoothLocalInverse
