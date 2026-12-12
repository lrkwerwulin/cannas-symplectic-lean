import CannasHarness.Chapter05OriginalChiAnnulus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05OriginalArcSmoothInverse

/-- Genuine linear tangent projection fixed at the ORIGINAL parameter a. -/
def tangentProjection (χ:ℝ→ℂ) (a:ℝ):ℂ→L[ℝ]ℝ := innerSL ℝ (deriv χ a)

def projectedParameter (χ:ℝ→ℂ) (a:ℝ) (s:ℝ):ℝ := tangentProjection χ a (χ s)

theorem projectedParameter_smooth (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (a:ℝ):
    ContDiff ℝ ∞ (projectedParameter χ a) := (tangentProjection χ a).contDiff.comp hχ

/-- Unit arclength speed gives derivative ONE, no curvature/nonzero
Jacobian hypothesis or local inverse witness supplied. -/
theorem projectedParameter_derivative_one (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ)
    (hu:∀s,‖deriv χ s‖=1) (a:ℝ):HasDerivAt (projectedParameter χ a) 1 a := by
  have h:HasDerivAt (projectedParameter χ a) (tangentProjection χ a (deriv χ a)) a:=
    (tangentProjection χ a).hasFDerivAt.comp_hasDerivAt a (hχ.differentiable (by simp) a).hasDerivAt
  change HasDerivAt (projectedParameter χ a) (inner ℝ (deriv χ a) (deriv χ a)) a at h
  rw [real_inner_self_eq_norm_sq,hu a,one_pow] at h
  exact h

/-- An ACTUAL local smooth inverse for the original arclength parameter:
project the ambient plane to the true tangent line and apply the genuine
native IFT with derivative one. Valid even for multi-covered curves; NO
one-turn identification or curve inverse is a premise. The inverse is
C-infinity at the original point; no global smooth atlas claim. -/
theorem exists_original_arc_local_smooth_inverse (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ)
    (hu:∀s,‖deriv χ s‖=1) (a:ℝ):
    ∃e:OpenPartialHomeomorph ℝ ℝ,
      (∀s,e s=projectedParameter χ a s) ∧ a∈e.source ∧ projectedParameter χ a a∈e.target ∧
      ContDiffAt ℝ ∞ e.symm (projectedParameter χ a a) ∧
      ContDiffAt ℝ ∞ (fun z:ℂ => e.symm (tangentProjection χ a z)) (χ a) ∧
      (∀s,s∈e.source → e.symm (tangentProjection χ a (χ s))=s) ∧
      (∀r,r∈e.target → tangentProjection χ a (χ (e.symm r))=r) := by
  have hf:=projectedParameter_smooth χ hχ a
  have hd:HasFDerivAt (projectedParameter χ a) (ContinuousLinearEquiv.refl ℝ ℝ).toContinuousLinearMap a:=by
    rw [hasFDerivAt_iff_hasDerivAt]
    exact projectedParameter_derivative_one χ hχ hu a
  let e:=hf.contDiffAt.toOpenPartialHomeomorph (projectedParameter χ a) hd (by simp)
  have hsi:ContDiffAt ℝ ∞ e.symm (projectedParameter χ a a):=
    hf.contDiffAt.to_localInverse hd (by simp)
  refine ⟨e,fun _ => rfl,hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),
    hf.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd (by simp),hsi,?_,?_,?_⟩
  · exact hsi.comp (χ a) (tangentProjection χ a).contDiff.contDiffAt
  · intro s hs
    exact e.left_inv hs
  · intro r hr
    exact e.right_inv hr

/-- The local ambient recovery function actually recovers every original
parameter in a native open neighbourhood; only smoothness AT χ(a) is
claimed, not a supplied global inverse or whole boundary atlas. -/
theorem exists_local_original_parameter_recovery (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ)
    (hu:∀s,‖deriv χ s‖=1) (a:ℝ):
    ∃U:Set ℝ,IsOpen U ∧ a∈U ∧ ∃ψ:ℂ→ℝ,ContDiffAt ℝ ∞ ψ (χ a) ∧
      ∀s,s∈U → ψ (χ s)=s := by
  obtain ⟨e,_,ha,_,_,hψ,hl,_⟩:=exists_original_arc_local_smooth_inverse χ hχ hu a
  exact ⟨e.source,e.open_source,ha,(fun z => e.symm (tangentProjection χ a z)),hψ,hl⟩

/-- Shrink the ACTUAL IFT chart to where its actual scalar derivative
is nonzero. Both directions are then C-infinity on their WHOLE native
open domains, not only at the centre. No inverse/chart is an input. -/
theorem exists_original_arc_full_smooth_chart (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ)
    (hu:∀s,‖deriv χ s‖=1) (a:ℝ):
    ∃E:OpenPartialHomeomorph ℝ ℝ,
      (∀s,E s=projectedParameter χ a s) ∧ a∈E.source ∧ projectedParameter χ a a∈E.target ∧
      ContDiffOn ℝ ∞ E E.source ∧ ContDiffOn ℝ ∞ E.symm E.target ∧
      ∀s,s∈E.source → E.symm (tangentProjection χ a (χ s))=s := by
  obtain ⟨e,he,ha,_,_,_,_,_⟩:=exists_original_arc_local_smooth_inverse χ hχ hu a
  have heq:(e:ℝ→ℝ)=projectedParameter χ a:=funext he
  have hf:=projectedParameter_smooth χ hχ a
  let S:Set ℝ:={s | deriv (projectedParameter χ a) s≠0}
  have hS:IsOpen S:=isOpen_ne.preimage (hf.continuous_deriv (by simp))
  have haS:a∈S:=by
    change deriv (projectedParameter χ a) a≠0
    rw [(projectedParameter_derivative_one χ hχ hu a).deriv]
    norm_num
  let E:=e.restrOpen S hS
  have hE:(E:ℝ→ℝ)=projectedParameter χ a:=heq
  have haE:a∈E.source:=⟨ha,haS⟩
  have htE:projectedParameter χ a a∈E.target:=by rw [←hE];exact E.map_source haE
  refine ⟨E,fun s => congrFun hE s,haE,htE,?_,?_,?_⟩
  · rw [hE]
    exact hf.contDiffOn
  · intro r hr
    have hsrc:E.symm r∈E.source:=E.map_target hr
    have hn:deriv (projectedParameter χ a) (E.symm r)≠0:=hsrc.2
    have hd:HasDerivAt E (deriv (projectedParameter χ a) (E.symm r)) (E.symm r):=by
      rw [hE]
      exact (hf.differentiable (by simp) _).hasDerivAt
    have hC:ContDiffAt ℝ ∞ E (E.symm r):=by rw [hE];exact hf.contDiffAt
    exact (E.contDiffAt_symm_deriv hn hr hd hC).contDiffWithinAt
  · intro s hs
    change E.symm (projectedParameter χ a s)=s
    rw [←congrFun hE s]
    exact E.left_inv hs

/-- Actual ambient C-infinity inverse on a native OPEN plane window
around χ(a), recovering χ's parameter on a native OPEN source arc. -/
theorem exists_open_smooth_original_parameter_recovery (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ)
    (hu:∀s,‖deriv χ s‖=1) (a:ℝ):
    ∃U:Set ℝ,IsOpen U ∧ a∈U ∧ ∃W:Set ℂ,IsOpen W ∧ χ a∈W ∧ ∃ψ:ℂ→ℝ,
      ContDiffOn ℝ ∞ ψ W ∧ ∀s,s∈U → χ s∈W ∧ ψ (χ s)=s := by
  obtain ⟨E,hE,ha,hat,_,hsm,hl⟩:=exists_original_arc_full_smooth_chart χ hχ hu a
  let W:Set ℂ:=(tangentProjection χ a) ⁻¹' E.target
  have hW:IsOpen W:=E.open_target.preimage (tangentProjection χ a).continuous
  have hψ:ContDiffOn ℝ ∞ (fun z:ℂ => E.symm (tangentProjection χ a z)) W:=
    hsm.comp (tangentProjection χ a).contDiff.contDiffOn (fun _ h => h)
  refine ⟨E.source,E.open_source,ha,W,hW,hat,(fun z => E.symm (tangentProjection χ a z)),hψ,?_⟩
  intro s hs
  refine ⟨?_,hl s hs⟩
  change projectedParameter χ a s∈E.target
  rw [←hE s]
  exact E.map_source hs

#print axioms projectedParameter_smooth
#print axioms projectedParameter_derivative_one
#print axioms exists_original_arc_local_smooth_inverse
#print axioms exists_local_original_parameter_recovery
#print axioms exists_original_arc_full_smooth_chart
#print axioms exists_open_smooth_original_parameter_recovery
end CannasHarness.Smooth.Ch05OriginalArcSmoothInverse
