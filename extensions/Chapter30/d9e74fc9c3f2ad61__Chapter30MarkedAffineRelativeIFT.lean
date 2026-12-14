import CannasHarness.Chapter30MarkedAffineFirstJetModel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Actual two-sided open affine realization with derivative control

The inverse is smooth at every point of the restricted target. The
restriction uses the open invertibility locus of the actual derivative
and can sit in any prescribed adapted source and target patches.
-/

namespace Cannas.ActualCoisotropicAffine

open Set
open scoped ContDiff Ring

variable {E N₀ N₁ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀] [CompleteSpace N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]

omit [CompleteSpace E] [CompleteSpace N₀] in
private theorem exists_equiv_of_normalized_unit
    (e : (E × N₀) ≃L[ℝ] (E × N₁)) (f : E × N₀ →L[ℝ] E × N₁)
    (h : IsUnit ((e.symm : E × N₁ →L[ℝ] E × N₀).comp f)) :
    ∃ d : (E × N₀) ≃L[ℝ] (E × N₁), (d : E × N₀ →L[ℝ] E × N₁) = f := by
  rcases h with ⟨u,hu⟩
  refine ⟨(ContinuousLinearEquiv.ofUnit u).trans e,?_⟩
  apply ContinuousLinearMap.ext
  intro q
  change e ((u : E × N₀ →L[ℝ] E × N₀) q) = f q
  have hq := congrArg (fun B : E × N₀ →L[ℝ] E × N₀ => B q) hu
  change (u : E × N₀ →L[ℝ] E × N₀) q = e.symm (f q) at hq
  rw [hq, ContinuousLinearEquiv.apply_symm_apply]

theorem exists_markedAffine_open_realization
    (A : E → (E × N₀) ≃L[ℝ] (E × N₁)) {U : Set E} (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : E × N₀ →L[ℝ] E × N₁)) U)
    (hMark : ∀ x ∈ U, ∀ t : E, A x (t,0) = (t,0))
    {x₀ : E} (hx₀ : x₀ ∈ U)
    {S₀ : Set (E × N₀)} {S₁ : Set (E × N₁)}
    (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁) (hxS₀ : (x₀,0) ∈ S₀) (hxS₁ : (x₀,0) ∈ S₁) :
    ∃ e : OpenPartialHomeomorph (E × N₀) (E × N₁),
      (x₀,0) ∈ e.source ∧ (x₀,0) ∈ e.target ∧
      (e : E × N₀ → E × N₁) = markedAffineJet A ∧
      e.source ⊆ ((Prod.fst : E × N₀ → E) ⁻¹' U) ∩ S₀ ∧ e.target ⊆ S₁ ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let F := markedAffineJet A
  let D := (Prod.fst : E × N₀ → E) ⁻¹' U
  have hD : IsOpen D := hU.preimage continuous_fst
  have hF : ContDiffOn ℝ ∞ F D := markedAffineJet_contDiffOn A hA
  have hp : ((x₀,0) : E × N₀) ∈ D := hx₀
  have hF₀ := (hF _ hp).contDiffAt (hD.mem_nhds hp)
  have hd₀ := markedAffineJet_hasFDerivAt_zero A x₀ ((hA x₀ hx₀).contDiffAt (hU.mem_nhds hx₀))
    (hMark x₀ hx₀)
  let e := hF₀.toOpenPartialHomeomorph F hd₀ (by simp)
  have hcoe : (e : E × N₀ → E × N₁) = F := rfl
  have hxe : ((x₀,0) : E × N₀) ∈ e.source := hF₀.mem_toOpenPartialHomeomorph_source hd₀ (by simp)
  let S := (e.source ∩ (D ∩ S₀)) ∩ e ⁻¹' S₁
  have hS : IsOpen S :=
    (e.continuousOn.mono (fun _ (hq : _ ∈ e.source ∩ (D ∩ S₀)) => hq.1)).isOpen_inter_preimage
      (e.open_source.inter (hD.inter hS₀)) hS₁
  let normDeriv : E × N₀ → (E × N₀ →L[ℝ] E × N₀) := fun q =>
    ((A x₀).symm : E × N₁ →L[ℝ] E × N₀).comp (fderiv ℝ F q)
  have hc : ContinuousOn normDeriv S :=
    ((ContinuousLinearMap.compL ℝ (E × N₀) (E × N₁) (E × N₀))
      ((A x₀).symm : E × N₁ →L[ℝ] E × N₀)).continuous.comp_continuousOn
        ((hF.continuousOn_fderiv_of_isOpen hD (by simp)).mono (fun _ (hq : _ ∈ S) => hq.1.2.1))
  let W := S ∩ normDeriv ⁻¹' {L : E × N₀ →L[ℝ] E × N₀ | IsUnit L}
  have hW : IsOpen W := hc.isOpen_inter_preimage hS Units.isOpen
  have hWsub : W ⊆ e.source := fun _ hq => hq.1.1.1
  have hu₀ : normDeriv (x₀,0) = 1 := by
    change ((A x₀).symm : E × N₁ →L[ℝ] E × N₀).comp (fderiv ℝ F (x₀,0)) = 1
    rw [hd₀.fderiv]
    apply ContinuousLinearMap.ext
    intro q
    exact (A x₀).symm_apply_apply q
  have hxp : ((x₀,0) : E × N₀) ∈ W := by
    refine ⟨⟨⟨hxe,hp,hxS₀⟩,?_⟩,?_⟩
    · change e (x₀,0) ∈ S₁
      rw [hcoe]
      change markedAffineJet A (x₀,0) ∈ S₁
      rw [markedAffineJet_onZero]
      exact hxS₁
    · change IsUnit (normDeriv (x₀,0))
      rw [hu₀]
      exact isUnit_one
  let d := e.restrOpen W hW
  have hdsource : d.source = W := by
    change (e.restrOpen W hW).source = W
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.mpr hWsub]
  have hdcoe : (d : E × N₀ → E × N₁) = F := rfl
  have hd₁ : d.source ⊆ D ∩ S₀ := by
    rw [hdsource]
    exact fun _ hq => hq.1.1.2
  have hstart : (x₀,0) ∈ d.source := hdsource.symm ▸ hxp
  refine ⟨d,hstart,?_,hdcoe,hd₁,?_,?_,?_⟩
  · have h := d.map_source hstart
    rw [hdcoe] at h
    change markedAffineJet A (x₀,0) ∈ d.target at h
    rwa [markedAffineJet_onZero] at h
  · intro y hy
    let q := d.symm y
    have hq : q ∈ d.source := d.map_target hy
    rw [hdsource] at hq
    have h : e q ∈ S₁ := hq.1.2
    have he : e q = y := d.right_inv hy
    rwa [he] at h
  · rw [hdcoe]
    exact hF.mono (fun _ hq => (hd₁ hq).1)
  · intro y hy
    let q := d.symm y
    have hq : q ∈ d.source := d.map_target hy
    have hFD := (hF _ (hd₁ hq).1).contDiffAt (hD.mem_nhds (hd₁ hq).1)
    have hq' : q ∈ W := hdsource ▸ hq
    have hu : IsUnit (normDeriv q) := hq'.2
    obtain ⟨L,hL⟩ := exists_equiv_of_normalized_unit (A x₀) (fderiv ℝ F q) hu
    have hqD : HasFDerivAt d (L : E × N₀ →L[ℝ] E × N₁) q := by
      rw [hdcoe,hL]
      exact (hFD.differentiableAt (by simp)).hasFDerivAt
    have hqC : ContDiffAt ℝ ∞ d q := by
      rw [hdcoe]
      exact hFD
    exact (d.contDiffAt_symm hy hqD hqC).contDiffWithinAt

end Cannas.ActualCoisotropicAffine
