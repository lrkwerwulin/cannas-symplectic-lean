import CannasHarness.Chapter19CompactPositiveHessianTube
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Variation.Ch19OriginalLegendreUniformConstants
open Ch19ActualFirstVariation Ch19ActualVariationByParts Ch19UniformHessianLocalMinimum Ch19CompactPositiveHessianTube
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Exact ORIGINAL velocity Hessian equals the actual pure velocity block
of the full native Frechet Hessian. Both derivatives are computed with
genuine chart-domain conditions, not a supplied block-identification. -/
theorem original_velocity_hessian_eq_full (U : Set A) (F : A × A → ℝ)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (x v u : A) (hx : x ∈ U) :
    Legendre.hessianQuadratic (fun w : A => F (x, w)) v u =
      (fderiv ℝ (fderiv ℝ F) (x, v) (0, u)) (0, u) := by
  let I := ContinuousLinearMap.inr ℝ A A
  have hdg : (fderiv ℝ (fun w : A => F (x, w))) = fun w : A => (fderiv ℝ F (x, w)).comp I := by
    funext w
    have hp : (x, w) ∈ U ×ˢ (univ : Set A) := ⟨hx, mem_univ _⟩
    have hd := ((hF.differentiableOn (by simp)) _ hp).differentiableAt ((hU.prod isOpen_univ).mem_nhds hp)
    exact velocityCovector_eq_full F (x, w) hd
  have hI : HasFDerivAt (fun w : A => (x, w)) I v := by
    simpa only [I, ContinuousLinearMap.inr, Function.comp_def, id_eq] using!
      (hasFDerivAt_const (𝕜 := ℝ) x v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v)
  have hp : (x, v) ∈ U ×ˢ (univ : Set A) := ⟨hx, mem_univ _⟩
  have hF2 : ContDiffOn ℝ ∞ (fderiv ℝ F) (U ×ˢ (univ : Set A)) := hF.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)
  have hD := ((hF2.differentiableOn (by simp)) _ hp).differentiableAt ((hU.prod isOpen_univ).mem_nhds hp)
  have hc := hD.hasFDerivAt.comp v hI
  have he := hc.clm_comp (hasFDerivAt_const (𝕜 := ℝ) I v)
  unfold Legendre.hessianQuadratic
  rw [hdg]
  change (fderiv ℝ (fun w : A => (fderiv ℝ F (x, w)).comp I) v) u u = _
  have hdeq := he.fderiv
  simp only [Function.comp_def] at hdeq
  rw [hdeq]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, zero_apply,
    map_zero, zero_add, I, ContinuousLinearMap.inr_apply]

variable [FiniteDimensional ℝ A]

/-- ORIGINAL pointwise Legendre.HessianPositive and actual smoothness on
an open coordinate region genuinely construct the true UNIFORM native
phase-tube constants along the original smooth compact-time path. No
uniform operator/positivity estimate is an assumption. -/
theorem original_legendre_constructs_uniform_constants (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hpos : ∀ x ∈ U, Legendre.HessianPositive (fun v : A => F (x, v)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) :
    ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 ≤ C ∧ UniformPhaseHessianLower F γ a b δ m C := by
  let K := (phase γ a b) '' Icc a b
  let H := fun z : A × A => fderiv ℝ (fderiv ℝ F) z
  have hphase := phase_contDiffOn γ a b hab hγ.1
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hphase.continuousOn
  have hsub : K ⊆ U ×ˢ (univ : Set A) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hγ.2.1 ht, mem_univ _⟩
  have hF1 : ContDiffOn ℝ ∞ (fderiv ℝ F) (U ×ˢ (univ : Set A)) := hF.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)
  have hHsmooth : ContDiffOn ℝ ∞ H (U ×ˢ (univ : Set A)) := hF1.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)
  have hH : ∀ x ∈ K, ContinuousAt H x := fun x hx => hHsmooth.continuousOn.continuousAt ((hU.prod isOpen_univ).mem_nhds (hsub hx))
  have hpositive : ∀ z ∈ K, ∀ v : A, v ≠ 0 → 0 < H z (0, v) (0, v) := by
    intro z hz v hv
    have hp := (hpos z.1 (hsub hz).1).2 z.2 v hv
    rw [original_velocity_hessian_eq_full U F hU hF z.1 z.2 v (hsub hz).1] at hp
    exact hp
  obtain ⟨δ, m, C, hδ, hm, hC, hbound⟩ := compact_positive_velocity_uniform_tube K hK H hH hpositive
  refine ⟨δ, m, C, hδ, hm, hC, ?_⟩
  intro t ht z hz u v
  exact hbound (phase γ a b t) ⟨t, ht, rfl⟩ z hz u v

#print axioms original_velocity_hessian_eq_full
#print axioms original_legendre_constructs_uniform_constants
end CannasHarness.Variation.Ch19OriginalLegendreUniformConstants
