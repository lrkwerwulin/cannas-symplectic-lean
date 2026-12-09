import CannasHarness.CodexAIGCUnnumbered26
import CannasHarness.CodexAIGCChapter26ComomentConverse

/-! Cannas §26.4, physical PDF 175 / printed 167, unnumbered corollary
of the proof of Theorem 26.5 (author-PDF text lines 9803–9810). -/
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth
open Ch21Adjoint Ch25Curvature Ch26HamiltonianExact

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private abbrev coefficient (c : D →L[ℝ] ℝ) (Y : D) (g : G) : ℝ := c (adjointCLM (D := D) g Y)

omit [FiniteDimensional ℝ D] in
private theorem coeff_smooth (c : D →L[ℝ] ℝ) (Y : D) :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ (coefficient (G := G) c Y) :=
  c.contMDiff.comp ((ContinuousLinearMap.apply ℝ D Y).contMDiff.comp connectionAdjointCLM_contMDiff)

omit [FiniteDimensional ℝ D] in
private theorem coeff_curve_deriv (c : D →L[ℝ] ℝ) (X Y : D) :
    HasDerivAt (coefficient (G := G) c Y ∘ unitVelocityCurve (G := G) X)
      (c (lieBracketAtUnit (G := G) X Y)) 0 := by
  have hd : HasDerivAt (fun t => adjointCLM (D := D) (unitVelocityCurve (G := G) X t) Y)
      (lieBracketAtUnit (G := G) X Y) 0 := by
    rw [← connectionAdjointDifferential_eq_lieBracketAtUnit (G := G)]
    exact connectionAdjoint_curve_eval_hasDerivAt X Y
  exact c.hasFDerivAt.comp_hasDerivAt 0 hd

omit [FiniteDimensional ℝ D] in
private theorem coeff_mfderiv_one (c : D →L[ℝ] ℝ) (X Y : D) :
    mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) (coefficient (G := G) c Y) 1 X =
      c (lieBracketAtUnit (G := G) X Y) := by
  let γ := unitVelocityCurve (G := G) X
  let H := coefficient (G := G) c Y
  have hγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 :=
    (unitVelocityCurve_smoothAt X).mdifferentiableAt (by simp)
  have hH := (coeff_smooth (G := G) c Y).mdifferentiableAt (by simp) (x := γ 0)
  have he := mfderiv_comp 0 hH hγ
  rw [mfderiv_eq_fderiv] at he
  have hev := DFunLike.congr_fun he (1 : ℝ)
  change fderiv ℝ (H ∘ γ) 0 1 =
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) H (γ 0)) ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0) (1 : ℝ)) at hev
  rw [unitVelocityCurve_derivative X] at hev
  let d : G → D →L[ℝ] ℝ := fun g => mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) H g
  change fderiv ℝ (H ∘ γ) 0 1 = d (γ 0) X at hev
  have hz : γ 0 = 1 := unitVelocityCurve_zero X
  rw [hz] at hev
  change d 1 X = _
  rw [← hev]
  rw [(coeff_curve_deriv (G := G) c X Y).hasFDerivAt.fderiv]
  simp

omit [FiniteDimensional ℝ D] in
private theorem coeff_mul (c : D →L[ℝ] ℝ) (Y : D) (a g : G) :
    coefficient c Y (a*g) = coefficient c (adjointCLM (D := D) g Y) a := by
  have he : adjointCLM (D := D) (a*g) = (adjointCLM (D := D) a).comp
      (adjointCLM (D := D) g) := adjointMap_mul a g
  unfold coefficient
  rw [he]
  rfl

omit [FiniteDimensional ℝ D] in
theorem ch26CoadjointFixed_iff_annihilator [ConnectedSpace G] (c : D →L[ℝ] ℝ) :
    ch26CoadjointFixed (G := G) c ↔ c ∈ ch26CommutatorAnnihilator (D := D) (G := G) := by
  constructor
  · intro hc
    change ∀ X Y, c (lieBracketAtUnit (G := G) X Y) = 0
    intro X Y
    have h : coefficient (G := G) c Y ∘ unitVelocityCurve (G := G) X = fun _ : ℝ => c Y := by
      funext t
      have H := hc (unitVelocityCurve (G := G) X t)⁻¹ Y
      rw [inv_inv] at H
      exact H
    have hd := coeff_curve_deriv (G := G) c X Y
    rw [h] at hd
    exact hd.unique (hasDerivAt_const (x := (0:ℝ)) (c Y))
  · intro hc
    change ∀ X Y, c (lieBracketAtUnit (G := G) X Y) = 0 at hc
    intro g Y
    let H := coefficient (G := G) c Y
    have hzero (a : G) : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) H a = 0 := by
      let K := coefficient (G := G) c (adjointCLM (D := D) a Y)
      let R : G → G := fun t => t * a⁻¹
      have hr : R a = 1 := mul_inv_cancel a
      have he : H = K ∘ R := by
        funext t
        change coefficient c Y t = coefficient c (adjointCLM (D := D) a Y) (t*a⁻¹)
        rw [← coeff_mul,mul_assoc,inv_mul_cancel,mul_one]
      have hdK : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,ℝ) K (R a) :=
        (coeff_smooth (G := G) c _).mdifferentiableAt (by simp)
      have hsR : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ R := contMDiff_mul_right
      have hdR := hsR.mdifferentiableAt (by simp) (x := a)
      have hdz : (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,ℝ) K 1 : D →L[ℝ] ℝ) = 0 := by
        ext X
        exact (coeff_mfderiv_one (G := G) c X _).trans (hc X _)
      rw [he,mfderiv_comp a hdK hdR,hr,hdz,ContinuousLinearMap.zero_comp]
      rfl
    let F : SmoothHamiltonians D G := ⟨H,coeff_smooth (G := G) c Y⟩
    have hl := scalar_locallyConstant_of_zeroDifferential F hzero
    have h := hl.apply_eq_of_preconnectedSpace g⁻¹ 1
    change c (adjointCLM (D := D) g⁻¹ Y) = c (adjointCLM (D := D) (1:G) Y) at h
    have h1 : adjointCLM (D := D) (1:G) Y = Y :=
      congrArg (fun f : D →L[ℝ] D => f Y) (adjointMap_one (G := G))
    rw [h1] at h
    exact h

theorem ch26MomentMapsTorsor_verified [ConnectedSpace M] [ConnectedSpace G] [CompactSpace G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) : ch26MomentMapsTorsorStatement ψ w := by
  apply ch26MomentMapsTorsor_of_geometry ψ w
  · intro f hf hd p q
    have hl := scalar_locallyConstant_of_zeroDifferential (⟨f,hf⟩ : SmoothHamiltonians E M) hd
    exact hl.apply_eq_of_preconnectedSpace p q
  · exact ch26CoadjointFixed_iff_annihilator (G := G)

#print axioms ch26CoadjointFixed_iff_annihilator
#print axioms ch26MomentMapsTorsor_verified
end CannasHarness.Smooth
