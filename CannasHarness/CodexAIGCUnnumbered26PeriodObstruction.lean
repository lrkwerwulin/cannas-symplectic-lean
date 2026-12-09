import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Analysis.Calculus.MeanValue

/-! §26.4, p.175 b012: an actual periodic-curve obstruction to the
Hamiltonian equation. This is the reusable obstruction in the torus
translation example, not a construction of the torus symplectic form. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch26PeriodObstruction

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem derivative_const_along_loop_zero {f : ℝ → ℝ} {c T : ℝ}
    (h : ∀ t, HasDerivAt f c t) (ht : T ≠ 0) (hloop : f T = f 0) : c = 0 := by
  let g := fun t : ℝ => c * t + f 0
  have hg (t : ℝ) : HasDerivAt g c t := by
    simpa [g] using (((hasDerivAt_id t).const_mul c).add_const (f 0))
  have he : EqOn f g univ :=
    isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
      (fun t _ => (h t).differentiableAt.differentiableWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt)
      (fun t _ => (h t).deriv.trans (hg t).deriv.symm)
      (mem_univ (0 : ℝ)) (by simp [g])
  have hT := he (mem_univ T)
  change f T = c * T + f 0 at hT
  rw [hloop] at hT
  have hz : c * T = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_right ht

omit [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) ∞ G] in
/-- If a fundamental contraction has a nonzero constant evaluation on
the tangent of an actual smooth periodic curve, the action has no moment map. -/
theorem no_momentMap_of_nonzero_constant_contraction_on_loop
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (X : D)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ)
    {T c : ℝ} (hT : T ≠ 0) (hloop : γ T = γ 0) (hc : c ≠ 0)
    (hval : ∀ t, Form.eval₂ w.form (γ t) (ψ.fundamental X (γ t))
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1 : ℝ)) = c) :
    ¬ ∃ μ : M → D →L[ℝ] ℝ, IsMomentMap ψ w μ := by
  rintro ⟨μ,hμ⟩
  let H : M → ℝ := fun p => μ p X
  let L : (D →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H :=
    L.contMDiff.comp hμ.smooth
  have hd (t : ℝ) : HasDerivAt (H ∘ γ) c t := by
    have hF : DifferentiableAt ℝ (H ∘ γ) t :=
      mdifferentiableAt_iff_differentiableAt.mp
        ((hH.comp hγ).mdifferentiableAt (by simp))
    have hh := mfderiv_comp t (hH.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
    have hEq := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hh
    rw [mfderiv_eq_fderiv] at hEq
    have hc' : fderiv ℝ (H ∘ γ) t 1 = c := hEq.trans
      ((hμ.hamiltonian X (γ t) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t (1 : ℝ))).trans (hval t))
    exact hc' ▸ hF.hasFDerivAt.hasDerivAt
  exact hc (derivative_const_along_loop_zero hd hT (congrArg H hloop))

end CannasHarness.Smooth.Ch26PeriodObstruction

#print axioms CannasHarness.Smooth.Ch26PeriodObstruction.no_momentMap_of_nonzero_constant_contraction_on_loop
