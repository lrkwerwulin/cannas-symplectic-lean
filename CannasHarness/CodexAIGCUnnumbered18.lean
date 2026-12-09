import CannasHarness.CodexAIGCHamiltonian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! §18.1, unnumbered remark, printed p. 106 (physical p. 114,
blocks b003–b006). The Hamiltonian is constant along its own actual
integral curve. In particular this is not the statement of Theorem 18.9. -/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Evaluating the defining inverse-contraction identity on a tangent vector. -/
theorem mfderiv_eq_symplectic_hamiltonianVector (w : SymplecticForm E M)
    (H : M → ℝ) (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H p v =
      Form.eval₂ w.form p (hamiltonianVector w H p) v := by
  let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H p
  let a := ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) d
  have h := congrArg (fun A : E [⋀^Fin 1]→L[ℝ] ℝ => A ![v])
    ((contractionEquiv w p).apply_symm_apply a)
  exact h.symm

/-- The Hamiltonian directional derivative vanishes pointwise, including
before any global flow or completeness hypothesis. -/
theorem hamiltonian_self_derivative_zero (w : SymplecticForm E M) (H : M → ℝ) (p : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H p (hamiltonianVector w H p) = 0 := by
  rw [mfderiv_eq_symplectic_hamiltonianVector]
  let x : E := hamiltonianVector w H p
  change (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p) ![x, x] = 0
  exact (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p).map_eq_zero_of_eq
    ![x, x] (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)

/-- The actual printed conservation identity for a given global integral curve. -/
theorem hamiltonian_const_on_integral_curve (w : SymplecticForm E M) (H : M → ℝ)
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) (γ : ℝ → M)
    (hγ : IsMIntegralCurve (I := 𝓘(ℝ, E)) γ (hamiltonianVector w H)) (s t : ℝ) :
    H (γ s) = H (γ t) := by
  have hd (u : ℝ) : HasDerivAt (H ∘ γ) 0 u := by
    have hraw := ((hH.mdifferentiableAt (x := γ u) (by simp)).hasMFDerivAt.comp u (hγ u))
    let d : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H (γ u)
    let v : E := hamiltonianVector w H (γ u)
    let F : ℝ →L[ℝ] ℝ := d.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)
    have hF : HasFDerivAt (H ∘ γ) F u := hraw.hasFDerivAt
    have hv : d v = 0 := hamiltonian_self_derivative_zero w H (γ u)
    have hz : F = 0 := by
      apply ContinuousLinearMap.ext
      intro r
      change d ((1 : ℝ →L[ℝ] ℝ) r • v) = 0
      rw [map_smul, hv, smul_zero]
    rw [hz] at hF
    simpa only [ContinuousLinearMap.zero_apply] using hF.hasDerivAt
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) s t

#print axioms mfderiv_eq_symplectic_hamiltonianVector
#print axioms hamiltonian_self_derivative_zero
#print axioms hamiltonian_const_on_integral_curve

end CannasHarness.Smooth
