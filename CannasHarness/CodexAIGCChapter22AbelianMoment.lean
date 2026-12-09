import CannasHarness.CodexAIGCUnnumbered24

/-! Cannas da Silva §22.1 PDF 142:b003,b005: for actual abelian Lie
group actions, moment equivariance is invariance, and every moment
component is stationary along its own actual fundamental vector field. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch22AbelianMoment

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ψ : SmoothAction D G E M} {w : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, D) ∞ G] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Exact equivariance condition of Def. 22.1 reduces to invariance
of the whole covector-valued function, rather than just one component. -/
theorem equivariant_iff_invariant :
    (∀ (g : G) (p : M) (X : TangentSpace 𝓘(ℝ,D) (1 : G)),
      μ (ψ.action g p) X = μ p (adjointAtOne (D := D) g⁻¹ X)) ↔
    (∀ (g : G) (p : M), μ (ψ.action g p) = μ p) := by
  constructor
  · intro h g p
    apply ContinuousLinearMap.ext
    intro X
    exact (h g p X).trans (coadjointFixed_of_commGroup (A := G) (μ p) g X)
  · intro h g p X
    exact (congrArg (fun a : D →L[ℝ] ℝ ↦ a X) (h g p)).trans
      (coadjointFixed_of_commGroup (A := G) (μ p) g X).symm

omit [LieGroup 𝓘(ℝ, D) ∞ G] in
/-- The exact original definition, with ordinary invariance substituted
for its coadjoint-equivariance clause in the abelian case. -/
theorem isMomentMap_iff_invariant :
    IsMomentMap ψ w μ ↔
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ μ ∧
    (∀ (X : TangentSpace 𝓘(ℝ,D) (1 : G)) (p : M) (v : TangentSpace 𝓘(ℝ,E) p),
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p v =
        w.form.eval₂ p (ψ.fundamental X p) v) ∧
    (∀ (g : G) (p : M), μ (ψ.action g p) = μ p) := by
  constructor
  · intro h
    exact ⟨h.smooth, h.hamiltonian, equivariant_iff_invariant.mp h.equivariant⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₁, h₂, equivariant_iff_invariant.mpr h₃⟩

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ, D) ∞ G] in
/-- The differential of the scalar component kills its actual generator.
For the standard real generator this is the printed scalar condition. -/
theorem component_derivative_on_generator (h : IsMomentMap ψ w μ)
    (X : TangentSpace 𝓘(ℝ,D) (1 : G)) (p : M) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p (ψ.fundamental X p) = 0 := by
  rw [h.hamiltonian]
  unfold Form.eval₂
  exact (w.form p).map_eq_zero_of_eq _ (by rfl) (by decide : (0 : Fin 2) ≠ 1)

#print axioms equivariant_iff_invariant
#print axioms isMomentMap_iff_invariant
#print axioms component_derivative_on_generator

end CannasHarness.Smooth.Ch22AbelianMoment
