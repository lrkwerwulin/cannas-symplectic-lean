import CannasHarness.CodexAIGCUnnumbered24ProductMoment
import CannasHarness.CodexAIGCHamiltonian

/-! §24.3, PDF157:b006: differentiating proved cross-invariance using actual
Hamiltonian fundamental vector fields, with the book's Poisson sign. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ProductMoment

section Scalar

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The native Hamiltonian assignment for a scalar component of a moment
map is the native fundamental field of that Lie algebra vector. -/
theorem hamiltonianVector_moment_eq_fundamental
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ : M → D →L[ℝ] ℝ} (h : IsMomentMap ψ w μ) (X : D) (p : M) :
    hamiltonianVector w (fun q => μ q X) p = ψ.fundamental X p := by
  apply (contractionEquiv w p).injective
  unfold hamiltonianVector
  rw [LinearEquiv.apply_symm_apply]
  ext v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  conv_rhs => rw [hv]
  exact h.hamiltonian X p (v 0)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Derivative of an invariant smooth function vanishes on the actual
fundamental field. No global Lie-group connectedness is needed. -/
theorem differential_fundamental_eq_zero_of_invariant
    (ψ : SmoothAction D G E M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hinv : ∀ g p, f (ψ.action g p) = f p) (X : D) (p : M) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p (ψ.fundamental X p) = 0 := by
  let a : G → M := fun g => ψ.action g p
  have ha : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ a :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have h₁ : a 1 = p := ψ.one p
  have hc : f ∘ a = fun _ => f p := funext fun g => hinv g p
  have hd := mfderiv_comp (1 : G) (hf.mdifferentiableAt (by simp) (x := a 1))
    (ha.mdifferentiableAt (by simp) (x := (1 : G)))
  rw [hc, mfderiv_const, h₁] at hd
  exact (DFunLike.congr_fun hd X).symm

end Scalar

section Product

variable {D₁ D₂ E G₁ G₂ M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁] [LieGroup 𝓘(ℝ,D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ,D₂) ∞ G₂]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local instance (priority := 10) : ChartedSpace (D₁ × D₂) (G₁ × G₂) :=
  prodChartedSpace D₁ G₁ D₂ G₂

local instance : IsManifold 𝓘(ℝ,D₁ × D₂) ∞ (G₁ × G₂) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod G₁ G₂

/-- The actual symplectic pairing of separate factor fields is zero. -/
theorem eval₂_factorFundamental_eq_zero
    {ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M} {w : SymplecticForm E M}
    {μ : M → (D₁ × D₂) →L[ℝ] ℝ} (h : IsMomentMap ψ w μ)
    (X : D₁) (Y : D₂) (p : M) :
    Form.eval₂ w.form p ((firstAction ψ).fundamental X p) ((secondAction ψ).fundamental Y p) = 0 := by
  let h₁ := firstAction_moment h
  rw [← h₁.hamiltonian X p ((secondAction ψ).fundamental Y p)]
  exact differential_fundamental_eq_zero_of_invariant (secondAction ψ)
    (h₁.smooth.clm_apply contMDiff_const)
    (fun g q => congrArg (fun l : D₁ →L[ℝ] ℝ => l X) (firstMoment_crossInvariant h g q)) Y p

/-- The actual Poisson bracket between the two scalar factor moments vanishes. -/
theorem crossPoissonBracket_eq_zero
    {ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M} {w : SymplecticForm E M}
    {μ : M → (D₁ × D₂) →L[ℝ] ℝ} (h : IsMomentMap ψ w μ)
    (X : D₁) (Y : D₂) :
    poissonBracket w (fun q => firstMoment μ q X) (fun q => secondMoment μ q Y) = 0 := by
  funext p
  unfold poissonBracket
  rw [hamiltonianVector_moment_eq_fundamental (firstAction_moment h) X p,
    hamiltonianVector_moment_eq_fundamental (secondAction_moment h) Y p]
  exact eval₂_factorFundamental_eq_zero h X Y p

end Product

#print axioms hamiltonianVector_moment_eq_fundamental
#print axioms differential_fundamental_eq_zero_of_invariant
#print axioms eval₂_factorFundamental_eq_zero
#print axioms crossPoissonBracket_eq_zero

end CannasHarness.Smooth.Ch24ProductMoment
