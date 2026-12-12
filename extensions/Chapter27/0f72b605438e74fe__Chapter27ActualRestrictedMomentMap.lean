import CannasHarness.CodexAIGCMomentMaps
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27GeneralConvexity

section Adjoint
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]

/-- In an ACTUAL abelian native Lie group, the native adjoint derivative
really is the identity; it is not supplied as an equivariance premise. -/
theorem abelian_adjoint (g : G) (X : D) : adjointAtOne (D := D) g X = X := by
  have he : (fun h : G => g*h*g⁻¹) = id := by
    funext h
    simp
  unfold adjointAtOne
  rw [he,mfderiv_id]
  rfl
end Adjoint

section Restriction
variable {D G D' H E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CommGroup H] [TopologicalSpace H] [ChartedSpace D' H] [LieGroup 𝓘(ℝ,D') ∞ H]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual restriction along a given smooth Lie-group homomorphism.
No effective/toric/half-dimensional assumption is used. -/
def restrictedAction (ψ : SmoothAction D G E M) (ρ : H →* G)
    (hρ : ContMDiff 𝓘(ℝ,D') 𝓘(ℝ,D) ∞ ρ) : SmoothAction D' H E M where
  action h p := ψ.action (ρ h) p
  one p := by simpa only [map_one] using ψ.one p
  mul h k p := by simpa only [map_mul] using ψ.mul (ρ h) (ρ k) p
  smooth := ψ.smooth.comp ((hρ.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The actual native differential at the identity, not an assumed
linear map or a user-supplied infinitesimal compatibility witness. -/
def restrictionDerivative (ρ : H →* G) : D' →L[ℝ] D :=
  mfderiv 𝓘(ℝ,D') 𝓘(ℝ,D) ρ 1

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [LieGroup 𝓘(ℝ,D') ∞ H]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The fundamental vector field of the actual restricted action is
computed by the genuine native chain rule. -/
theorem restricted_fundamental (ψ : SmoothAction D G E M) (ρ : H →* G)
    (hρ : ContMDiff 𝓘(ℝ,D') 𝓘(ℝ,D) ∞ ρ) (X : D') (p : M) :
    (restrictedAction ψ ρ hρ).fundamental X p =
      ψ.fundamental (restrictionDerivative (D := D) (D' := D') ρ X) p := by
  let O : G → M := fun g => ψ.action g p
  have hO : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ O :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hd : (show D' →L[ℝ] E from mfderiv 𝓘(ℝ,D') 𝓘(ℝ,E) (O ∘ ρ) 1) =
      (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) O (ρ 1)).comp
        (restrictionDerivative (D := D) (D' := D') ρ) :=
    mfderiv_comp (1 : H) (hO.mdifferentiableAt (x := ρ 1) (by simp))
      (hρ.mdifferentiableAt (by simp))
  have ht := congrArg (fun g : G =>
    (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) O g)) (map_one ρ)
  have hd' := hd.trans (congrArg (fun T : D →L[ℝ] E =>
    T.comp (restrictionDerivative (D := D) (D' := D') ρ)) ht)
  change (show D' →L[ℝ] E from mfderiv 𝓘(ℝ,D') 𝓘(ℝ,E) (O ∘ ρ) 1) X = _
  exact congrArg (fun L : D' →L[ℝ] E => L X) hd'


/-- Native dual pullback mu_H=(d rho_e)^*mu. Integer-matrix subtorus
inclusion is a specialization, but its angular derivative must still be
calibrated before calling this the literal A-transpose formula. -/
def restrictedMoment (μ : M → D →L[ℝ] ℝ) (ρ : H →* G) : M → D' →L[ℝ] ℝ :=
  fun p => (μ p).comp (restrictionDerivative (D := D) (D' := D') ρ)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [LieGroup 𝓘(ℝ,D') ∞ H] in
theorem restricted_symplectic (ψ : SmoothAction D G E M) (ρ : H →* G)
    (hρ : ContMDiff 𝓘(ℝ,D') 𝓘(ℝ,D) ∞ ρ) (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) : (restrictedAction ψ ρ hρ).IsSymplectic w :=
  fun h => hψ (ρ h)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [LieGroup 𝓘(ℝ,D') ∞ H] in
/-- Actual native moment-map naturality along EVERY smooth homomorphism
of abelian Lie groups. Equivariance is proved, not postulated. -/
theorem restricted_isMomentMap (ψ : SmoothAction D G E M) (ρ : H →* G)
    (hρ : ContMDiff 𝓘(ℝ,D') 𝓘(ℝ,D) ∞ ρ) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) :
    IsMomentMap (restrictedAction ψ ρ hρ) w (restrictedMoment (D' := D') μ ρ) := by
  refine ⟨hμ.smooth.clm_comp contMDiff_const,?_,?_⟩
  · intro X p v
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q (restrictionDerivative (D := D) (D' := D') ρ X)) p v = _
    rw [hμ.hamiltonian,restricted_fundamental]
  · intro h p X
    change μ (ψ.action (ρ h) p) (restrictionDerivative (D := D) (D' := D') ρ X) =
      μ p (restrictionDerivative (D := D) (D' := D') ρ (adjointAtOne (D := D') h⁻¹ X))
    rw [hμ.equivariant,abelian_adjoint,abelian_adjoint]

omit [LieGroup 𝓘(ℝ,D) ∞ G] [LieGroup 𝓘(ℝ,D') ∞ H] [TopologicalSpace M] in
/-- Exact affine-kernel fiber identity used in the original induction.
No connectedness of this fiber is assumed or inferred here. -/
theorem restricted_fiber (μ : M → D →L[ℝ] ℝ) (ρ : H →* G) (p₀ : M) :
    (restrictedMoment (D' := D') μ ρ) ⁻¹' {restrictedMoment (D' := D') μ ρ p₀} =
      {p | (μ p - μ p₀).comp (restrictionDerivative (D := D) (D' := D') ρ) = 0} := by
  ext p
  change (μ p).comp (restrictionDerivative (D := D) (D' := D') ρ) = (μ p₀).comp (restrictionDerivative (D := D) (D' := D') ρ) ↔
    (μ p - μ p₀).comp (restrictionDerivative (D := D) (D' := D') ρ) = 0
  rw [ContinuousLinearMap.sub_comp]
  exact sub_eq_zero.symm

#print axioms restrictedAction
#print axioms restrictionDerivative
#print axioms restricted_fundamental
#print axioms restrictedMoment
#print axioms restricted_symplectic
#print axioms restricted_isMomentMap
#print axioms restricted_fiber
end Restriction
#print axioms abelian_adjoint
end CannasHarness.Smooth.Ch27GeneralConvexity
