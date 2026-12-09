import CannasHarness.CodexAIGCUnnumbered24ProductMoment
import CannasHarness.CodexAIGCUnnumbered24ProductReduction

/-! Cannas §24.3, printed p.149, PDF p.157:b009(b).
Product zero is the simultaneous literal component zero, and freeness
at product zero implies freeness of the residual action at second zero.
The staged/direct symplectomorphism is not asserted here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth
open Ch24ProductMoment

variable {D₁ G₁ D₂ G₂ E M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁] [LieGroup 𝓘(ℝ,D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ,D₂) ∞ G₂]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] [TopologicalSpace M] in
theorem productMoment_eq_zero_iff
    (μ : M → (D₁ × D₂) →L[ℝ] ℝ) (p : M) :
    μ p = 0 ↔ firstMoment μ p = 0 ∧ secondMoment μ p = 0 := by
  constructor
  · intro hz
    simp [firstMoment, secondMoment, hz]
  · rintro ⟨h₁,h₂⟩
    apply ContinuousLinearMap.ext
    rintro ⟨a,b⟩
    have ha : μ p (a,0) = 0 := DFunLike.congr_fun h₁ a
    have hb : μ p (0,b) = 0 := DFunLike.congr_fun h₂ b
    rw [show ((a,b) : D₁ × D₂) = (a,0) + (0,b) by simp, map_add, ha, hb]
    simp

local instance : ChartedSpace (D₁ × D₂) (G₁ × G₂) :=
  (inferInstance : ChartedSpace (ModelProd D₁ D₂) (G₁ × G₂))

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
theorem productReduction_residual_free_at_zero
    {ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M} {w : SymplecticForm E M}
    {μ : M → (D₁ × D₂) →L[ℝ] ℝ} (h : IsMomentMap ψ w μ)
    (h₁ : IsMomentMap (firstAction ψ) w (firstMoment μ))
    (hf : ∀ p : M, μ p = 0 → ∀ g : G₁ × G₂, ψ.action g p = p → g = 1)
    (q : ProductReductionFirstQuotient h₁)
    (hq : productReductionSecondMoment h₁ (secondMoment_crossInvariant h) q = 0)
    (g : G₂)
    (hg : productReductionResidualAction h₁ (firstMoment_crossInvariant h)
      (fun a b p => (factorActions_commute ψ a b p).symm) g q = q) :
    g = 1 := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
  have hz : μ z.val = 0 := (productMoment_eq_zero_iff μ z.val).2 ⟨z.property, hq⟩
  letI : MulAction G₁ (ProductReductionFirstLevel (firstMoment μ)) := zeroLevelAction h₁
  have hh : MulAction.orbitRel G₁ (ProductReductionFirstLevel (firstMoment μ))
      z (productReductionResidualOnLevel (firstMoment_crossInvariant h) g z) :=
    Quotient.exact hg.symm
  obtain ⟨a,ha⟩ := MulAction.orbitRel_apply.mp hh
  have he := congrArg Subtype.val ha
  change ψ.action (a,1) (ψ.action (1,g) z.val) = z.val at he
  rw [← ψ.mul] at he
  have hfix : ψ.action (a,g) z.val = z.val := by simpa using he
  exact congrArg Prod.snd (hf z.val hz (a,g) hfix)

#print axioms productMoment_eq_zero_iff
#print axioms productReduction_residual_free_at_zero
end CannasHarness.Smooth
