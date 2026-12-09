import CannasHarness.CodexAIGCUnnumbered24ResidualSymplectic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ProductMoment

variable {D₁ D₂ E G₁ G₂ M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁] [LieGroup 𝓘(ℝ, D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ, D₂) ∞ G₂]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local instance (priority := 10) productGroupCharts : ChartedSpace (D₁ × D₂) (G₁ × G₂) :=
  prodChartedSpace D₁ G₁ D₂ G₂

local instance productGroupManifold : IsManifold 𝓘(ℝ,D₁ × D₂) ∞ (G₁ × G₂) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod G₁ G₂

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- The adjoint of a product element is block diagonal in the literal tangent product. -/
theorem adjointAtOne_prod (g₁ : G₁) (g₂ : G₂) (X : D₁ × D₂) :
    adjointAtOne (D := D₁ × D₂) (g₁,g₂) X =
      (adjointAtOne (D := D₁) g₁ X.1, adjointAtOne (D := D₂) g₂ X.2) := by
  unfold adjointAtOne
  rw [modelWithCornersSelf_prod]
  have hc₁ : ContMDiff 𝓘(ℝ,D₁) 𝓘(ℝ,D₁) ∞ (fun h : G₁ => g₁ * h * g₁⁻¹) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hc₂ : ContMDiff 𝓘(ℝ,D₂) 𝓘(ℝ,D₂) ∞ (fun h : G₂ => g₂ * h * g₂⁻¹) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hd := mfderiv_prodMap (p := ((1 : G₁), (1 : G₂)))
    (hc₁.mdifferentiableAt (by simp))
    (hc₂.mdifferentiableAt (by simp))
  exact DFunLike.congr_fun hd X

omit [FiniteDimensional ℝ D₁] [LieGroup 𝓘(ℝ,D₁) ∞ G₁] in
@[simp] theorem adjointAtOne_zero (g : G₁) : adjointAtOne (D := D₁) g (0 : D₁) = 0 := by
  change mfderiv 𝓘(ℝ,D₁) 𝓘(ℝ,D₁) (fun h : G₁ => g*h*g⁻¹) 1
    (0 : TangentSpace 𝓘(ℝ,D₁) (1 : G₁)) = (0 : TangentSpace 𝓘(ℝ,D₁) (1 : G₁))
  exact map_zero _

omit [FiniteDimensional ℝ D₁] [LieGroup 𝓘(ℝ,D₁) ∞ G₁] in
@[simp] theorem adjointAtOne_identity (X : D₁) : adjointAtOne (D := D₁) (1 : G₁) X = X := by
  unfold adjointAtOne
  rw [show (fun h : G₁ => (1 : G₁) * h * (1 : G₁)⁻¹) = id by
    funext h; simp]
  rw [mfderiv_id]
  rfl

/-- The first dual component is restriction along the first tangent inclusion. -/
def firstMoment (μ : M → (D₁ × D₂) →L[ℝ] ℝ) (p : M) : D₁ →L[ℝ] ℝ :=
  (μ p).comp (ContinuousLinearMap.inl ℝ D₁ D₂)

/-- The second dual component is restriction along the second tangent inclusion. -/
def secondMoment (μ : M → (D₁ × D₂) →L[ℝ] ℝ) (p : M) : D₂ →L[ℝ] ℝ :=
  (μ p).comp (ContinuousLinearMap.inr ℝ D₁ D₂)

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- Product moment equivariance gives invariance of the first component under the second factor. -/
theorem firstMoment_crossInvariant
    {ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M} {w : SymplecticForm E M}
    {μ : M → (D₁ × D₂) →L[ℝ] ℝ} (h : IsMomentMap ψ w μ) (g : G₂) (p : M) :
    firstMoment μ (ψ.action (1,g) p) = firstMoment μ p := by
  ext X
  change μ (ψ.action (1,g) p) (X,0) = μ p (X,0)
  rw [h.equivariant, show ((1 : G₁), g)⁻¹ = (1,g⁻¹) by simp,
    adjointAtOne_prod, adjointAtOne_identity]
  rw [adjointAtOne_zero]

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- Product moment equivariance gives invariance of the second component under the first factor. -/
theorem secondMoment_crossInvariant
    {ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M} {w : SymplecticForm E M}
    {μ : M → (D₁ × D₂) →L[ℝ] ℝ} (h : IsMomentMap ψ w μ) (g : G₁) (p : M) :
    secondMoment μ (ψ.action (g,1) p) = secondMoment μ p := by
  ext X
  change μ (ψ.action (g,1) p) (0,X) = μ p (0,X)
  rw [h.equivariant, show (g,(1 : G₂))⁻¹ = (g⁻¹,1) by simp,
    adjointAtOne_prod]
  have hx : adjointAtOne (D := D₂) (1 : G₂) X = X := adjointAtOne_identity X
  rw [hx]
  rw [adjointAtOne_zero]

/-- The genuine restriction to the first subgroup of the product. -/
def firstAction (ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M) :
    SmoothAction D₁ G₁ E M where
  action g p := ψ.action (g,1) p
  one p := ψ.one p
  mul g h p := by simpa only [Prod.mk_mul_mk, one_mul] using ψ.mul (g,1) (h,1) p
  smooth := by
    have h₀ : ContMDiff (𝓘(ℝ,D₁).prod 𝓘(ℝ,E)) (𝓘(ℝ,D₁).prod 𝓘(ℝ,D₂)) ∞
        (fun p : G₁ × M => (p.1,(1 : G₂))) := contMDiff_fst.prodMk contMDiff_const
    rw [← modelWithCornersSelf_prod (E := D₁) (F := D₂)] at h₀
    exact ψ.smooth.comp (h₀.prodMk contMDiff_snd)

/-- The genuine restriction to the second subgroup of the product. -/
def secondAction (ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M) :
    SmoothAction D₂ G₂ E M where
  action g p := ψ.action (1,g) p
  one p := ψ.one p
  mul g h p := by simpa only [Prod.mk_mul_mk, one_mul] using ψ.mul (1,g) (1,h) p
  smooth := by
    have h₀ : ContMDiff (𝓘(ℝ,D₂).prod 𝓘(ℝ,E)) (𝓘(ℝ,D₁).prod 𝓘(ℝ,D₂)) ∞
        (fun p : G₂ × M => ((1 : G₁),p.1)) := contMDiff_const.prodMk contMDiff_fst
    rw [← modelWithCornersSelf_prod (E := D₁) (F := D₂)] at h₀
    exact ψ.smooth.comp (h₀.prodMk contMDiff_snd)

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] [FiniteDimensional ℝ E]
  [LieGroup 𝓘(ℝ,D₁) ∞ G₁] [LieGroup 𝓘(ℝ,D₂) ∞ G₂] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actions restricted to the factors commute, since the two subgroups commute. -/
theorem factorActions_commute (ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M)
    (g₁ : G₁) (g₂ : G₂) (p : M) :
    (secondAction ψ).action g₂ ((firstAction ψ).action g₁ p) =
      (firstAction ψ).action g₁ ((secondAction ψ).action g₂ p) := by
  change ψ.action (1,g₂) (ψ.action (g₁,1) p) = ψ.action (g₁,1) (ψ.action (1,g₂) p)
  rw [← ψ.mul, ← ψ.mul]
  simp

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] [FiniteDimensional ℝ E]
  [LieGroup 𝓘(ℝ,D₁) ∞ G₁] [LieGroup 𝓘(ℝ,D₂) ∞ G₂] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem orbit_smooth (ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M) (p : M) :
    ContMDiff 𝓘(ℝ,D₁ × D₂) 𝓘(ℝ,E) ∞ (fun g : G₁ × G₂ => ψ.action g p) :=
  ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] [FiniteDimensional ℝ E]
  [LieGroup 𝓘(ℝ,D₁) ∞ G₁] [LieGroup 𝓘(ℝ,D₂) ∞ G₂] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem firstAction_fundamental (ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M)
    (X : D₁) (p : M) : (firstAction ψ).fundamental X p = ψ.fundamental (X,0) p := by
  let a := fun g : G₁ × G₂ => ψ.action g p
  let i := fun g : G₁ => (g,(1 : G₂))
  change mfderiv 𝓘(ℝ,D₁) 𝓘(ℝ,E) (a ∘ i) 1 X =
    mfderiv 𝓘(ℝ,D₁ × D₂) 𝓘(ℝ,E) a 1 (X,0)
  have hi₀ : ContMDiff 𝓘(ℝ,D₁) (𝓘(ℝ,D₁).prod 𝓘(ℝ,D₂)) ∞ i :=
    contMDiff_id.prodMk contMDiff_const
  rw [← modelWithCornersSelf_prod (E := D₁) (F := D₂)] at hi₀
  rw [mfderiv_comp (1 : G₁) ((orbit_smooth ψ p).mdifferentiableAt (by simp))
    (hi₀.mdifferentiableAt (by simp))]
  have hd : mfderiv 𝓘(ℝ,D₁) 𝓘(ℝ,D₁ × D₂) i 1 = ContinuousLinearMap.inl ℝ D₁ D₂ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_prod_left
  rw [hd]
  rfl

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] [FiniteDimensional ℝ E]
  [LieGroup 𝓘(ℝ,D₁) ∞ G₁] [LieGroup 𝓘(ℝ,D₂) ∞ G₂] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem secondAction_fundamental (ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M)
    (X : D₂) (p : M) : (secondAction ψ).fundamental X p = ψ.fundamental (0,X) p := by
  let a := fun g : G₁ × G₂ => ψ.action g p
  let i := fun g : G₂ => ((1 : G₁),g)
  change mfderiv 𝓘(ℝ,D₂) 𝓘(ℝ,E) (a ∘ i) 1 X =
    mfderiv 𝓘(ℝ,D₁ × D₂) 𝓘(ℝ,E) a 1 (0,X)
  have hi₀ : ContMDiff 𝓘(ℝ,D₂) (𝓘(ℝ,D₁).prod 𝓘(ℝ,D₂)) ∞ i :=
    contMDiff_const.prodMk contMDiff_id
  rw [← modelWithCornersSelf_prod (E := D₁) (F := D₂)] at hi₀
  rw [mfderiv_comp (1 : G₂) ((orbit_smooth ψ p).mdifferentiableAt (by simp))
    (hi₀.mdifferentiableAt (by simp))]
  have hd : mfderiv 𝓘(ℝ,D₂) 𝓘(ℝ,D₁ × D₂) i 1 = ContinuousLinearMap.inr ℝ D₁ D₂ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_prod_right
  rw [hd]
  rfl

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- From one actual product moment map, its first component is a moment
map for the actual first factor action. -/
theorem firstAction_moment
    {ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M} {w : SymplecticForm E M}
    {μ : M → (D₁ × D₂) →L[ℝ] ℝ} (h : IsMomentMap ψ w μ) :
    IsMomentMap (firstAction ψ) w (firstMoment μ) where
  smooth := ((ContinuousLinearMap.compL ℝ D₁ (D₁ × D₂) ℝ).flip
    (ContinuousLinearMap.inl ℝ D₁ D₂)).contDiff.contMDiff.comp h.smooth
  hamiltonian X p v := by
    rw [firstAction_fundamental]
    exact h.hamiltonian (X,0) p v
  equivariant g p X := by
    change μ (ψ.action (g,1) p) (X,0) = μ p (adjointAtOne (D := D₁) g⁻¹ X,0)
    rw [h.equivariant, show (g,(1 : G₂))⁻¹ = (g⁻¹,1) by simp,
      adjointAtOne_prod, adjointAtOne_zero]

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- From one actual product moment map, its second component is a moment
map for the actual second factor action. -/
theorem secondAction_moment
    {ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M} {w : SymplecticForm E M}
    {μ : M → (D₁ × D₂) →L[ℝ] ℝ} (h : IsMomentMap ψ w μ) :
    IsMomentMap (secondAction ψ) w (secondMoment μ) where
  smooth := ((ContinuousLinearMap.compL ℝ D₂ (D₁ × D₂) ℝ).flip
    (ContinuousLinearMap.inr ℝ D₁ D₂)).contDiff.contMDiff.comp h.smooth
  hamiltonian X p v := by
    rw [secondAction_fundamental]
    exact h.hamiltonian (0,X) p v
  equivariant g p X := by
    change μ (ψ.action (1,g) p) (0,X) = μ p (0,adjointAtOne (D := D₂) g⁻¹ X)
    rw [h.equivariant, show ((1 : G₁),g)⁻¹ = (1,g⁻¹) by simp,
      adjointAtOne_prod, adjointAtOne_zero]

#print axioms adjointAtOne_prod
#print axioms firstAction
#print axioms secondAction
#print axioms firstMoment_crossInvariant
#print axioms secondMoment_crossInvariant
#print axioms factorActions_commute
#print axioms firstAction_fundamental
#print axioms secondAction_fundamental
#print axioms firstAction_moment
#print axioms secondAction_moment

end CannasHarness.Smooth.Ch24ProductMoment
