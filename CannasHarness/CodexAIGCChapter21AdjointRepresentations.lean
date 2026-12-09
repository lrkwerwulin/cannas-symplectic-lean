import CannasHarness.CodexAIGCMomentMaps

/-! # §21.5: The adjoint and coadjoint representations -/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch21Adjoint

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ, D) ∞ G]

private def conj (g a : G) : G := g * a * g⁻¹

private theorem smooth_conj (g : G) : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, D) ∞ (conj g) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

omit [TopologicalSpace G] in
private theorem conj_at_one (g : G) : conj g 1 = 1 := by simp [conj]

private def derivativeAt (f : G → G) (a : G) : D →L[ℝ] D :=
  mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) f a

/-- Differentiation of actual conjugation at the identity. -/
def adjointMap (g : G) : D →L[ℝ] D :=
  derivativeAt (conj g) 1

omit [LieGroup 𝓘(ℝ, D) ∞ G] in
theorem adjointMap_apply [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ, D) ∞ G] (g : G) (X : D) :
    adjointMap (D := D) g X = adjointAtOne (D := D) g X := rfl

omit [LieGroup 𝓘(ℝ, D) ∞ G] in
theorem adjointMap_one : adjointMap (D := D) (1 : G) = ContinuousLinearMap.id ℝ D := by
  have h : conj (1 : G) = id := by funext a; simp [conj]
  rw [adjointMap, h, derivativeAt, mfderiv_id]
  rfl

theorem adjointMap_mul (g h : G) :
    adjointMap (D := D) (g * h) = (adjointMap g).comp (adjointMap h) := by
  have he : conj (g * h) = conj g ∘ conj h := by
    funext a
    simp [conj, mul_assoc]
  unfold adjointMap
  have eqd := congrArg (fun f => derivativeAt (D := D) f 1) he
  refine eqd.trans ?_
  have hc := mfderiv_comp (x := (1 : G))
    ((smooth_conj (D := D) g).mdifferentiableAt (by simp))
    ((smooth_conj (D := D) h).mdifferentiableAt (by simp))
  change derivativeAt (D := D) (conj g ∘ conj h) 1 =
    (derivativeAt (conj g) (conj h 1)).comp (derivativeAt (conj h) 1) at hc
  rwa [conj_at_one] at hc

/-- The representation \(g\mapsto d(\mathrm{conj}_g)_1\) on the real tangent at the unit. -/
def adjointRepresentation : G →* (D ≃ₗ[ℝ] D) where
  toFun g :=
    { toLinearMap := (adjointMap g).toLinearMap
      invFun := adjointMap g⁻¹
      left_inv := fun x => by
        have h := adjointMap_mul (D := D) g⁻¹ g
        rw [inv_mul_cancel, adjointMap_one] at h
        exact (congrArg (fun f : D →L[ℝ] D => f x) h).symm
      right_inv := fun x => by
        have h := adjointMap_mul (D := D) g g⁻¹
        rw [mul_inv_cancel, adjointMap_one] at h
        exact (congrArg (fun f : D →L[ℝ] D => f x) h).symm }
  map_one' := by
    ext x
    exact congrArg (fun f : D →L[ℝ] D => f x) adjointMap_one
  map_mul' g h := by
    ext x
    exact congrArg (fun f : D →L[ℝ] D => f x) (adjointMap_mul g h)

theorem adjointRepresentation_apply [FiniteDimensional ℝ D] (g : G) (X : D) :
    adjointRepresentation (D := D) g X = adjointAtOne (D := D) g X := rfl

/-- Continuous dual action by precomposition with the inverse adjoint map. -/
def coadjointMap (g : G) : (D →L[ℝ] ℝ) →L[ℝ] (D →L[ℝ] ℝ) :=
  ContinuousLinearMap.compL ℝ D D ℝ |>.flip (adjointMap g⁻¹)

omit [LieGroup 𝓘(ℝ, D) ∞ G] in
theorem coadjointMap_apply [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ, D) ∞ G] (g : G) (ξ : D →L[ℝ] ℝ) (X : D) :
    coadjointMap g ξ X = ξ (adjointAtOne (D := D) g⁻¹ X) := rfl

omit [LieGroup 𝓘(ℝ, D) ∞ G] in
theorem coadjointMap_one : coadjointMap (D := D) (1 : G) =
    ContinuousLinearMap.id ℝ (D →L[ℝ] ℝ) := by
  ext ξ X
  change ξ (adjointMap (1 : G)⁻¹ X) = ξ X
  simp [adjointMap_one]

theorem coadjointMap_mul (g h : G) :
    coadjointMap (D := D) (g * h) = (coadjointMap g).comp (coadjointMap h) := by
  ext ξ X
  change ξ (adjointMap (g * h)⁻¹ X) = ξ (adjointMap h⁻¹ (adjointMap g⁻¹ X))
  rw [mul_inv_rev, adjointMap_mul]
  rfl

/-- The left coadjoint representation on the actual continuous dual of the tangent. -/
def coadjointRepresentation : G →* ((D →L[ℝ] ℝ) ≃ₗ[ℝ] (D →L[ℝ] ℝ)) where
  toFun g :=
    { toLinearMap := (coadjointMap g).toLinearMap
      invFun := coadjointMap g⁻¹
      left_inv := fun ξ => by
        have h := coadjointMap_mul (D := D) g⁻¹ g
        rw [inv_mul_cancel, coadjointMap_one] at h
        exact (congrArg (fun f : (D →L[ℝ] ℝ) →L[ℝ] (D →L[ℝ] ℝ) => f ξ) h).symm
      right_inv := fun ξ => by
        have h := coadjointMap_mul (D := D) g g⁻¹
        rw [mul_inv_cancel, coadjointMap_one] at h
        exact (congrArg (fun f : (D →L[ℝ] ℝ) →L[ℝ] (D →L[ℝ] ℝ) => f ξ) h).symm }
  map_one' := by
    ext ξ X
    exact congrArg (fun f : (D →L[ℝ] ℝ) →L[ℝ] (D →L[ℝ] ℝ) => f ξ X) coadjointMap_one
  map_mul' g h := by
    ext ξ X
    exact congrArg (fun f : (D →L[ℝ] ℝ) →L[ℝ] (D →L[ℝ] ℝ) => f ξ X)
      (coadjointMap_mul g h)

theorem coadjointRepresentation_apply [FiniteDimensional ℝ D] (g : G) (ξ : D →L[ℝ] ℝ) (X : D) :
    coadjointRepresentation g ξ X = ξ (adjointAtOne (D := D) g⁻¹ X) := rfl

#print axioms adjointRepresentation
#print axioms adjointRepresentation_apply
#print axioms coadjointRepresentation
#print axioms coadjointRepresentation_apply

end CannasHarness.Smooth.Ch21Adjoint
