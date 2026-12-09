import CannasHarness.CodexAIGCChapter30NativeWeightBasisOrientation
import CannasHarness.CodexAIGCChapter30NativeHigherWeightAction

/-! The signed orthonormal real basis actually intertwines the tangent
circle action with the exact higher-dimensional complex-zpow block
action used by the weighted excision model. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function Module
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {a : NativeCircleAction E M} {p : M} {n : ℕ}

namespace NativeSignedWeightBasis

variable (B : NativeSignedWeightBasis a p n)

def coordinates : E ≃L[ℝ] Model n := B.basis.repr.toContinuousLinearEquiv

theorem coordinates_apply (x : E) (j : Fin n × Fin 2) :
    B.coordinates x j = ⟪B.basis j,x⟫_ℝ :=
  B.basis.repr_apply_apply x j

/-- Inverse coordinates take the true Euclidean standard vector to
the actual chosen signed block basis vector. -/
theorem coordinates_symm_single (j : Fin n × Fin 2) :
    B.coordinates.symm (EuclideanSpace.single j (1 : ℝ)) = B.basis j :=
  B.basis.repr_symm_single j

theorem weight_pow_radian (k : ℤ) (t : ℝ) :
    ((Circle.exp t : Circle) : ℂ)^k =
      (Real.cos ((k : ℝ)*t) : ℂ) + (Real.sin ((k : ℝ)*t) : ℂ)*Complex.I := by
  rw [← Circle.coe_zpow,← Circle.exp_intCast_mul,Circle.coe_exp,Complex.exp_mul_I,
    Complex.ofReal_cos,Complex.ofReal_sin]

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Coordinate formulas are proved using the actual invariant scalar
product and transport by inverse time, not a presumed block model. -/
theorem coordinates_radian (hp : p ∈ a.fixedLocus)
    (hmetric : ∀ (g : Circle) (v w : E),
      ⟪a.translateD g p v,a.translateD g p w⟫_ℝ = ⟪v,w⟫_ℝ)
    (t : ℝ) (i : Fin n) (x : E) :
    let θ := (B.weights i : ℝ)*t
    B.coordinates (circleTangentTime a p t x) (i,0) =
      Real.cos θ * B.coordinates x (i,0) - Real.sin θ * B.coordinates x (i,1) ∧
    B.coordinates (circleTangentTime a p t x) (i,1) =
      Real.sin θ * B.coordinates x (i,0) + Real.cos θ * B.coordinates x (i,1) := by
  let P := circleTangentTime a p
  have hshift (v : E) : ⟪v,P t x⟫_ℝ = ⟪P (-t) v,x⟫_ℝ := by
    have H := DFunLike.congr_fun (fixedPoint_tangent_inverse a hp (Circle.exp t)).2 v
    change a.translateD (Circle.exp t) p (a.translateD (Circle.exp t)⁻¹ p v) = v at H
    rw [← Circle.exp_neg] at H
    have hm := hmetric (Circle.exp t) (P (-t) v) x
    change ⟪a.translateD (Circle.exp t) p (a.translateD (Circle.exp (-t)) p v),P t x⟫_ℝ =
      ⟪P (-t) v,x⟫_ℝ at hm
    rwa [H] at hm
  have hrot := circleTangentTime_rotation a hp (B.real_generator i) (B.imag_generator i) (-t)
  refine ⟨?_,?_⟩
  · dsimp only
    rw [B.coordinates_apply,B.coordinates_apply,B.coordinates_apply,hshift,hrot.1,
      inner_add_left,real_inner_smul_left,real_inner_smul_left,mul_neg,Real.cos_neg,Real.sin_neg]
    ring
  · dsimp only
    rw [B.coordinates_apply,B.coordinates_apply,B.coordinates_apply,hshift,hrot.2,
      inner_add_left,real_inner_smul_left,real_inner_smul_left,mul_neg,Real.cos_neg,Real.sin_neg]
    ring

/-- Literal weighted model action on the actual packed real coordinates. -/
theorem coordinates_equivariant (hp : p ∈ a.fixedLocus)
    (hmetric : ∀ (g : Circle) (v w : E),
      ⟪a.translateD g p v,a.translateD g p w⟫_ℝ = ⟪v,w⟫_ℝ)
    (g : Circle) (x : E) :
    B.coordinates (a.translateD g p x) = blockRotate B.weights g (B.coordinates x) := by
  obtain ⟨t,rfl⟩ := Circle.exp_surjective g
  apply eq_of_complexCoord_eq
  intro i
  rw [complexCoord_blockRotate]
  change complexCoord i (B.coordinates (circleTangentTime a p t x)) =
    ((Circle.exp t : Circle) : ℂ) ^ B.weights i * complexCoord i (B.coordinates x)
  rw [weight_pow_radian]
  have H := B.coordinates_radian hp hmetric t i x
  have hRe (r s : ℝ) : ((r : ℂ) + (s : ℂ)*Complex.I).re = r := by simp [Complex.mul_re]
  have hIm (r s : ℝ) : ((r : ℂ) + (s : ℂ)*Complex.I).im = s := by simp [Complex.mul_im]
  apply Complex.ext
  · rw [complexCoord_re,Complex.mul_re,complexCoord_re,complexCoord_im,hRe,hIm]
    exact H.1
  · rw [complexCoord_im,Complex.mul_im,complexCoord_re,complexCoord_im,hRe,hIm]
    exact H.2.trans (add_comm _ _)

end NativeSignedWeightBasis
end CannasHarness.Smooth.NativeCartanExcision
