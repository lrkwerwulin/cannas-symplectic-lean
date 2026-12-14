import CannasHarness.Chapter19ActualConstrainedMinimizer
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Actual Euclidean orthogonal projection of the force residual. Flattening
uses the original labeled particle and XYZ coordinates, not an arbitrary
linear identification or an assumed metric on a substitute configuration. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section
open Set
open scoped ContDiff Manifold InnerProductSpace

namespace CannasHarness.Ch19ActualConstraint
open Ch19ActualFamily

abbrev FlatConfig (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 3)

def flattenParticles (n : ℕ) : Config n ≃L[ℝ] FlatConfig n :=
  (show Config n ≃ₗ[ℝ] FlatConfig n from
    { toFun := fun q => (EuclideanSpace.equiv (Fin n × Fin 3) ℝ).symm (fun k => q k.1 k.2)
      invFun := fun z i => (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j => z (i,j))
      left_inv := by
        intro q
        funext i
        apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
        rfl
      right_inv := by
        intro z
        apply (EuclideanSpace.equiv (Fin n × Fin 3) ℝ).injective
        funext k
        cases k
        rfl
      map_add' := by
        intro q q'
        apply (EuclideanSpace.equiv (Fin n × Fin 3) ℝ).injective
        rfl
      map_smul' := by
        intro r q
        apply (EuclideanSpace.equiv (Fin n × Fin 3) ℝ).injective
        rfl }).toContinuousLinearEquiv

theorem flattenParticles_coordinate (n : ℕ) (q : Config n) (i : Fin n) (j : Fin 3) :
    (flattenParticles n q) (i,j) = q i j := rfl

def residualRepresentative {n : ℕ} (R : Config n →L[ℝ] ℝ) : FlatConfig n :=
  ∑ k, R ((flattenParticles n).symm (EuclideanSpace.basisFun (Fin n × Fin 3) ℝ k)) •
    EuclideanSpace.basisFun (Fin n × Fin 3) ℝ k

theorem residualRepresentative_inner {n : ℕ} (R : Config n →L[ℝ] ℝ) (v : FlatConfig n) :
    ⟪residualRepresentative R, v⟫_ℝ = R ((flattenParticles n).symm v) := by
  let B := EuclideanSpace.basisFun (Fin n × Fin 3) ℝ
  let F := R.comp (flattenParticles n).symm.toContinuousLinearMap
  calc
    _ = ∑ k, F (B k) * ⟪B k, v⟫_ℝ := by
      change ⟪∑ k, F (B k) • B k, v⟫_ℝ = _
      simp only [sum_inner, real_inner_smul_left]
    _ = F (∑ k, ⟪B k, v⟫_ℝ • B k) := by
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = F v := by rw [B.sum_repr' v]
    _ = _ := rfl

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {S : Set (Config n)} [ChartedSpace H S]

def flattenedTangent (x : S) : Submodule ℝ (FlatConfig n) :=
  ((flattenParticles n).toContinuousLinearMap.comp (tangentInclusion (H := H) x)).range

theorem actual_residual_tangent_orthogonal_projection_zero (x : S)
    (R : Config n →L[ℝ] ℝ) (hR : R.comp (tangentInclusion (H := H) x) = 0) :
    (flattenedTangent (H := H) x).starProjection (residualRepresentative R) = 0 := by
  apply ((flattenedTangent (H := H) x).starProjection_apply_eq_zero_iff).2
  apply (Submodule.mem_orthogonal' _ _).2
  intro u hu
  obtain ⟨w, hw⟩ := hu
  rw [← hw, residualRepresentative_inner]
  change R ((flattenParticles n).symm (flattenParticles n (tangentInclusion (H := H) x w))) = 0
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact congrArg (fun L : H →L[ℝ] ℝ => L w) hR

variable [IsManifold 𝓘(ℝ, H) ∞ S]

theorem actual_constrained_stationary_orthogonal_projection_zero (q : ℝ → S)
    (m : Fin n → ℝ) (V : Config n → ℝ) (a b : ℝ) (hab : a < b)
    (hV : ContDiff ℝ ∞ V)
    (hS : ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, Config n) ∞ (Subtype.val : S → Config n))
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, H) ∞ q (window a b))
    (hstat : ActualConstrainedStationary S m V (fun t => (q t).val) a b)
    (t : ℝ) (ht : t ∈ window a b) :
    (flattenedTangent (H := H) (q t)).starProjection
      (residualRepresentative (particleNewtonResidual m V (fun s => (q s).val) a b t)) = 0 :=
  actual_residual_tangent_orthogonal_projection_zero (q t) _
    (actual_constrained_stationary_tangent_residual_zero q m V a b hab hV hS hq hstat t ht)

theorem actual_constrained_minimizer_orthogonal_projection_zero (q : ℝ → S)
    (m : Fin n → ℝ) (V : Config n → ℝ) (a b : ℝ) (hab : a < b)
    (hV : ContDiff ℝ ∞ V)
    (hS : ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, Config n) ∞ (Subtype.val : S → Config n))
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, H) ∞ q (window a b))
    (hmin : ActualConstrainedMinimizing S m V (fun t => (q t).val) a b)
    (t : ℝ) (ht : t ∈ window a b) :
    (flattenedTangent (H := H) (q t)).starProjection
      (residualRepresentative (particleNewtonResidual m V (fun s => (q s).val) a b t)) = 0 :=
  actual_residual_tangent_orthogonal_projection_zero (q t) _
    (actual_constrained_minimizer_tangent_residual_zero q m V a b hab hV hS hq hmin t ht)

#print axioms flattenParticles_coordinate
#print axioms residualRepresentative_inner
#print axioms actual_residual_tangent_orthogonal_projection_zero
#print axioms actual_constrained_stationary_orthogonal_projection_zero
#print axioms actual_constrained_minimizer_orthogonal_projection_zero

end CannasHarness.Ch19ActualConstraint
