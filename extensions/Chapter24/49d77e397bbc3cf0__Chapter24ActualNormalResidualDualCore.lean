import CannasHarness.Chapter24ActualMomentRestriction
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Cannas §24.3 b010 support: exact factorization of the original
native moment functional through the differential of the actual
quotient map, given differential exactness at the identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Manifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch24NativeNormalResidualDual

open Ch24NativeMomentRestriction

variable {C D F G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  (N : Subgroup G)
  [ChartedSpace C N] [ChartedSpace F (G ⧸ N)]

/-- Manifold derivative of the actual quotient projection G→G/N at 1. -/
def quotientIdentityDerivative : D →L[ℝ] F :=
  mfderiv 𝓘(ℝ,D) 𝓘(ℝ,F) (QuotientGroup.mk : G → G ⧸ N) (1 : G)

/-- A continuous linear section exists by surjectivity of the actual
differential onto a finite-dimensional model. -/
def quotientIdentitySection (hs : Surjective (quotientIdentityDerivative (D := D) (F := F) N)) :
    F →L[ℝ] D :=
  Classical.choose ((quotientIdentityDerivative (D := D) (F := F) N).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs))

theorem quotientIdentitySection_rightInverse
    (hs : Surjective (quotientIdentityDerivative (D := D) (F := F) N)) :
    RightInverse (quotientIdentitySection N hs) (quotientIdentityDerivative N) := fun x ↦
  DFunLike.congr_fun (Classical.choose_spec ((quotientIdentityDerivative (D := D) (F := F) N).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs))) x

variable (μ : M → D →L[ℝ] ℝ)

def ambientResidualFunctional
    (hs : Surjective (quotientIdentityDerivative (D := D) (F := F) N)) : M → F →L[ℝ] ℝ :=
  fun p ↦ (μ p).comp (quotientIdentitySection N hs)

/-- At an actual μ_H=0 point, the original functional is literally
the pullback of the residual functional. -/
theorem ambientResidualFunctional_factor
    (hs : Surjective (quotientIdentityDerivative (D := D) (F := F) N))
    (hk : LinearMap.ker (quotientIdentityDerivative (D := D) (F := F) N).toLinearMap =
      LinearMap.range (restrictionIdentityDerivative (C := C) (D := D) N.subtype).toLinearMap)
    (p : M) (h0 : restrictedMoment (C := C) N.subtype μ p = 0) :
    (ambientResidualFunctional N μ hs p).comp (quotientIdentityDerivative N) = μ p := by
  ext v
  let dπ := quotientIdentityDerivative (D := D) (F := F) N
  let s := quotientIdentitySection N hs
  have hker : v - s (dπ v) ∈ LinearMap.ker dπ.toLinearMap := by
    change dπ (v - s (dπ v)) = 0
    rw [map_sub, quotientIdentitySection_rightInverse N hs _,sub_self]
  have hr : v - s (dπ v) ∈ LinearMap.range
      (restrictionIdentityDerivative (C := C) (D := D) N.subtype).toLinearMap := hk ▸ hker
  have hz := (restrictedMoment_zero_iff (C := C) N.subtype μ p).mp h0 _ hr
  change μ p (s (dπ v)) = μ p v
  rw [map_sub,sub_eq_zero] at hz
  exact hz.symm

/-- This factor is unique on the genuine zero level, and therefore
independent of the chosen right inverse. -/
theorem ambientResidualFunctional_unique
    (hs : Surjective (quotientIdentityDerivative (D := D) (F := F) N))
    (hk : LinearMap.ker (quotientIdentityDerivative (D := D) (F := F) N).toLinearMap =
      LinearMap.range (restrictionIdentityDerivative (C := C) (D := D) N.subtype).toLinearMap)
    (p : M) (h0 : restrictedMoment (C := C) N.subtype μ p = 0) :
    ∃! ℓ : F →L[ℝ] ℝ, ℓ.comp (quotientIdentityDerivative N) = μ p := by
  have hf := ambientResidualFunctional_factor N μ hs hk p h0
  refine ⟨ambientResidualFunctional N μ hs p,hf,?_⟩
  intro ℓ hℓ
  ext w
  obtain ⟨v,rfl⟩ := hs w
  exact (DFunLike.congr_fun hℓ v).trans (DFunLike.congr_fun hf v).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem ambientResidualFunctional_smooth
    (hs : Surjective (quotientIdentityDerivative (D := D) (F := F) N))
    (hm : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ μ) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F →L[ℝ] ℝ) ∞ (ambientResidualFunctional N μ hs) :=
  ((ContinuousLinearMap.compL ℝ F D ℝ).flip (quotientIdentitySection N hs)).contMDiff.comp hm

#print axioms quotientIdentitySection_rightInverse
#print axioms ambientResidualFunctional_factor
#print axioms ambientResidualFunctional_unique
#print axioms ambientResidualFunctional_smooth
end CannasHarness.Smooth.Ch24NativeNormalResidualDual

