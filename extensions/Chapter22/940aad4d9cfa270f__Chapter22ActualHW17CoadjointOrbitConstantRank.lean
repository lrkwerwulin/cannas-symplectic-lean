import CannasHarness.Chapter22ActualHW17CoadjointStabilizerVelocities
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The actual coadjoint orbit map has constant rank, proved by native
left translation and the inverse relationship between coadjoint actions.
Its derivative images at all native points have an actual linear equivalence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Function
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]

local notation "D" => (E →L[ℝ] ℝ)
local notation "JD" => 𝓘(ℝ,D)

theorem leftTranslation_native_derivative_surjective (g : G) :
    Function.Surjective (show E →L[ℝ] E from mfderiv I I (fun h : G => g*h) 1) := by
  let L : G → G := fun h => g*h
  let N : G → G := fun h => g⁻¹*h
  have hL : MDifferentiableAt I I L 1 :=
    (contMDiff_mul_left (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hN : MDifferentiableAt I I N g :=
    (contMDiff_mul_left (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hNg : N g = 1 := inv_mul_cancel g
  have hg : L ∘ N = id := by funext b; simp [L,N]
  have hh := mfderiv_comp_of_eq hL hN hNg
  rw [hg,hNg,mfderiv_id] at hh
  intro y
  refine ⟨mfderiv I I N g y,?_⟩
  exact congrArg (fun P : E →L[ℝ] E => P y) hh.symm

theorem actualCoadjointOperator_injective (g : G) :
    Function.Injective (actualCoadjointOperator I g) := by
  intro v w h
  have hV (ζ : D) : actualCoadjoint I g⁻¹ (actualCoadjoint I g ζ) = ζ := by
    rw [← actualCoadjoint_mul,inv_mul_cancel,actualCoadjoint_one]
  have he := congrArg (actualCoadjoint I g⁻¹) h
  change actualCoadjoint I g⁻¹ (actualCoadjoint I g v) =
    actualCoadjoint I g⁻¹ (actualCoadjoint I g w) at he
  rwa [hV,hV] at he

/-- The orbit differential at an arbitrary genuine group element. -/
def actualOrbitDerivativeAt (ξ : D) (g : G) : E →ₗ[ℝ] D :=
  (show E →L[ℝ] D from mfderiv I JD (fun h : G => actualCoadjoint I h ξ) g).toLinearMap

theorem actualOrbitDerivativeAt_leftTranslation (ξ : D) (g : G) (X : E) :
    actualOrbitDerivativeAt I ξ g (mfderiv I I (fun h : G => g*h) 1 X) =
      actualCoadjointOperator I g (actualOrbitDerivativeAt I ξ (1 : G) X) :=
  congrArg (fun P : E →L[ℝ] D => P X) (actualCoadjointOrbit_transport I ξ g)

abbrev ActualCoadjointRangeAt (ξ : D) (g : G) :=
  LinearMap.range (actualOrbitDerivativeAt I ξ g)

def actualCoadjointRangeTransport (ξ : D) (g : G) :
    ActualCoadjointRangeAt I ξ (1 : G) →ₗ[ℝ] ActualCoadjointRangeAt I ξ g where
  toFun v := ⟨actualCoadjointOperator I g v.val, by
    obtain ⟨X,hX⟩ := v.property
    refine ⟨mfderiv I I (fun h : G => g*h) 1 X,?_⟩
    exact (actualOrbitDerivativeAt_leftTranslation I ξ g X).trans
      (congrArg (actualCoadjointOperator I g) hX)⟩
  map_add' _ _ := Subtype.ext ((actualCoadjointOperator I g).map_add _ _)
  map_smul' _ _ := Subtype.ext ((actualCoadjointOperator I g).map_smul _ _)

theorem actualCoadjointRangeTransport_bijective (ξ : D) (g : G) :
    Function.Bijective (actualCoadjointRangeTransport I ξ g) := by
  refine ⟨?_,?_⟩
  · intro v w h
    exact Subtype.ext (actualCoadjointOperator_injective I g (congrArg Subtype.val h))
  · intro w
    obtain ⟨V,hV⟩ := w.property
    obtain ⟨X,hX⟩ := leftTranslation_native_derivative_surjective I g V
    let v : ActualCoadjointRangeAt I ξ (1 : G) :=
      ⟨actualOrbitDerivativeAt I ξ 1 X,⟨X,rfl⟩⟩
    refine ⟨v,Subtype.ext ?_⟩
    change actualCoadjointOperator I g (actualOrbitDerivativeAt I ξ 1 X) = w.val
    rw [← actualOrbitDerivativeAt_leftTranslation I ξ g X]
    let P : E →L[ℝ] E := mfderiv I I (fun h : G => g*h) 1
    change actualOrbitDerivativeAt I ξ g (P X) = w.val
    exact (congrArg (actualOrbitDerivativeAt I ξ g) (show P X = V from hX)).trans hV

/-- Actual equivariance identifies the full images, not just their ranks. -/
def actualCoadjointRangeEquiv (ξ : D) (g : G) :
    ActualCoadjointRangeAt I ξ (1 : G) ≃ₗ[ℝ] ActualCoadjointRangeAt I ξ g :=
  LinearEquiv.ofBijective (actualCoadjointRangeTransport I ξ g)
    (actualCoadjointRangeTransport_bijective I ξ g)

theorem actualCoadjointOrbit_constant_rank (ξ : D) (g : G) :
    Module.finrank ℝ (ActualCoadjointRangeAt I ξ g) =
      Module.finrank ℝ (ActualCoadjointRangeAt I ξ (1 : G)) :=
  (actualCoadjointRangeEquiv I ξ g).symm.finrank_eq

#print axioms leftTranslation_native_derivative_surjective
#print axioms actualOrbitDerivativeAt_leftTranslation
#print axioms actualCoadjointRangeTransport_bijective
#print axioms actualCoadjointOrbit_constant_rank
end CannasHarness.Smooth.Ch22HW17.NativeGroup
