import CannasHarness.Ch22LiePoissonJacobi
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.StdBasis

/-! Cannas Homework 17(6)–(8), printed p.139/PDF147:b003.
No prior analytic model or Poisson axioms are supplied. For an
arbitrary finite-dimensional real Lie algebra, use a finite real
coordinate space equivalent to the actual algebraic dual, and transport
the existing Lie bracket to the continuous cotangent space. The
resulting operation is the literal dual-evaluation formula. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

noncomputable section
open scoped ContDiff

namespace CannasHarness.Smooth.Ch22LiePoissonFinite
open Ch22LiePoissonCore Ch22LiePoissonJacobi

section Transport

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [LieRing L] [LieAlgebra ℝ L]

private def bracketAt (Z : L ≃ₗ[ℝ] Cotangent E) (a : Cotangent E) :
    Cotangent E →ₗ[ℝ] Cotangent E where
  toFun b := Z ⁅Z.symm a, Z.symm b⁆
  map_add' b c := by simp only [map_add, lie_add]
  map_smul' r b := by simp [lie_smul]

private def bracketLinear (Z : L ≃ₗ[ℝ] Cotangent E) :
    Cotangent E →ₗ[ℝ] Cotangent E →L[ℝ] Cotangent E where
  toFun a := LinearMap.toContinuousLinearMap (bracketAt Z a)
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro c
    change Z ⁅Z.symm (a + b), Z.symm c⁆ = Z ⁅Z.symm a, Z.symm c⁆ + Z ⁅Z.symm b, Z.symm c⁆
    rw [map_add, add_lie, map_add]
  map_smul' r a := by
    apply ContinuousLinearMap.ext
    intro c
    change Z ⁅Z.symm (r • a), Z.symm c⁆ = r • Z ⁅Z.symm a, Z.symm c⁆
    rw [map_smul, smul_lie, map_smul]

/-- In finite dimensions the actual transported bracket is continuous and
bilinear, with no independent continuity assumption. -/
def transportedBracket (Z : L ≃ₗ[ℝ] Cotangent E) : Ch22LiePoissonCore.Bracket E :=
  { toLinearMap := bracketLinear Z
    cont := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ)
      (E := Cotangent E) (F' := Cotangent E →L[ℝ] Cotangent E) (bracketLinear Z) }

theorem transportedBracket_apply (Z : L ≃ₗ[ℝ] Cotangent E) (a b : Cotangent E) :
    transportedBracket Z a b = Z ⁅Z.symm a, Z.symm b⁆ :=
  rfl

theorem transportedBracket_skew (Z : L ≃ₗ[ℝ] Cotangent E) (a b : Cotangent E) :
    transportedBracket Z a b = -transportedBracket Z b a := by
  rw [transportedBracket_apply, transportedBracket_apply,
    ← lie_skew (Z.symm a) (Z.symm b), map_neg]

omit [LieAlgebra ℝ L] in
private theorem lie_cyclic_left (a b c : L) :
    ⁅⁅a, b⁆, c⁆ + ⁅⁅b, c⁆, a⁆ + ⁅⁅c, a⁆, b⁆ = 0 := by
  calc
    _ = -(⁅c, ⁅a, b⁆⁆ + ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆) := by
      rw [← lie_skew ⁅a, b⁆ c, ← lie_skew ⁅b, c⁆ a, ← lie_skew ⁅c, a⁆ b]
      abel
    _ = 0 := by rw [lie_jacobi c a b, neg_zero]

theorem transportedBracket_jacobi (Z : L ≃ₗ[ℝ] Cotangent E) (a b c : Cotangent E) :
    transportedBracket Z (transportedBracket Z a b) c +
      transportedBracket Z (transportedBracket Z b c) a +
      transportedBracket Z (transportedBracket Z c a) b = 0 := by
  simp only [transportedBracket_apply, LinearEquiv.symm_apply_apply, ← map_add,
    lie_cyclic_left, map_zero]

end Transport

section Bidual

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup L] [Module ℝ L]

/-- Evaluate transported Lie algebra vectors at a coordinate point.
This is an actual linear equivalence to the algebraic dual. -/
def coordinatesToDual (Z : L ≃ₗ[ℝ] Cotangent E) : E ≃ₗ[ℝ] Module.Dual ℝ L :=
  (Module.evalEquiv ℝ E).trans
    (Z.trans (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] Cotangent E).symm).dualMap

theorem coordinatesToDual_apply (Z : L ≃ₗ[ℝ] Cotangent E) (x : E) (a : L) :
    coordinatesToDual Z x a = Z a x :=
  rfl

end Bidual

section AllLieAlgebras

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The smooth real coordinate space realizing the finite-dimensional dual. -/
abbrev DualModel := Fin (Module.finrank ℝ L) → ℝ

/-- A coordinate identification of Lie algebra vectors with derivatives on
the real model, giving the usual bidual identification. -/
def coordinateCotangent : L ≃ₗ[ℝ] Cotangent (DualModel L) :=
  (Module.finBasis ℝ L).equivFun.trans
    ((Pi.basisFun ℝ (Fin (Module.finrank ℝ L))).toDualEquiv.trans
      LinearMap.toContinuousLinearMap)

def algebraicDualPoint : DualModel L ≃ₗ[ℝ] Module.Dual ℝ L :=
  coordinatesToDual (coordinateCotangent L)

def derivativeInLie (f : DualModel L → ℝ) (x : DualModel L) : L :=
  (coordinateCotangent L).symm (fderiv ℝ f x)

def liePoisson (f g : DualModel L → ℝ) : DualModel L → ℝ :=
  poisson (transportedBracket (coordinateCotangent L)) f g

def lieJacobiator (f g h : DualModel L → ℝ) : DualModel L → ℝ :=
  jacobiator (transportedBracket (coordinateCotangent L)) f g h

/-- The actual bidual identity: evaluation of the differential on any
tangent direction equals evaluation of the represented Lie algebra vector
on that same algebraic dual direction. -/
theorem derivativeInLie_evaluation (f : DualModel L → ℝ) (x v : DualModel L) :
    fderiv ℝ f x v = algebraicDualPoint L v (derivativeInLie L f x) := by
  unfold algebraicDualPoint derivativeInLie
  rw [coordinatesToDual_apply, LinearEquiv.apply_symm_apply]

/-- This is exactly the printed pairing on the actual algebraic dual.
The derivative inputs are Lie algebra vectors, not free symbols. -/
theorem liePoisson_formula (f g : DualModel L → ℝ) (x : DualModel L) :
    liePoisson L f g x =
      algebraicDualPoint L x ⁅derivativeInLie L f x, derivativeInLie L g x⁆ := by
  unfold liePoisson poisson algebraicDualPoint derivativeInLie
  rw [transportedBracket_apply, coordinatesToDual_apply]

theorem liePoisson_smooth {f g : DualModel L → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (liePoisson L f g) :=
  poisson_smooth _ hf hg

/-- Exercise 17(6), with actual smooth functions and literal products. -/
theorem liePoisson_leibniz (f : DualModel L → ℝ) {g h : DualModel L → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (x : DualModel L) :
    liePoisson L f (g * h) x = g x * liePoisson L f h x + h x * liePoisson L f g x :=
  poisson_mul_right _ f (hg.differentiable (by simp)) (hh.differentiable (by simp)) x

theorem liePoisson_skew (f g : DualModel L → ℝ) (x : DualModel L) :
    liePoisson L f g x = -liePoisson L g f x :=
  poisson_skew _ (transportedBracket_skew (coordinateCotangent L)) f g x

/-- Exercise 17(7): smooth skew trilinear derivation, expressed by first-slot
linearity/Leibniz, first transposition, and cyclic invariance. The latter
transports every first-slot law to both remaining slots. -/
theorem lieJacobiator_trivector {f g h i : DualModel L → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hi : ContDiff ℝ ∞ i) (r : ℝ) (x : DualModel L) :
    ContDiff ℝ ∞ (lieJacobiator L f g h) ∧
      lieJacobiator L g h f x = lieJacobiator L f g h x ∧
      lieJacobiator L g f h x = -lieJacobiator L f g h x ∧
      lieJacobiator L (f + g) h i x = lieJacobiator L f h i x + lieJacobiator L g h i x ∧
      lieJacobiator L (r • f) g h x = r * lieJacobiator L f g h x ∧
      lieJacobiator L (f * g) h i x =
        f x * lieJacobiator L g h i x + g x * lieJacobiator L f h i x ∧
      lieJacobiator L h (f * g) i x =
        f x * lieJacobiator L h g i x + g x * lieJacobiator L h f i x ∧
      lieJacobiator L h i (f * g) x =
        f x * lieJacobiator L h i g x + g x * lieJacobiator L h i f x :=
  ⟨jacobiator_smooth _ hf hg hh, jacobiator_cyclic _ f g h x,
    jacobiator_swap_first_two _ (transportedBracket_skew (coordinateCotangent L)) hf hg hh x,
    jacobiator_add_first _ (transportedBracket_skew (coordinateCotangent L)) hf hg hh hi x,
    jacobiator_smul_first _ (transportedBracket_skew (coordinateCotangent L)) hf hg hh r x,
    jacobiator_mul_first _ (transportedBracket_skew (coordinateCotangent L)) hf hg hh hi x,
    jacobiator_mul_second _ (transportedBracket_skew (coordinateCotangent L)) hf hg hh hi x,
    jacobiator_mul_third _ (transportedBracket_skew (coordinateCotangent L)) hf hg hh hi x⟩

/-- Exercise 17(8): the actual function Jacobiator is identically zero
for every finite-dimensional real Lie algebra. -/
theorem lieJacobiator_zero {f g h : DualModel L → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    lieJacobiator L f g h = 0 :=
  jacobiator_zero _ (transportedBracket_skew (coordinateCotangent L))
    (transportedBracket_jacobi (coordinateCotangent L)) hf hg hh

end AllLieAlgebras
end CannasHarness.Smooth.Ch22LiePoissonFinite
