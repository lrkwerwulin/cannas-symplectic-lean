import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Moving kernels of projections: the actual transport and its inverse

The product of the two complementary projections is included explicitly. The solution
does not choose a basis, orthogonal complement, or metric normal bundle.
-/

namespace Cannas.ActualMovingKernel

open scoped Ring

section Ring

variable {A : Type*} [Ring A]

/-- Transport a splitting for q to a nearby splitting for p. -/
def projectionTransport (p q : A) : A :=
  p * q + (1 - p) * (1 - q)

theorem projectionTransport_self (p : A) (hp : p * p = p) :
    projectionTransport p p = 1 := by
  calc
    projectionTransport p p = 1 - p - p + p * p + p * p := by
      unfold projectionTransport
      noncomm_ring
    _ = 1 := by rw [hp]; noncomm_ring

theorem projectionTransport_intertwines (p q : A)
    (hp : p * p = p) (hq : q * q = q) :
    p * projectionTransport p q = projectionTransport p q * q := by
  calc
    p * projectionTransport p q =
        (p * p) * q + (p - p * p) * (1 - q) := by
      unfold projectionTransport
      noncomm_ring
    _ = p * q := by rw [hp, sub_self, zero_mul, add_zero]
    _ = p * (q * q) + (1 - p) * (q - q * q) := by
      rw [hq, sub_self, mul_zero, add_zero]
    _ = projectionTransport p q * q := by
      unfold projectionTransport
      noncomm_ring

theorem projectionTransport_inverse_intertwines (p q : A)
    (hp : p * p = p) (hq : q * q = q)
    (hu : IsUnit (projectionTransport p q)) :
    q * (projectionTransport p q)⁻¹ʳ = (projectionTransport p q)⁻¹ʳ * p := by
  let S := projectionTransport p q
  have hS : p * S = S * q := projectionTransport_intertwines p q hp hq
  calc
    q * S⁻¹ʳ = (S⁻¹ʳ * S) * q * S⁻¹ʳ := by
      rw [Ring.inverse_mul_cancel S hu, one_mul]
    _ = S⁻¹ʳ * (S * q) * S⁻¹ʳ := by rw [mul_assoc S⁻¹ʳ S q]
    _ = S⁻¹ʳ * (p * S) * S⁻¹ʳ := by rw [← hS]
    _ = S⁻¹ʳ * p * (S * S⁻¹ʳ) := by simp only [mul_assoc]
    _ = S⁻¹ʳ * p := by rw [Ring.mul_inverse_cancel S hu, mul_one]

end Ring

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem projectionTransport_maps_kernel (p q : E →L[ℝ] E)
    (hp : p * p = p) (hq : q * q = q) (v : E) (hv : q v = 0) :
    p (projectionTransport p q v) = 0 := by
  have he := congrArg (fun T : E →L[ℝ] E => T v)
    (projectionTransport_intertwines p q hp hq)
  change p (projectionTransport p q v) = projectionTransport p q (q v) at he
  rw [he, hv, map_zero]

theorem projectionTransport_inverse_maps_kernel (p q : E →L[ℝ] E)
    (hp : p * p = p) (hq : q * q = q) (h : IsUnit (projectionTransport p q))
    (v : E) (hv : p v = 0) :
    q ((projectionTransport p q)⁻¹ʳ v) = 0 := by
  have he := congrArg (fun T : E →L[ℝ] E => T v)
    (projectionTransport_inverse_intertwines p q hp hq h)
  change q ((projectionTransport p q)⁻¹ʳ v) = (projectionTransport p q)⁻¹ʳ (p v) at he
  rw [he, hv, map_zero]

theorem operator_inverse_apply_apply (S : E →L[ℝ] E) (h : IsUnit S) (v : E) :
    S⁻¹ʳ (S v) = v :=
  congrArg (fun T : E →L[ℝ] E => T v) (Ring.inverse_mul_cancel S h)

theorem operator_apply_inverse_apply (S : E →L[ℝ] E) (h : IsUnit S) (v : E) :
    S (S⁻¹ʳ v) = v :=
  congrArg (fun T : E →L[ℝ] E => T v) (Ring.mul_inverse_cancel S h)

/-- The literal kernels, with their subspace topology, are continuously linearly equivalent. -/
noncomputable def projectionTransport_kernelEquiv (p q : E →L[ℝ] E)
    (hp : p * p = p) (hq : q * q = q) (h : IsUnit (projectionTransport p q)) :
    q.ker ≃L[ℝ] p.ker where
  toFun x := ⟨projectionTransport p q x,
    projectionTransport_maps_kernel p q hp hq x x.2⟩
  invFun y := ⟨(projectionTransport p q)⁻¹ʳ y,
    projectionTransport_inverse_maps_kernel p q hp hq h y y.2⟩
  left_inv x := Subtype.ext (operator_inverse_apply_apply _ h x)
  right_inv y := Subtype.ext (operator_apply_inverse_apply _ h y)
  map_add' x y := Subtype.ext (map_add (projectionTransport p q) (x : E) (y : E))
  map_smul' a x := Subtype.ext (map_smul (projectionTransport p q) a (x : E))
  continuous_toFun :=
    ((projectionTransport p q).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((projectionTransport p q)⁻¹ʳ.continuous.comp continuous_subtype_val).subtype_mk _

end Operators

end Cannas.ActualMovingKernel
