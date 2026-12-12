import CannasHarness.Chapter30ActualParametricPencilNondegeneracy
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Actual native inverse-contraction with the original negative sign.
The one-form target dimension follows from the finite-dimensional
duality itself, not from a reference global symplectic form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Filter Function Topology Manifold Module Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Alt1" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "Alt2" => (E [⋀^Fin 2]→L[ℝ] ℝ)

variable [FiniteDimensional ℝ E]

/-- The true curry-left contraction is invertible at any actual
pointwise nondegenerate alternating two-form. No nonempty manifold
or extra reference form enters the dimension argument. -/
theorem actual_native_curryLeft_invertible (A : Alt2) (hA : actualNativeLeftNondegenerate A) :
    A.curryLeft.IsInvertible := by
  let D : Module.Dual ℝ E ≃ₗ[ℝ] (E→L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let C : Module.Dual ℝ E ≃ₗ[ℝ] Alt1 :=
    D.trans (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ)
      (0:Fin 1)).toLinearEquiv
  letI : FiniteDimensional ℝ Alt1 :=
    FiniteDimensional.of_injective C.symm.toLinearMap C.symm.injective
  have hd : finrank ℝ E=finrank ℝ Alt1 :=
    (Subspace.dual_finrank_eq (K:=ℝ) (V:=E)).symm.trans C.finrank_eq
  have h : Function.Injective A.curryLeft := by
    change Function.Injective A.curryLeft.toLinearMap
    rw [← LinearMap.ker_eq_bot]
    rw [Submodule.eq_bot_iff]
    intro u hu
    apply hA u
    intro v
    exact congrArg (fun B : Alt1 => B ![v]) hu
  let e := A.curryLeft.toLinearMap.linearEquivOfInjective h hd
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] in
/-- Literal pointwise original field (with zero supplied by the
standard inverse outside its regular locus), not a selected field
with assumed smoothness. -/
def actualNativeSignedPencilField (A B : Form E M 2) (P : Form E M 1)
    (s : ℝ) (p : M) : TangentSpace IE p :=
  (show Alt2 from actualNativeCouplingAffine A B s p).curryLeft.inverse (-P p)

theorem actual_native_signed_pencil_contraction (A B : Form E M 2) (P : Form E M 1)
    (s : ℝ) (p : M)
    (hnd : actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine A B s p)) (v : E) :
    Form.eval₂ (actualNativeCouplingAffine A B s) p (actualNativeSignedPencilField A B P s p) v=
      -Form.eval₁ P p v := by
  let Ω : Alt2 := actualNativeCouplingAffine A B s p
  change Ω.curryLeft (Ω.curryLeft.inverse (-P p)) ![v]=_
  rw [(actual_native_curryLeft_invertible Ω hnd).self_apply_inverse]
  rfl

/-- Uniqueness of the real signed equation at the genuine nondegenerate
point, in its actual native tangent fibre. -/
theorem actual_native_signed_pencil_solution_unique (A B : Form E M 2) (P : Form E M 1)
    (s : ℝ) (p : M)
    (hnd : actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine A B s p))
    (u : E) (hu : ∀ v : E, Form.eval₂ (actualNativeCouplingAffine A B s) p u v=-Form.eval₁ P p v) :
    u=actualNativeSignedPencilField A B P s p := by
  let Ω : Alt2 := actualNativeCouplingAffine A B s p
  let X : E := actualNativeSignedPencilField A B P s p
  have h : u-X=0 := by
    apply hnd
    intro v
    change Ω.curryLeft (u-X) ![v]=0
    rw [map_sub]
    change Form.eval₂ (actualNativeCouplingAffine A B s) p u v-
      Form.eval₂ (actualNativeCouplingAffine A B s) p X v=0
    rw [hu v,actual_native_signed_pencil_contraction A B P s p hnd v,sub_self]
  exact sub_eq_zero.mp h

omit [FiniteDimensional ℝ E] in
theorem actual_native_signed_pencil_field_zero_of_primitive_zero
    (A B : Form E M 2) (P : Form E M 1) (s : ℝ) (p : M) (hp : P p=0) :
    actualNativeSignedPencilField A B P s p=0 := by
  unfold actualNativeSignedPencilField
  rw [hp,neg_zero,map_zero]

#print axioms actual_native_curryLeft_invertible
#print axioms actual_native_signed_pencil_contraction
#print axioms actual_native_signed_pencil_solution_unique
#print axioms actual_native_signed_pencil_field_zero_of_primitive_zero
end CannasHarness.Smooth.Ch30ActualCircleCoupling
