import CannasHarness.Chapter14ActualAlternatingTwoWedgeSpan
import Mathlib.Geometry.Manifold.IsManifold.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 720000
noncomputable section
open scoped TensorProduct Manifold

namespace ActualCannasCh14AlternatingTwoRAW
open CannasHarness.Chapter14ActualComplexification

section TrueNativeTangent
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem original_degree_two_actual_native_kernel_restrictions (x : M)
    (J : TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x)
    (hj : ∀ z : TangentSpace 𝓘(ℝ,E) x, J (J z) = -z) :
    let T := TangentSpace 𝓘(ℝ,E) x
    let Z := ℂ ⊗[ℝ] T
    let A : Z →ₗ[ℂ] Z := J.toLinearMap.baseChange ℂ
    let P := (A - Complex.I • (LinearMap.id : Z →ₗ[ℂ] Z)).ker
    let N := (A - (-Complex.I) • (LinearMap.id : Z →ₗ[ℂ] Z)).ker
    Nonempty ((Z [⋀^Fin 2]→ₗ[ℂ] ℂ) ≃ₗ[ℂ]
        ((P [⋀^Fin 2]→ₗ[ℂ] ℂ) × (P →ₗ[ℂ] N →ₗ[ℂ] ℂ) × (N [⋀^Fin 2]→ₗ[ℂ] ℂ))) := by
  let T := TangentSpace 𝓘(ℝ,E) x
  let A : (ℂ ⊗[ℝ] T) →ₗ[ℂ] (ℂ ⊗[ℝ] T) := J.toLinearMap.baseChange ℂ
  have hA : ∀ z, A (A z) = -z := cx_extend_square T J.toLinearMap hj
  exact ⟨cxAltTwoSplit A hA⟩

end TrueNativeTangent

section SignedMiddles
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem original_degree_two_restrictions_are_literal (A : W →ₗ[ℂ] W)
    (hA : ∀ z, A (A z) = -z) :
    let P := (A - Complex.I • (LinearMap.id : W →ₗ[ℂ] W)).ker
    let N := (A - (-Complex.I) • (LinearMap.id : W →ₗ[ℂ] W)).ker
    ∃ S : (W [⋀^Fin 2]→ₗ[ℂ] ℂ) ≃ₗ[ℂ]
        ((P [⋀^Fin 2]→ₗ[ℂ] ℂ) × (P →ₗ[ℂ] N →ₗ[ℂ] ℂ) × (N [⋀^Fin 2]→ₗ[ℂ] ℂ)),
      (∀ (w : W [⋀^Fin 2]→ₗ[ℂ] ℂ) (p q : P), (S w).1 ![p,q] = w ![(p:W),(q:W)]) ∧
      (∀ (w : W [⋀^Fin 2]→ₗ[ℂ] ℂ) (p : P) (n : N), (S w).2.1 p n = w ![(p:W),(n:W)]) ∧
      (∀ (w : W [⋀^Fin 2]→ₗ[ℂ] ℂ) (n k : N), (S w).2.2 ![n,k] = w ![(n:W),(k:W)]) :=
  ⟨cxAltTwoSplit A hA, cx_alt_two_split_restrict20 A hA, cx_alt_two_split_restrict11 A hA,
    cx_alt_two_split_restrict02 A hA⟩

theorem original_mixed_pairing_extension_is_alternating_and_zero_on_both_pure_pairs
    (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (B : (A - Complex.I • (LinearMap.id : W →ₗ[ℂ] W)).ker →ₗ[ℂ]
      (A - (-Complex.I) • (LinearMap.id : W →ₗ[ℂ] W)).ker →ₗ[ℂ] ℂ) :
    let P := (A - Complex.I • (LinearMap.id : W →ₗ[ℂ] W)).ker
    let N := (A - (-Complex.I) • (LinearMap.id : W →ₗ[ℂ] W)).ker
    ∃ w : W [⋀^Fin 2]→ₗ[ℂ] ℂ,
      (∀ (p : P) (n : N), w ![(p:W),(n:W)] = B p n ∧ w ![(n:W),(p:W)] = -B p n) ∧
      (∀ (p q : P), w ![(p:W),(q:W)] = 0) ∧ (∀ (n k : N), w ![(n:W),(k:W)] = 0) := by
  refine ⟨cxAltTwoExtend11 A hA B, ?_, ?_, ?_⟩
  · intro p n
    constructor
    · change altTwoEval (cxAltTwoExtend11 A hA B) (p:W) (n:W) = B p n
      rw [cx_alt_two_extend11_eval]
      simp
      rfl
    · change altTwoEval (cxAltTwoExtend11 A hA B) (n:W) (p:W) = -B p n
      rw [cx_alt_two_extend11_eval]
      simp
      rfl
  · intro p q
    change altTwoEval (cxAltTwoExtend11 A hA B) (p:W) (q:W) = 0
    rw [cx_alt_two_extend11_eval]
    simp
  · intro p q
    change altTwoEval (cxAltTwoExtend11 A hA B) (p:W) (q:W) = 0
    rw [cx_alt_two_extend11_eval]
    simp

end SignedMiddles

section ExteriorSpans
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem original_degree_two_actual_cotangent_wedge_spans_sum
    (J : V →L[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) :
    let Z := ℂ ⊗[ℝ] V
    let Dual := ℂ ⊗[ℝ] (V →L[ℝ] ℝ)
    let A : Dual →ₗ[ℂ] Dual := (ContinuousLinearMap.lcomp ℝ J).baseChange ℂ
    let D := cxNativeCotangentCompare V
    let L := fun (a b : ℂ) => Submodule.span ℂ
      { w : Z [⋀^Fin 2]→ₗ[ℂ] ℂ |
        ∃ (f : (A - a • (LinearMap.id : Dual →ₗ[ℂ] Dual)).ker)
          (g : (A - b • (LinearMap.id : Dual →ₗ[ℂ] Dual)).ker),
          altTwoCovectorWedge (D (f:Dual)) (D (g:Dual)) = w }
    ∃ S : (Z [⋀^Fin 2]→ₗ[ℂ] ℂ) ≃ₗ[ℂ]
        (L Complex.I Complex.I × L Complex.I (-Complex.I) × L (-Complex.I) (-Complex.I)),
      (∀ w, (((S w).1 : Z [⋀^Fin 2]→ₗ[ℂ] ℂ) + ((S w).2.1 : Z [⋀^Fin 2]→ₗ[ℂ] ℂ)) +
        ((S w).2.2 : Z [⋀^Fin 2]→ₗ[ℂ] ℂ) = w) ∧
      (∀ c, S.symm c = ((c.1 : Z [⋀^Fin 2]→ₗ[ℂ] ℂ) + ((c.2.1 : Z [⋀^Fin 2]→ₗ[ℂ] ℂ))) +
        ((c.2.2 : Z [⋀^Fin 2]→ₗ[ℂ] ℂ))) := by
  exact ⟨cxNativeAltTwoWedgeSplit V J hJ, cx_native_alt_two_wedge_split_sum V J hJ,
    cx_native_alt_two_wedge_split_inverse V J hJ⟩

theorem original_wedge_sign_on_two_actual_tensor_vectors (f g : ℂ ⊗[ℝ] (V →L[ℝ] ℝ))
    (a b : ℂ) (u v : V) :
    let D := cxNativeCotangentCompare V
    let x := a ⊗ₜ[ℝ] u
    let y := b ⊗ₜ[ℝ] v
    altTwoCovectorWedge (D f) (D g) ![x,y] = D f x * D g y - D f y * D g x := by
  exact altTwo_covector_wedge_eval _ _ _ _

end ExteriorSpans

#print axioms original_degree_two_actual_native_kernel_restrictions
#print axioms original_degree_two_restrictions_are_literal
#print axioms original_mixed_pairing_extension_is_alternating_and_zero_on_both_pure_pairs
#print axioms original_degree_two_actual_cotangent_wedge_spans_sum
#print axioms original_wedge_sign_on_two_actual_tensor_vectors

end ActualCannasCh14AlternatingTwoRAW
