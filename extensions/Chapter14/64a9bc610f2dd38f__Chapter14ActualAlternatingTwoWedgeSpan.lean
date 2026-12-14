import CannasHarness.Chapter14ActualAlternatingTwoKernelSplit
import CannasHarness.Chapter14ActualNativeComplexCotangent
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The book's three degree-two wedge subspaces in the actual native fiber

Use a basis of each true tangent kernel to show that the image of each
alternating extension is the full span of the specified determinant wedges
of actual complexified cotangent vectors. The proof is finite dimensional
and pointwise, and uses no stock bundled exterior algebra.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
noncomputable section

open scoped BigOperators
open Module
namespace CannasHarness.Chapter14ActualComplexification

section FiniteExpansions

variable {P N : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup N] [Module ℂ N]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

def altTwoEvalLin (x y : P) : ActualAltTwo P →ₗ[ℂ] ℂ where
  toFun f := altTwoEval f x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem altTwo_eval_sum {ι : Type*} (s : Finset ι) (f : ι → ActualAltTwo P) (x y : P) :
    altTwoEval (∑ i ∈ s, f i) x y = ∑ i ∈ s, altTwoEval (f i) x y :=
  map_sum (altTwoEvalLin x y) f s

theorem altTwo_eval_form_smul (c : ℂ) (f : ActualAltTwo P) (x y : P) :
    altTwoEval (c • f) x y = c * altTwoEval f x y := rfl

theorem cx_pair_basis_eval (a : Basis ι ℂ P) (b : Basis κ ℂ N)
    (p : ActualMixedPairing P N) (x : P) (y : N) :
    (∑ i, ∑ j, a.coord i x * b.coord j y * p (a i) (b j)) = p x y := by
  conv_rhs => rw [← a.sum_repr x, ← b.sum_repr y]
  simp only [Basis.coord_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cx_alt_two_pure_basis_wedges (a : Basis ι ℂ P) (f : ActualAltTwo P) :
    f = (1/2 : ℂ) • ∑ i, ∑ j, altTwoEval f (a i) (a j) •
      altTwoCovectorWedge (a.coord i) (a.coord j) := by
  classical
  apply altTwo_ext
  intro x y
  have hx := cx_pair_basis_eval a a (altTwoPair f) x y
  have hy := cx_pair_basis_eval a a (altTwoPair f) y x
  simp only [altTwoPair_apply] at hx hy
  simp only [altTwo_eval_form_smul, altTwo_eval_sum, altTwo_covector_wedge_eval]
  have h : (∑ i, ∑ j, altTwoEval f (a i) (a j) *
        (a.coord i x * a.coord j y - a.coord i y * a.coord j x)) =
      altTwoEval f x y - altTwoEval f y x := by
    rw [← hx, ← hy, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, altTwo_eval_swap f x y]
  ring

theorem cx_mixed_pair_basis_products (a : Basis ι ℂ P) (b : Basis κ ℂ N)
    (p : ActualMixedPairing P N) :
    p = ∑ i, ∑ j, p (a i) (b j) • (a.coord i).smulRight (b.coord j) := by
  classical
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul]
  rw [← cx_pair_basis_eval a b p x y]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end FiniteExpansions

section ThreeLinearEmbeddings

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)

def cxAltTwoEmbed20 : ActualAltTwo (PosKernel A) →ₗ[ℂ] ActualAltTwo W where
  toFun := cxAltTwoExtend20 A hA
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def cxAltTwoEmbed11 : ActualMixedPairing (PosKernel A) (NegKernel A) →ₗ[ℂ] ActualAltTwo W where
  toFun := cxAltTwoExtend11 A hA
  map_add' f g := by
    apply altTwo_ext
    intro x y
    change altTwoEval (cxAltTwoExtend11 A hA (f + g)) x y =
      altTwoEval (cxAltTwoExtend11 A hA f) x y + altTwoEval (cxAltTwoExtend11 A hA g) x y
    simp only [cx_alt_two_extend11_eval, LinearMap.add_apply]
    abel
  map_smul' c f := by
    apply altTwo_ext
    intro x y
    change altTwoEval (cxAltTwoExtend11 A hA (c • f)) x y =
      c * altTwoEval (cxAltTwoExtend11 A hA f) x y
    simp only [cx_alt_two_extend11_eval, LinearMap.smul_apply, smul_eq_mul]
    ring

def cxAltTwoEmbed02 : ActualAltTwo (NegKernel A) →ₗ[ℂ] ActualAltTwo W where
  toFun := cxAltTwoExtend02 A hA
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem cx_alt_two_embed20_inj : Function.Injective (cxAltTwoEmbed20 A hA) := by
  intro f g h
  apply altTwo_ext
  intro x y
  have hh := congrArg (fun ω : ActualAltTwo W => altTwoEval ω (x : W) (y : W)) h
  change altTwoEval (cxAltTwoExtend20 A hA f) (x : W) (y : W) =
    altTwoEval (cxAltTwoExtend20 A hA g) (x : W) (y : W) at hh
  simpa only [cx_alt_two_extend20_eval, pos_kernel_map_pos] using hh

theorem cx_alt_two_embed11_inj : Function.Injective (cxAltTwoEmbed11 A hA) := by
  intro f g h
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have hh := congrArg (fun ω : ActualAltTwo W => altTwoEval ω (x : W) (y : W)) h
  change altTwoEval (cxAltTwoExtend11 A hA f) (x : W) (y : W) =
    altTwoEval (cxAltTwoExtend11 A hA g) (x : W) (y : W) at hh
  simpa [cx_alt_two_extend11_eval] using hh

theorem cx_alt_two_embed02_inj : Function.Injective (cxAltTwoEmbed02 A hA) := by
  intro f g h
  apply altTwo_ext
  intro x y
  have hh := congrArg (fun ω : ActualAltTwo W => altTwoEval ω (x : W) (y : W)) h
  change altTwoEval (cxAltTwoExtend02 A hA f) (x : W) (y : W) =
    altTwoEval (cxAltTwoExtend02 A hA g) (x : W) (y : W) at hh
  simpa only [cx_alt_two_extend02_eval, neg_kernel_map_neg] using hh

end ThreeLinearEmbeddings

section NativeWedgeSubspaces

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (J : V →L[ℝ] V) (hJ : ∀ z, J (J z) = -z)

abbrev cxTwoJ := cxExtend V J.toLinearMap
abbrev cxTwoJSquare := cx_extend_square V J.toLinearMap hJ
abbrev NativeCotangentType (mu : ℂ) := cxType (cxNativeCotangentOperator V J) mu

theorem cx_actual_native_covector_eval (mu : ℂ) (hmu : mu*mu = -1)
    (f : NativeCotangentType V J mu) (z : Cx V) :
    cxNativeCotangentCompare V (f : NativeComplexCotangent V) z =
      cxNativeCotangentTypeDual V J hJ mu hmu f
        (cxTypeMap (cxTwoJ V J) (cxTwoJSquare V J hJ) mu hmu z) := by
  let C := cxNativeCotangentTypeComparison V J mu
  let D := cxDualTypeEquiv (cxTwoJ V J) (cxTwoJSquare V J hJ) mu hmu
  change (C f : TensorDual V) z = D (C f)
    (cxTypeMap (cxTwoJ V J) (cxTwoJSquare V J hJ) mu hmu z)
  conv_lhs => rw [← D.symm_apply_apply (C f)]
  exact cx_dual_type_equiv_extend _ _ _ _ _ z

def cxNativeWedge (mu nu : ℂ)
    (f : NativeCotangentType V J mu) (g : NativeCotangentType V J nu) : ActualAltTwo (Cx V) :=
  altTwoCovectorWedge
    (cxNativeCotangentCompare V (f : NativeComplexCotangent V))
    (cxNativeCotangentCompare V (g : NativeComplexCotangent V))

def cxNativeWedgeSpan (mu nu : ℂ) : Submodule ℂ (ActualAltTwo (Cx V)) :=
  Submodule.span ℂ {w | ∃ (f : NativeCotangentType V J mu) (g : NativeCotangentType V J nu),
    cxNativeWedge V J mu nu f g = w}

theorem cx_native_wedge_in_span (mu nu : ℂ)
    (f : NativeCotangentType V J mu) (g : NativeCotangentType V J nu) :
    cxNativeWedge V J mu nu f g ∈ cxNativeWedgeSpan V J mu nu :=
  Submodule.subset_span ⟨f,g,rfl⟩

theorem cx_native_wedge20_literal (f g : NativeCotangentType V J Complex.I) :
    cxNativeWedge V J Complex.I Complex.I f g =
      cxAltTwoEmbed20 (cxTwoJ V J) (cxTwoJSquare V J hJ)
        (altTwoCovectorWedge (cxNativeCotangentTypeDual V J hJ Complex.I Complex.I_mul_I f)
          (cxNativeCotangentTypeDual V J hJ Complex.I Complex.I_mul_I g)) := by
  apply altTwo_ext
  intro x y
  change altTwoEval (cxNativeWedge V J Complex.I Complex.I f g) x y =
    altTwoEval (cxAltTwoExtend20 (cxTwoJ V J) (cxTwoJSquare V J hJ)
      (altTwoCovectorWedge (cxNativeCotangentTypeDual V J hJ Complex.I Complex.I_mul_I f)
        (cxNativeCotangentTypeDual V J hJ Complex.I Complex.I_mul_I g))) x y
  rw [cx_alt_two_extend20_eval]
  simp only [cxNativeWedge, altTwo_covector_wedge_eval,
    cx_actual_native_covector_eval V J hJ Complex.I Complex.I_mul_I]

theorem cx_native_wedge11_literal (f : NativeCotangentType V J Complex.I)
    (g : NativeCotangentType V J (-Complex.I)) :
    cxNativeWedge V J Complex.I (-Complex.I) f g =
      cxAltTwoEmbed11 (cxTwoJ V J) (cxTwoJSquare V J hJ)
        ((cxNativeCotangentTypeDual V J hJ Complex.I Complex.I_mul_I f).smulRight
          (cxNativeCotangentTypeDual V J hJ (-Complex.I) cx_neg_I_mul_neg_I g)) := by
  apply altTwo_ext
  intro x y
  change altTwoEval (cxNativeWedge V J Complex.I (-Complex.I) f g) x y =
    altTwoEval (cxAltTwoExtend11 (cxTwoJ V J) (cxTwoJSquare V J hJ)
      ((cxNativeCotangentTypeDual V J hJ Complex.I Complex.I_mul_I f).smulRight
        (cxNativeCotangentTypeDual V J hJ (-Complex.I) cx_neg_I_mul_neg_I g))) x y
  rw [cx_alt_two_extend11_eval]
  simp only [cxNativeWedge, altTwo_covector_wedge_eval, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
    cx_actual_native_covector_eval V J hJ Complex.I Complex.I_mul_I,
    cx_actual_native_covector_eval V J hJ (-Complex.I) cx_neg_I_mul_neg_I]

theorem cx_native_wedge02_literal (f g : NativeCotangentType V J (-Complex.I)) :
    cxNativeWedge V J (-Complex.I) (-Complex.I) f g =
      cxAltTwoEmbed02 (cxTwoJ V J) (cxTwoJSquare V J hJ)
        (altTwoCovectorWedge (cxNativeCotangentTypeDual V J hJ (-Complex.I) cx_neg_I_mul_neg_I f)
          (cxNativeCotangentTypeDual V J hJ (-Complex.I) cx_neg_I_mul_neg_I g)) := by
  apply altTwo_ext
  intro x y
  change altTwoEval (cxNativeWedge V J (-Complex.I) (-Complex.I) f g) x y =
    altTwoEval (cxAltTwoExtend02 (cxTwoJ V J) (cxTwoJSquare V J hJ)
      (altTwoCovectorWedge (cxNativeCotangentTypeDual V J hJ (-Complex.I) cx_neg_I_mul_neg_I f)
        (cxNativeCotangentTypeDual V J hJ (-Complex.I) cx_neg_I_mul_neg_I g))) x y
  rw [cx_alt_two_extend02_eval]
  simp only [cxNativeWedge, altTwo_covector_wedge_eval,
    cx_actual_native_covector_eval V J hJ (-Complex.I) cx_neg_I_mul_neg_I]

theorem cx_actual_finite_complexification : FiniteDimensional ℂ (Cx V) :=
  ((Basis.ofVectorSpace ℝ V).baseChange ℂ).finiteDimensional_of_finite

theorem cx_native_wedge_span20 :
    cxNativeWedgeSpan V J Complex.I Complex.I =
      LinearMap.range (cxAltTwoEmbed20 (cxTwoJ V J) (cxTwoJSquare V J hJ)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w ⟨f,g,rfl⟩
    rw [cx_native_wedge20_literal V J hJ]
    exact LinearMap.mem_range_self _ _
  · rintro w ⟨f,rfl⟩
    letI := cx_actual_finite_complexification V
    let b := Basis.ofVectorSpace ℂ (PosKernel (cxTwoJ V J))
    let D := cxNativeCotangentTypeDual V J hJ Complex.I Complex.I_mul_I
    let L := cxAltTwoEmbed20 (cxTwoJ V J) (cxTwoJSquare V J hJ)
    have H := congrArg L (cx_alt_two_pure_basis_wedges b f)
    simp only [map_smul, map_sum] at H
    change L f ∈ cxNativeWedgeSpan V J Complex.I Complex.I
    rw [H]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    have Q := cx_native_wedge20_literal V J hJ (D.symm (b.coord i)) (D.symm (b.coord j))
    change cxNativeWedge V J Complex.I Complex.I _ _ =
      L (altTwoCovectorWedge (D (D.symm (b.coord i))) (D (D.symm (b.coord j)))) at Q
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at Q
    rw [← Q]
    exact cx_native_wedge_in_span _ _ _ _ _ _

theorem cx_native_wedge_span11 :
    cxNativeWedgeSpan V J Complex.I (-Complex.I) =
      LinearMap.range (cxAltTwoEmbed11 (cxTwoJ V J) (cxTwoJSquare V J hJ)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w ⟨f,g,rfl⟩
    rw [cx_native_wedge11_literal V J hJ]
    exact LinearMap.mem_range_self _ _
  · rintro w ⟨f,rfl⟩
    letI := cx_actual_finite_complexification V
    let a := Basis.ofVectorSpace ℂ (PosKernel (cxTwoJ V J))
    let b := Basis.ofVectorSpace ℂ (NegKernel (cxTwoJ V J))
    let D := cxNativeCotangentTypeDual V J hJ Complex.I Complex.I_mul_I
    let E := cxNativeCotangentTypeDual V J hJ (-Complex.I) cx_neg_I_mul_neg_I
    let L := cxAltTwoEmbed11 (cxTwoJ V J) (cxTwoJSquare V J hJ)
    have H := congrArg L (cx_mixed_pair_basis_products a b f)
    simp only [map_smul, map_sum] at H
    change L f ∈ cxNativeWedgeSpan V J Complex.I (-Complex.I)
    rw [H]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    have Q := cx_native_wedge11_literal V J hJ (D.symm (a.coord i)) (E.symm (b.coord j))
    change cxNativeWedge V J Complex.I (-Complex.I) _ _ =
      L ((D (D.symm (a.coord i))).smulRight (E (E.symm (b.coord j)))) at Q
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at Q
    rw [← Q]
    exact cx_native_wedge_in_span _ _ _ _ _ _

theorem cx_native_wedge_span02 :
    cxNativeWedgeSpan V J (-Complex.I) (-Complex.I) =
      LinearMap.range (cxAltTwoEmbed02 (cxTwoJ V J) (cxTwoJSquare V J hJ)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w ⟨f,g,rfl⟩
    rw [cx_native_wedge02_literal V J hJ]
    exact LinearMap.mem_range_self _ _
  · rintro w ⟨f,rfl⟩
    letI := cx_actual_finite_complexification V
    let b := Basis.ofVectorSpace ℂ (NegKernel (cxTwoJ V J))
    let D := cxNativeCotangentTypeDual V J hJ (-Complex.I) cx_neg_I_mul_neg_I
    let L := cxAltTwoEmbed02 (cxTwoJ V J) (cxTwoJSquare V J hJ)
    have H := congrArg L (cx_alt_two_pure_basis_wedges b f)
    simp only [map_smul, map_sum] at H
    change L f ∈ cxNativeWedgeSpan V J (-Complex.I) (-Complex.I)
    rw [H]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    have Q := cx_native_wedge02_literal V J hJ (D.symm (b.coord i)) (D.symm (b.coord j))
    change cxNativeWedge V J (-Complex.I) (-Complex.I) _ _ =
      L (altTwoCovectorWedge (D (D.symm (b.coord i))) (D (D.symm (b.coord j)))) at Q
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at Q
    rw [← Q]
    exact cx_native_wedge_in_span _ _ _ _ _ _

def cxNativeAltTwoWedgeSplit : ActualAltTwo (Cx V) ≃ₗ[ℂ]
    (cxNativeWedgeSpan V J Complex.I Complex.I ×
      cxNativeWedgeSpan V J Complex.I (-Complex.I) ×
      cxNativeWedgeSpan V J (-Complex.I) (-Complex.I)) :=
  (cxAltTwoSplit (cxTwoJ V J) (cxTwoJSquare V J hJ)).trans
    (LinearEquiv.prodCongr
      ((LinearEquiv.ofInjective _ (cx_alt_two_embed20_inj (cxTwoJ V J) (cxTwoJSquare V J hJ))).trans
        (LinearEquiv.ofEq _ _ (cx_native_wedge_span20 V J hJ).symm))
      (LinearEquiv.prodCongr
        ((LinearEquiv.ofInjective _ (cx_alt_two_embed11_inj (cxTwoJ V J) (cxTwoJSquare V J hJ))).trans
          (LinearEquiv.ofEq _ _ (cx_native_wedge_span11 V J hJ).symm))
        ((LinearEquiv.ofInjective _ (cx_alt_two_embed02_inj (cxTwoJ V J) (cxTwoJSquare V J hJ))).trans
          (LinearEquiv.ofEq _ _ (cx_native_wedge_span02 V J hJ).symm))))

theorem cx_native_alt_two_wedge_split_sum (f : ActualAltTwo (Cx V)) :
    let c := cxNativeAltTwoWedgeSplit V J hJ f
    ((c.1 : ActualAltTwo (Cx V)) + (c.2.1 : ActualAltTwo (Cx V)) + (c.2.2 : ActualAltTwo (Cx V))) =
      f := by
  change (cxAltTwoSplit (cxTwoJ V J) (cxTwoJSquare V J hJ)).symm
    (cxAltTwoSplit (cxTwoJ V J) (cxTwoJSquare V J hJ) f) = f
  exact LinearEquiv.symm_apply_apply _ f

theorem cx_native_alt_two_wedge_split_inverse
    (c : cxNativeWedgeSpan V J Complex.I Complex.I ×
      cxNativeWedgeSpan V J Complex.I (-Complex.I) ×
      cxNativeWedgeSpan V J (-Complex.I) (-Complex.I)) :
    (cxNativeAltTwoWedgeSplit V J hJ).symm c =
      (c.1 : ActualAltTwo (Cx V)) + (c.2.1 : ActualAltTwo (Cx V)) + (c.2.2 : ActualAltTwo (Cx V)) := by
  let e := cxNativeAltTwoWedgeSplit V J hJ
  have h := cx_native_alt_two_wedge_split_sum V J hJ (e.symm c)
  change ((e (e.symm c)).1 : ActualAltTwo (Cx V)) +
    ((e (e.symm c)).2.1 : ActualAltTwo (Cx V)) + ((e (e.symm c)).2.2 : ActualAltTwo (Cx V)) =
    e.symm c at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

end NativeWedgeSubspaces

#print axioms altTwoEvalLin
#print axioms altTwo_eval_sum
#print axioms cx_pair_basis_eval
#print axioms cx_alt_two_pure_basis_wedges
#print axioms cx_mixed_pair_basis_products
#print axioms cxAltTwoEmbed20
#print axioms cxAltTwoEmbed11
#print axioms cxAltTwoEmbed02
#print axioms cx_alt_two_embed20_inj
#print axioms cx_alt_two_embed11_inj
#print axioms cx_alt_two_embed02_inj
#print axioms cx_actual_native_covector_eval
#print axioms cxNativeWedge
#print axioms cxNativeWedgeSpan
#print axioms cx_native_wedge_in_span
#print axioms cx_native_wedge20_literal
#print axioms cx_native_wedge11_literal
#print axioms cx_native_wedge02_literal
#print axioms cx_actual_finite_complexification
#print axioms cx_native_wedge_span20
#print axioms cx_native_wedge_span11
#print axioms cx_native_wedge_span02
#print axioms cxNativeAltTwoWedgeSplit
#print axioms cx_native_alt_two_wedge_split_sum
#print axioms cx_native_alt_two_wedge_split_inverse
end CannasHarness.Chapter14ActualComplexification
