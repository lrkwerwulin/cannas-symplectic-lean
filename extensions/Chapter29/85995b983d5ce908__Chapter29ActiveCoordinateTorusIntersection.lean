import CannasHarness.Chapter28AnyActiveBasisExtension
import CannasHarness.Chapter28ActualNormalTorusExactness
import Mathlib.LinearAlgebra.Dual.Basis

/-! The actual monomial kernel is independent of the chosen ORIGINAL
period basis. Its intersection with the coordinate torus supported on
the complete active family is trivial, using the constructed integral
basis extension rather than assuming it. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Module
namespace CannasHarness.Chapter29ActiveCoordinateTorusIntersection
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28VertexActiveSupportBasis
open CannasHarness.Chapter28AnyActiveBasisExtension
variable {D I J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Fintype J] (Gamma : AddSubgroup D) (normal : I→Gamma) (s : Finset I)

/-- Actual integral character evaluation, on the unchanged Gamma. -/
def actualNormalCharacterEvaluation (z : s→Circle) : Module.Dual ℤ Gamma→ₗ[ℤ]Additive Circle where
  toFun f := ∑i,f (normal i.val)•Additive.ofMul (z i)
  map_add' f g := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [LinearMap.smul_apply,smul_eq_mul,Finset.smul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul]

omit [NormedSpace ℝ D] in
/-- Triviality on the actual basis-coordinate torus map implies
triviality on EVERY integral character of the unchanged lattice. -/
theorem actual_basis_kernel_all_characters (B : Basis J ℤ Gamma) (z : s→Circle)
    (hz : literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s) z=1)
    (f : Module.Dual ℤ Gamma) : (∏i,z i^(f (normal i.val)))=1 := by
  classical
  have he : actualNormalCharacterEvaluation Gamma normal s z=0 := by
    apply B.dualBasis.ext
    intro j
    have h := congrArg Additive.ofMul (congrFun hz j)
    change (∑i,B.dualBasis j (normal i.val)•Additive.ofMul (z i))=0
    simpa only [literalIntegerTorusMap,actualSelectedNormalCoordinates,MonoidHom.coe_mk,
      OneHom.coe_mk,Basis.dualBasis_apply,ofMul_prod,ofMul_zpow,
      Pi.one_apply,ofMul_one] using h
  have hf := congrArg (fun g : Module.Dual ℤ Gamma→ₗ[ℤ]Additive Circle ↦ g f) he
  have hm := congrArg Additive.toMul hf
  change (∑i,f (normal i.val)•Additive.ofMul (z i)).toMul=1 at hm
  simpa only [toMul_sum,toMul_zsmul,toMul_ofMul] using hm

omit [NormedSpace ℝ D] in
/-- Literal kernel equality for any two full bases of SAME Gamma. -/
theorem actual_normal_torus_kernel_basis_independent (B B' : Basis J ℤ Gamma) :
    (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s)).ker=
      (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B' s)).ker := by
  classical
  ext z
  constructor
  · intro hz
    change literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B' s) z=1
    funext j
    simpa only [literalIntegerTorusMap,actualSelectedNormalCoordinates,MonoidHom.coe_mk,
      OneHom.coe_mk,Basis.dualBasis_apply,Pi.one_apply] using
      actual_basis_kernel_all_characters Gamma normal s B z hz (B'.dualBasis j)
  · intro hz
    change literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s) z=1
    funext j
    simpa only [literalIntegerTorusMap,actualSelectedNormalCoordinates,MonoidHom.coe_mk,
      OneHom.coe_mk,Basis.dualBasis_apply,Pi.one_apply] using
      actual_basis_kernel_all_characters Gamma normal s B' z hz (B.dualBasis j)

variable (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ)) (q : D→L[ℝ]ℝ)

/-- The complete active coordinate torus intersects the actual normal
kernel only at 1. All active normals are matched with an injective
subfamily of the original integral basis by the supplied PROVED
extension object; no kernel-intersection witness is input. -/
theorem actual_active_coordinate_torus_kernel_trivial
    (B : Basis J ℤ Gamma)
    (A : ActualActiveNormalsBasisExtension (J := J) Gamma normal bounds P s q)
    (z : s→Circle)
    (hz : literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s) z=1)
    (hAway : ∀i : s,q (normal i.val).val≠bounds i.val→z i=1) : z=1 := by
  classical
  funext i
  by_cases hi : q (normal i.val).val=bounds i.val
  · let ai : actualActiveSupportIndices Gamma normal bounds s q :=
      ⟨i.val,(mem_actualActiveSupportIndices Gamma normal bounds s q i.val).mpr ⟨i.property,hi⟩⟩
    let f : Module.Dual ℤ Gamma := A.basis.dualBasis (A.indexEmbedding ai)
    have hChar := actual_basis_kernel_all_characters Gamma normal s B z hz f
    have hProd : (∏k : s,z k^(f (normal k.val)))=z i := by
      rw [Finset.prod_eq_single i]
      · have hv := A.normal_value ai
        change normal i.val=A.basis (A.indexEmbedding ai) at hv
        simp only [f,hv,Basis.dualBasis_apply_self,ite_true,zpow_one]
      · intro k _ hki
        by_cases hk : q (normal k.val).val=bounds k.val
        · let ak : actualActiveSupportIndices Gamma normal bounds s q :=
            ⟨k.val,(mem_actualActiveSupportIndices Gamma normal bounds s q k.val).mpr ⟨k.property,hk⟩⟩
          have hv := A.normal_value ak
          change normal k.val=A.basis (A.indexEmbedding ak) at hv
          have hneq : A.indexEmbedding ak≠A.indexEmbedding ai := by
            intro he
            have hEq := congrArg Subtype.val (A.indexEmbedding.injective he)
            exact hki (Subtype.ext hEq)
          simp only [f,hv,Basis.dualBasis_apply_self,if_neg hneq,zpow_zero]
        · rw [hAway k hk,one_zpow]
      · intro hn
        exact False.elim (hn (Finset.mem_univ i))
    exact hProd.symm.trans hChar
  · exact hAway i hi

end CannasHarness.Chapter29ActiveCoordinateTorusIntersection
