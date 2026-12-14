import CannasHarness.Chapter14ActualAltDeterminantExpansion
import CannasHarness.Chapter14ActualAlternatingTwoWedgeSpan
import CannasHarness.Chapter14ActualDeterminantWedgeConjugation
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# A true adapted basis and exact signed wedge subspaces on one carrier

The joined basis comes from the two actual complexified tangent kernels.
Its coordinate covectors are the actual AN signed cotangent vectors.
Permuting a basis word into its two type blocks only introduces the actual
permutation unit, so the whole word belongs to the exact AP wedge span.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000
noncomputable section

open scoped BigOperators
open Module
namespace CannasHarness.Chapter14ActualComplexification

section JoinedBasis
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {P N : Type*}
variable (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
variable (b : Basis P ℂ (PosKernel A)) (c : Basis N ℂ (NegKernel A))

def cxJoinedBasis : Basis (P ⊕ N) ℂ W := (b.prod c).map (cxTypeSplit A hA).symm

theorem cx_joined_basis_pos (i : P) : cxJoinedBasis A hA b c (Sum.inl i) = (b i : W) := by
  rw [cxJoinedBasis, Basis.map_apply]
  change (((b.prod c) (Sum.inl i)).1 : W) + (((b.prod c) (Sum.inl i)).2 : W) = _
  rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]

theorem cx_joined_basis_neg (i : N) : cxJoinedBasis A hA b c (Sum.inr i) = (c i : W) := by
  rw [cxJoinedBasis, Basis.map_apply]
  change (((b.prod c) (Sum.inr i)).1 : W) + (((b.prod c) (Sum.inr i)).2 : W) = _
  rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]

theorem cx_joined_coord_pos (i : P) (x : W) :
    (cxJoinedBasis A hA b c).coord (Sum.inl i) x = b.coord i (posKernelMap A hA x) := by
  change (b.prod c).repr (cxTypeSplit A hA x) (Sum.inl i) =
    b.repr (posKernelMap A hA x) i
  exact Basis.prod_repr_inl b c (cxTypeSplit A hA x) i

theorem cx_joined_coord_neg (i : N) (x : W) :
    (cxJoinedBasis A hA b c).coord (Sum.inr i) x = c.coord i (negKernelMap A hA x) := by
  change (b.prod c).repr (cxTypeSplit A hA x) (Sum.inr i) =
    c.repr (negKernelMap A hA x) i
  exact Basis.prod_repr_inr b c (cxTypeSplit A hA x) i

end JoinedBasis

section Counting
variable {k : ℕ} {P N : Type*}

def cxWordPositiveSlots (u : Fin k → P ⊕ N) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => ∃ j : P, u i = Sum.inl j)

theorem cx_word_pos_slot_iff (u : Fin k → P ⊕ N) (i : Fin k) :
    i ∈ cxWordPositiveSlots u ↔ ∃ j : P, u i = Sum.inl j := by
  classical
  simp [cxWordPositiveSlots]

theorem cx_word_neg_slot_iff (u : Fin k → P ⊕ N) (i : Fin k) :
    i ∉ cxWordPositiveSlots u ↔ ∃ j : N, u i = Sum.inr j := by
  rw [cx_word_pos_slot_iff]
  cases h : u i with
  | inl j => exact iff_of_false (fun h' => h' ⟨j,rfl⟩) (by simp)
  | inr j => simp

def cxWordPositiveDegree (u : Fin k → P ⊕ N) : Fin (k+1) :=
  ⟨(cxWordPositiveSlots u).card, Nat.lt_succ_of_le
    (by simpa only [Fintype.card_fin] using Finset.card_le_univ (cxWordPositiveSlots u))⟩

def cxGradeSlotsEquiv (p : Fin (k+1)) : sumTypeSlots p.val (k-p.val) ≃ Fin k :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)))

def cxSlotPosIndex (s : Finset (Fin k)) : Fin s.card ≃ ↥s :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])

def cxSlotNegIndex (s : Finset (Fin k)) : Fin (k-s.card) ≃ {i : Fin k // i ∉ s} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])

def cxSignedSlotEquiv (s : Finset (Fin k)) : sumTypeSlots s.card (k-s.card) ≃ Fin k :=
  (Equiv.sumCongr (cxSlotPosIndex s) (cxSlotNegIndex s)).trans (Equiv.sumCompl (· ∈ s))

theorem cx_signed_slot_pos (s : Finset (Fin k)) (i : Fin s.card) :
    cxSignedSlotEquiv s (Sum.inl i) ∈ s :=
  (cxSlotPosIndex s i).property

theorem cx_signed_slot_neg (s : Finset (Fin k)) (i : Fin (k-s.card)) :
    cxSignedSlotEquiv s (Sum.inr i) ∉ s :=
  (cxSlotNegIndex s i).property

end Counting

section Native
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (J : V →L[ℝ] V)

def cxNativeExactGrade {k : ℕ} (p : Fin (k+1)) : Submodule ℂ (ActualAlt (Fin k) (Cx V)) :=
  (cxNativeMixedWedgeSpan V J p.val (k-p.val)).map
    (AlternatingMap.domDomCongrₗ ℂ (cxGradeSlotsEquiv p)).toLinearMap

theorem cx_native_grade_from_any_reindex {k : ℕ} (p : Fin (k+1))
    (e : sumTypeSlots p.val (k-p.val) ≃ Fin k)
    (w : ActualAlt (sumTypeSlots p.val (k-p.val)) (Cx V))
    (hw : w ∈ cxNativeMixedWedgeSpan V J p.val (k-p.val)) :
    w.domDomCongr e ∈ cxNativeExactGrade V J p := by
  let E := cxGradeSlotsEquiv p
  let permutation := E.symm.trans e
  have h : E.trans permutation = e := by ext i; simp [permutation]
  rw [← h, AlternatingMap.domDomCongr_trans, AlternatingMap.domDomCongr_perm,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  exact Submodule.smul_mem _ _ (Submodule.mem_map.mpr ⟨w,hw,rfl⟩)

variable (hJ : ∀ z, J (J z) = -z) {P N : Type*}
variable (b : Basis P ℂ (PosTensorTan V J)) (c : Basis N ℂ (NegTensorTan V J))

def cxNativeJoinedBasis : Basis (P ⊕ N) ℂ (Cx V) :=
  cxJoinedBasis (cxTwoJ V J) (cxTwoJSquare V J hJ) b c

omit [FiniteDimensional ℝ V] in
theorem cx_native_joined_basis_pos (i : P) :
    cxNativeJoinedBasis V J hJ b c (Sum.inl i) = (b i : Cx V) :=
  cx_joined_basis_pos (cxTwoJ V J) (cxTwoJSquare V J hJ) b c i

omit [FiniteDimensional ℝ V] in
theorem cx_native_joined_basis_neg (i : N) :
    cxNativeJoinedBasis V J hJ b c (Sum.inr i) = (c i : Cx V) :=
  cx_joined_basis_neg (cxTwoJ V J) (cxTwoJSquare V J hJ) b c i

def cxNativeJoinedCovector (i : P ⊕ N) : NativeComplexCotangent V :=
  (cxNativeCotangentCompare V).symm ((cxNativeJoinedBasis V J hJ b c).coord i)

theorem cx_native_joined_covector_compare (i : P ⊕ N) :
    cxNativeCotangentCompare V (cxNativeJoinedCovector V J hJ b c i) =
      (cxNativeJoinedBasis V J hJ b c).coord i :=
  LinearEquiv.apply_symm_apply _ _

theorem cx_native_joined_covector_pos (i : P) :
    cxNativeJoinedCovector V J hJ b c (Sum.inl i) ∈
      cxType (cxNativeCotangentOperator V J) Complex.I := by
  let D := cxNativeCotangentCompare V
  let H := cxNativeCotangentTypeDual V J hJ Complex.I Complex.I_mul_I
  let f := H.symm (b.coord i)
  have hf : D f.val = (cxNativeJoinedBasis V J hJ b c).coord (Sum.inl i) := by
    apply LinearMap.ext
    intro x
    change cxNativeCotangentCompare V f.val x =
      (cxJoinedBasis (cxTwoJ V J) (cxTwoJSquare V J hJ) b c).coord (Sum.inl i) x
    rw [cx_actual_native_covector_eval V J hJ Complex.I Complex.I_mul_I, cx_joined_coord_pos]
    change H (H.symm (b.coord i)) (posKernelMap (cxTwoJ V J) (cxTwoJSquare V J hJ) x) = _
    rw [LinearEquiv.apply_symm_apply]
  change D.symm _ ∈ _
  rw [← hf, LinearEquiv.symm_apply_apply]
  exact f.property

theorem cx_native_joined_covector_neg (i : N) :
    cxNativeJoinedCovector V J hJ b c (Sum.inr i) ∈
      cxType (cxNativeCotangentOperator V J) (-Complex.I) := by
  let D := cxNativeCotangentCompare V
  let H := cxNativeCotangentTypeDual V J hJ (-Complex.I) cx_neg_I_mul_neg_I
  let f := H.symm (c.coord i)
  have hf : D f.val = (cxNativeJoinedBasis V J hJ b c).coord (Sum.inr i) := by
    apply LinearMap.ext
    intro x
    change cxNativeCotangentCompare V f.val x =
      (cxJoinedBasis (cxTwoJ V J) (cxTwoJSquare V J hJ) b c).coord (Sum.inr i) x
    rw [cx_actual_native_covector_eval V J hJ (-Complex.I) cx_neg_I_mul_neg_I, cx_joined_coord_neg]
    change H (H.symm (c.coord i)) (negKernelMap (cxTwoJ V J) (cxTwoJSquare V J hJ) x) = _
    rw [LinearEquiv.apply_symm_apply]
  change D.symm _ ∈ _
  rw [← hf, LinearEquiv.symm_apply_apply]
  exact f.property

theorem cx_native_joined_basis_word_mem {k : ℕ} (u : Fin k → P ⊕ N) :
    cxDetWedge (fun i => (cxNativeJoinedBasis V J hJ b c).coord (u i)) ∈
      cxNativeExactGrade V J (cxWordPositiveDegree u) := by
  classical
  let p := cxWordPositiveDegree u
  let s := cxWordPositiveSlots u
  let e : sumTypeSlots p.val (k-p.val) ≃ Fin k := cxSignedSlotEquiv s
  let q := cxNativeJoinedCovector V J hJ b c
  let f : Fin p.val → PosTensorCot V J := fun i =>
    ⟨q (u (e (Sum.inl i))), by
      obtain ⟨j,hj⟩ := (cx_word_pos_slot_iff u _).mp (cx_signed_slot_pos s i)
      change u (e (Sum.inl i)) = Sum.inl j at hj
      rw [hj]
      exact cx_native_joined_covector_pos V J hJ b c j⟩
  let g : Fin (k-p.val) → NegTensorCot V J := fun i =>
    ⟨q (u (e (Sum.inr i))), by
      obtain ⟨j,hj⟩ := (cx_word_neg_slot_iff u _).mp (cx_signed_slot_neg s i)
      change u (e (Sum.inr i)) = Sum.inr j at hj
      rw [hj]
      exact cx_native_joined_covector_neg V J hJ b c j⟩
  have h : ((cxNativeMixedWedge V J f g).domDomCongr e) =
      cxDetWedge (fun i => (cxNativeJoinedBasis V J hJ b c).coord (u i)) := by
    unfold cxNativeMixedWedge
    rw [cx_det_wedge_reindex]
    congr 1
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [Function.comp_apply, e.symm_apply_apply]
    cases j with
    | inl j =>
      exact cx_native_joined_covector_compare V J hJ b c (u (e (Sum.inl j)))
    | inr j =>
      exact cx_native_joined_covector_compare V J hJ b c (u (e (Sum.inr j)))
  rw [← h]
  exact cx_native_grade_from_any_reindex V J p e _ (cx_native_mixed_wedge_mem V J _ _)

end Native

#print axioms cxJoinedBasis
#print axioms cx_joined_basis_pos
#print axioms cx_joined_basis_neg
#print axioms cx_joined_coord_pos
#print axioms cx_joined_coord_neg
#print axioms cxWordPositiveSlots
#print axioms cx_word_pos_slot_iff
#print axioms cx_word_neg_slot_iff
#print axioms cxWordPositiveDegree
#print axioms cxSignedSlotEquiv
#print axioms cx_signed_slot_pos
#print axioms cx_signed_slot_neg
#print axioms cxNativeExactGrade
#print axioms cx_native_grade_from_any_reindex
#print axioms cxNativeJoinedBasis
#print axioms cx_native_joined_basis_pos
#print axioms cx_native_joined_basis_neg
#print axioms cxNativeJoinedCovector
#print axioms cx_native_joined_covector_compare
#print axioms cx_native_joined_covector_pos
#print axioms cx_native_joined_covector_neg
#print axioms cx_native_joined_basis_word_mem

end CannasHarness.Chapter14ActualComplexification
