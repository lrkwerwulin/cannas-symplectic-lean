import CannasHarness.Chapter14ActualComplexDeterminantWedges

/-!
# Conjugation exchanges the actual native determinant wedge subspaces

On real scalar extensions it is actual tensor conjugation in every
argument and ordinary complex conjugation of the value. For a fixed
+p then −q order, conjugation reverses which columns are positive;
reindexing the argument and covector blocks simultaneously makes the
(q,p) generator literally equal. No single-block permutation sign is
discarded: the two-index determinant reindexing is part of the statement.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section
open scoped ComplexConjugate
namespace CannasHarness.Chapter14ActualComplexification

section Forms
variable (V : Type*) [AddCommGroup V] [Module ℝ V]
variable {ι κ : Type*}

theorem cx_conj_slot_update [DecidableEq ι] (v : ι → Cx V) (j : ι) (a : Cx V) :
    (fun i => cxTensorConj V (Function.update v j a i)) =
      Function.update (fun i => cxTensorConj V (v i)) j (cxTensorConj V a) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp
  · simp only [Function.update_of_ne hi]

def cxConjAlt (w : (Cx V) [⋀^ι]→ₗ[ℂ] ℂ) : (Cx V) [⋀^ι]→ₗ[ℂ] ℂ where
  toFun v := conj (w (fun i => cxTensorConj V (v i)))
  map_update_add' v i a b := by
    simp only [cx_conj_slot_update, map_add, AlternatingMap.map_update_add]
  map_update_smul' v i c a := by
    simp only [cx_conj_slot_update, cx_tensor_conj_smul, AlternatingMap.map_update_smul,
      smul_eq_mul, map_mul]
    change star (star c) * _ = _
    rw [star_star]
  map_eq_zero_of_eq' v i j h hne := by
    rw [w.map_eq_zero_of_eq _ (congrArg (cxTensorConj V) h) hne, map_zero]

theorem cx_conj_alt_apply (w : (Cx V) [⋀^ι]→ₗ[ℂ] ℂ) (v : ι → Cx V) :
    cxConjAlt V w v = conj (w (fun i => cxTensorConj V (v i))) := rfl

theorem cx_conj_alt_zero : cxConjAlt V (0 : (Cx V) [⋀^ι]→ₗ[ℂ] ℂ) = 0 := by
  apply AlternatingMap.ext
  intro x
  simp only [cx_conj_alt_apply, AlternatingMap.zero_apply, map_zero]

theorem cx_conj_alt_add (w z : (Cx V) [⋀^ι]→ₗ[ℂ] ℂ) :
    cxConjAlt V (w+z) = cxConjAlt V w + cxConjAlt V z := by
  apply AlternatingMap.ext
  intro x
  simp only [cx_conj_alt_apply, AlternatingMap.add_apply, map_add]

theorem cx_conj_alt_smul (c : ℂ) (w : (Cx V) [⋀^ι]→ₗ[ℂ] ℂ) :
    cxConjAlt V (c • w) = conj c • cxConjAlt V w := by
  apply AlternatingMap.ext
  intro x
  simp only [cx_conj_alt_apply, AlternatingMap.smul_apply, smul_eq_mul, map_mul]

theorem cx_conj_alt_twice (w : (Cx V) [⋀^ι]→ₗ[ℂ] ℂ) : cxConjAlt V (cxConjAlt V w) = w := by
  apply AlternatingMap.ext
  intro x
  simp only [cx_conj_alt_apply, cx_tensor_conj_twice]
  exact star_star (w x)

theorem cx_conj_alt_reindex (e : ι ≃ κ) (w : (Cx V) [⋀^ι]→ₗ[ℂ] ℂ) :
    cxConjAlt V (w.domDomCongr e) = (cxConjAlt V w).domDomCongr e := rfl

theorem cx_conj_alt_det_wedge [Fintype ι] [DecidableEq ι] (f : ι → TensorDual V) :
    cxConjAlt V (cxDetWedge f) = cxDetWedge (fun i => cxConjDual V (f i)) := by
  apply AlternatingMap.ext
  intro x
  change conj (cxCovectorMatrix f (fun i => cxTensorConj V (x i))).det =
    (cxCovectorMatrix (fun i => cxConjDual V (f i)) x).det
  exact (starRingEnd ℂ).map_det _

theorem cx_det_wedge_reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (f : ι → TensorDual V) :
    (cxDetWedge f).domDomCongr e = cxDetWedge (f ∘ e.symm) := by
  apply AlternatingMap.ext
  intro x
  change cxDetWedge f (x ∘ e) = _
  rw [cx_det_wedge_apply, cx_det_wedge_apply]
  let B : Matrix κ κ ℂ := cxCovectorMatrix (f ∘ e.symm) x
  have h : cxCovectorMatrix f (x ∘ e) = B.submatrix e e := by
    ext i j
    change f j (x (e i)) = f (e.symm (e j)) (x (e i))
    rw [e.symm_apply_apply]
  rw [h, Matrix.det_submatrix_equiv_self]

def cxConjSwapAlt {p q : ℕ} (w : (Cx V) [⋀^sumTypeSlots p q]→ₗ[ℂ] ℂ) :
    (Cx V) [⋀^sumTypeSlots q p]→ₗ[ℂ] ℂ :=
  (cxConjAlt V w).domDomCongr (Equiv.sumComm _ _)

theorem cx_conj_swap_alt_apply {p q : ℕ} (w : (Cx V) [⋀^sumTypeSlots p q]→ₗ[ℂ] ℂ)
    (v : sumTypeSlots q p → Cx V) :
    cxConjSwapAlt V w v = conj (w (fun i => cxTensorConj V (v ((Equiv.sumComm _ _) i)))) :=
  rfl

theorem cx_conj_swap_alt_twice {p q : ℕ} (w : (Cx V) [⋀^sumTypeSlots p q]→ₗ[ℂ] ℂ) :
    cxConjSwapAlt V (cxConjSwapAlt V w) = w := by
  unfold cxConjSwapAlt
  rw [cx_conj_alt_reindex, cx_conj_alt_twice, ← AlternatingMap.domDomCongr_trans]
  have h : ((Equiv.sumComm (Fin p) (Fin q)).trans (Equiv.sumComm (Fin q) (Fin p))) =
      Equiv.refl (sumTypeSlots p q) := by
    ext i
    cases i <;> rfl
  rw [h, AlternatingMap.domDomCongr_refl]

end Forms

section NativeSpans
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (J : V →L[ℝ] V)

theorem cx_conj_native_mixed_wedge_swap {p q : ℕ}
    (f : Fin p → PosTensorCot V J) (g : Fin q → NegTensorCot V J) :
    cxConjSwapAlt V (cxNativeMixedWedge V J f g) =
      cxNativeMixedWedge V J (fun k => cxCotConjNeg V J (g k)) (fun j => cxCotConjPos V J (f j)) := by
  unfold cxConjSwapAlt cxNativeMixedWedge
  rw [cx_conj_alt_det_wedge, cx_det_wedge_reindex]
  congr 1
  funext i
  apply LinearMap.ext
  intro z
  cases i with
  | inl j => exact (cx_cot_conj_neg_eval V J (g j) z).symm
  | inr j => exact (cx_cot_conj_pos_eval V J (f j) z).symm

theorem cx_conj_native_mixed_span_map {p q : ℕ} {w : (Cx V) [⋀^sumTypeSlots p q]→ₗ[ℂ] ℂ}
    (hw : w ∈ cxNativeMixedWedgeSpan V J p q) :
    cxConjSwapAlt V w ∈ cxNativeMixedWedgeSpan V J q p := by
  apply Submodule.span_induction (p := fun w _ =>
    cxConjSwapAlt V w ∈ cxNativeMixedWedgeSpan V J q p) _ _ _ _ hw
  · rintro _ ⟨f,g,rfl⟩
    rw [cx_conj_native_mixed_wedge_swap]
    exact cx_native_mixed_wedge_mem V J _ _
  · unfold cxConjSwapAlt
    rw [cx_conj_alt_zero, AlternatingMap.domDomCongr_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    unfold cxConjSwapAlt
    rw [cx_conj_alt_add, AlternatingMap.domDomCongr_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    unfold cxConjSwapAlt
    rw [cx_conj_alt_smul, AlternatingMap.domDomCongr_smul]
    exact Submodule.smul_mem _ (conj c) hx

theorem cx_conj_native_mixed_span_iff {p q : ℕ} (w : (Cx V) [⋀^sumTypeSlots p q]→ₗ[ℂ] ℂ) :
    cxConjSwapAlt V w ∈ cxNativeMixedWedgeSpan V J q p ↔ w ∈ cxNativeMixedWedgeSpan V J p q := by
  constructor
  · intro h
    have H := cx_conj_native_mixed_span_map V J h
    rw [cx_conj_swap_alt_twice] at H
    exact H
  · exact cx_conj_native_mixed_span_map V J

def cxNativeConjSpanEquiv (p q : ℕ) :
    (cxNativeMixedWedgeSpan V J p q) ≃ₛₗ[starRingEnd ℂ] (cxNativeMixedWedgeSpan V J q p) where
  toFun w := ⟨cxConjSwapAlt V w.val, cx_conj_native_mixed_span_map V J w.property⟩
  invFun w := ⟨cxConjSwapAlt V w.val, cx_conj_native_mixed_span_map V J w.property⟩
  left_inv w := Subtype.ext (cx_conj_swap_alt_twice V w.val)
  right_inv w := Subtype.ext (cx_conj_swap_alt_twice V w.val)
  map_add' u v := by
    apply Subtype.ext
    change cxConjSwapAlt V (u.val+v.val) = cxConjSwapAlt V u.val + cxConjSwapAlt V v.val
    unfold cxConjSwapAlt
    rw [cx_conj_alt_add, AlternatingMap.domDomCongr_add]
  map_smul' c w := by
    apply Subtype.ext
    change cxConjSwapAlt V (c • w.val) = conj c • cxConjSwapAlt V w.val
    unfold cxConjSwapAlt
    rw [cx_conj_alt_smul, AlternatingMap.domDomCongr_smul]

theorem cx_native_conj_span_equiv_apply {p q : ℕ} (w : cxNativeMixedWedgeSpan V J p q) :
    (cxNativeConjSpanEquiv V J p q w).val = cxConjSwapAlt V w.val :=
  rfl

theorem cx_native_conj_span_equiv_inverse {p q : ℕ} (w : cxNativeMixedWedgeSpan V J q p) :
    ((cxNativeConjSpanEquiv V J p q).symm w).val = cxConjSwapAlt V w.val :=
  rfl

end NativeSpans

#print axioms cxConjAlt
#print axioms cx_conj_alt_apply
#print axioms cx_conj_alt_zero
#print axioms cx_conj_alt_add
#print axioms cx_conj_alt_smul
#print axioms cx_conj_alt_twice
#print axioms cx_conj_alt_reindex
#print axioms cx_conj_alt_det_wedge
#print axioms cx_det_wedge_reindex
#print axioms cxConjSwapAlt
#print axioms cx_conj_swap_alt_apply
#print axioms cx_conj_swap_alt_twice
#print axioms cx_conj_native_mixed_wedge_swap
#print axioms cx_conj_native_mixed_span_map
#print axioms cx_conj_native_mixed_span_iff
#print axioms cxNativeConjSpanEquiv
#print axioms cx_native_conj_span_equiv_apply
#print axioms cx_native_conj_span_equiv_inverse

end CannasHarness.Chapter14ActualComplexification
