import CannasHarness.CodexAIGCChapter12LinearRemarks
import CannasHarness.Receipt_7ff2f9ce43d21e26

/-! Proposition 12.3 via the alternative construction of §12.2, Remark 3. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace CannasHarness.Book

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Given a symplectic basis, the rotation eᵢ↦fᵢ↦−eᵢ produces
the compatible complex structure with its coordinate inner product. -/
theorem ch12_compatible_of_symplectic_basis {m : ℕ}
    (Ω : LinearMap.BilinForm ℝ V) (hΩ : Ω.IsAlt)
    (b : Module.Basis (Fin m ⊕ Fin m) ℝ V)
    (hee : ∀ i j, Ω (b (.inl i)) (b (.inl j)) = 0)
    (hff : ∀ i j, Ω (b (.inr i)) (b (.inr j)) = 0)
    (hef : ∀ i j, Ω (b (.inl i)) (b (.inr j)) = if i = j then 1 else 0) :
    ∃ J : V →ₗ[ℝ] V, IsCompatibleComplexStructure Ω J ∧
      (∀ i, J (b (.inl i)) = b (.inr i)) ∧
      (∀ i, J (b (.inr i)) = -b (.inl i)) ∧
      ∀ u v, Ω u (J v) = ∑ i, b.repr u i * b.repr v i := by
  classical
  let j0 : Fin m ⊕ Fin m → V := Sum.elim (fun i => b (.inr i)) (fun i => -b (.inl i))
  let J := b.constr ℝ j0
  have hJe (i : Fin m) : J (b (.inl i)) = b (.inr i) := b.constr_basis ℝ j0 _
  have hJf (i : Fin m) : J (b (.inr i)) = -b (.inl i) := b.constr_basis ℝ j0 _
  have hj2 : J.comp J = -LinearMap.id := by
    apply b.ext
    rintro (i | i)
    · change J (J (b (.inl i))) = _
      rw [hJe,hJf]
      rfl
    · change J (J (b (.inr i))) = _
      rw [hJf, map_neg, hJe]
      rfl
  have hJ (u : V) : J (J u) = -u := congrArg (fun f : V →ₗ[ℝ] V => f u) hj2
  have hs (u v : V) : Ω u v = -Ω v u := by
    have hh := hΩ (u+v)
    simp only [map_add, LinearMap.add_apply, hΩ u, hΩ v, zero_add, add_zero] at hh
    linarith
  let G : LinearMap.BilinForm ℝ V := {
    toFun u := {
      toFun v := ∑ i, b.repr u i * b.repr v i
      map_add' := by intro v w; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c v; simp [mul_add, Finset.mul_sum, mul_left_comm] }
    map_add' := by intro u v; ext w; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intro c u; ext w; simp [mul_add, Finset.mul_sum, mul_assoc] }
  have hG (u v : V) : G u v = ∑ i, b.repr u i * b.repr v i := rfl
  have hGb (i j : Fin m ⊕ Fin m) : G (b i) (b j) = if i = j then 1 else 0 := by
    rw [hG]
    simp only [Module.Basis.repr_self_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j; simp
      · simp [h, Ne.symm h]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  let B : LinearMap.BilinForm ℝ V := {
    toFun u := (Ω u).comp J
    map_add' := by intro u v; ext z; simp
    map_smul' := by intro c u; ext z; simp }
  have heq : B = G := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change Ω (b i) (J (b j)) = G (b i) (b j)
    rw [hGb]
    rcases i with i|i <;> rcases j with j|j
    · rw [hJe, hef]
      simp
    · rw [hJf, map_neg, hee, neg_zero]
      simp
    · rw [hJe, hff]
      simp
    · rw [hJf, map_neg, hs (b (.inr i)) (b (.inl j)), hef]
      simp [eq_comm]
  have hmetric (u v : V) : Ω u (J v) = ∑ i, b.repr u i * b.repr v i :=
    (congrArg (fun f : LinearMap.BilinForm ℝ V => f u v) heq).trans (hG u v)
  refine ⟨J, ⟨hJ, ?_, ?_⟩, hJe, hJf, hmetric⟩
  · intro u v
    simp only [hmetric, mul_comm]
  · intro u hu
    rw [hmetric]
    obtain ⟨i, hi⟩ : ∃ i, b.repr u i ≠ 0 := by
      by_contra! h
      apply hu
      apply b.repr.injective
      ext j
      simp [h j]
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

/-- Proposition 12.3, proved by importing the existing standard-form theorem. -/
theorem ch12_compatibleComplexStructureExists (Ω : LinearMap.BilinForm ℝ V) :
    compatibleComplexStructureExistsStatement Ω := by
  intro hΩ hnd
  have hs (u v : V) : Ω u v = -Ω v u := by
    have hh := hΩ (u+v)
    simp only [map_add, LinearMap.add_apply, hΩ u, hΩ v, zero_add, add_zero] at hh
    linarith
  obtain ⟨k,m,b,hrad,hee,hff,hef⟩ := CannasHarness.standard_form Ω hs
  have hk : k = 0 := by
    by_contra hh
    let i : Fin k := ⟨0, Nat.pos_of_ne_zero hh⟩
    exact b.ne_zero _ (hnd.1 _ (hrad i))
  subst k
  let e : (Fin 0 ⊕ (Fin m ⊕ Fin m)) ≃ (Fin m ⊕ Fin m) := Equiv.emptySum _ _
  have he (i : Fin m ⊕ Fin m) : e.symm i = .inr i := rfl
  obtain ⟨J,hJ,_,_,_⟩ := ch12_compatible_of_symplectic_basis Ω hΩ (b.reindex e)
    (by intro i j; simpa [Module.Basis.reindex_apply,he] using hee i j)
    (by intro i j; simpa [Module.Basis.reindex_apply,he] using hff i j)
    (by intro i j; simpa [Module.Basis.reindex_apply,he] using hef i j)
  exact ⟨J,hJ⟩

/-- The J-adapted symplectic basis in §12.2 Remark 3 and Homework 8.3(b). -/
def ch12HasJAdaptedSymplecticBasis
    (Ω : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) : Prop :=
  ∃ (m : ℕ) (b : Module.Basis (Fin m ⊕ Fin m) ℝ V),
    (∀ i, b (.inr i) = J (b (.inl i))) ∧
    (∀ i j, Ω (b (.inl i)) (b (.inl j)) = 0) ∧
    (∀ i j, Ω (b (.inr i)) (b (.inr j)) = 0) ∧
    ∀ i j, Ω (b (.inl i)) (b (.inr j)) = if i = j then 1 else 0

/-- The exact equivalence asserted in Homework 8.3(b). -/
def ch12_adaptedBasisCriterionStatement
    (Ω : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) : Prop :=
  Ω.IsAlt → Ω.Nondegenerate → IsLinearComplexStructure J →
    (IsCompatibleComplexStructure Ω J ↔ ch12HasJAdaptedSymplecticBasis Ω J)

omit [FiniteDimensional ℝ V] in
/-- With an adapted basis the prescribed J is the standard rotation.
The converse (existence of an adapted basis for prescribed compatible J)
is not used in Proposition 12.3. -/
theorem ch12_compatible_of_adaptedBasis
    (Ω : LinearMap.BilinForm ℝ V) (hΩ : Ω.IsAlt)
    (J : V →ₗ[ℝ] V) (hJ : IsLinearComplexStructure J)
    (hb : ch12HasJAdaptedSymplecticBasis Ω J) :
    IsCompatibleComplexStructure Ω J := by
  obtain ⟨m,b,hb,he,hf,hef⟩ := hb
  obtain ⟨J',hc,hJe,hJf,_⟩ := ch12_compatible_of_symplectic_basis Ω hΩ b he hf hef
  have h : J = J' := by
    apply b.ext
    rintro (i | i)
    · exact (hb i).symm.trans (hJe i).symm
    · rw [hJf, hb, hJ]
  rwa [h]

#print axioms ch12HasJAdaptedSymplecticBasis
#print axioms ch12_adaptedBasisCriterionStatement
#print axioms ch12_compatible_of_adaptedBasis
#print axioms ch12_compatible_of_symplectic_basis
#print axioms ch12_compatibleComplexStructureExists

end CannasHarness.Book
