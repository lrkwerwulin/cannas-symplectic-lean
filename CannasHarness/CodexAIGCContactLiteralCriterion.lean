import CannasHarness.CodexAIGCUnnumbered10ContactSplitting
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold BigOperators
open Set

namespace CannasHarness.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem ch10_removeNth_keep_head {k : ℕ} (v : Fin (k + 1) → E)
    (p : Fin (k + 1)) (hp : p ≠ 0) (i : Fin k) (hi : i.val = 0) :
    p.removeNth v i = v 0 := by
  have hlt : i.castSucc < p := by
    have : 0 < p.val := Nat.pos_of_ne_zero fun h => hp (Fin.ext h)
    exact Fin.lt_def.mpr (by simpa [hi] using this)
  rw [Fin.removeNth_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]
  congr 1
  exact Fin.ext hi

/-- A vector in the radical annihilates every positive wedge power. -/
theorem ch10TwoFormPower_zero_of_radical_head (B : E [⋀^Fin 2]→L[ℝ] ℝ)
    (u : E) (hu : ∀ x : E, B ![u,x] = 0 ∧ B ![x,u] = 0) :
    ∀ (n : ℕ) (v : Fin (2 * (n + 1)) → E), v 0 = u → ch10TwoFormPower B (n + 1) v = 0 := by
  intro n
  induction n with
  | zero =>
    intro v hv
    rw [ch10TwoFormPower_one]
    have he : v = ![u,v 1] := by
      funext i
      fin_cases i
      · exact hv
      · rfl
    rw [he]
    exact (hu _).1
  | succ n ih =>
    intro v hv
    change ch10WedgeTwo B (ch10TwoFormPower B (n + 1)) v = 0
    rw [ch10WedgeTwo_eval]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hi : i = 0
    · subst i
      have hx : v ((0 : Fin (2 * (n + 1) + 1)).castSucc) = u := hv
      rw [hx, (hu _).1, (hu _).2, sub_self, zero_mul, smul_zero]
    · have hi' : i.castSucc ≠ 0 := by
        intro h
        exact hi (Fin.ext (congrArg (fun t : Fin (2 * (n + 1) + 2) => t.val) h))
      have hj' : j ≠ 0 := by
        intro h
        subst j
        exact hi (le_antisymm (Finset.mem_Ici.mp hj) (Fin.zero_le i))
      have h1 : i.castSucc.removeNth v 0 = u :=
        (ch10_removeNth_keep_head v i.castSucc hi' 0 rfl).trans hv
      have h2 : j.removeNth (i.castSucc.removeNth v) 0 = u :=
        (ch10_removeNth_keep_head _ j hj' 0 rfl).trans h1
      rw [ih _ h2, mul_zero, smul_zero]

/-- The actual top power vanishes on any tuple headed by a common radical
vector of the one-form and the two-form. -/
theorem ch10ContactWedge_zero_of_radical_head
    (A : E →L[ℝ] ℝ) (B : E [⋀^Fin 2]→L[ℝ] ℝ) (u : E) (hA : A u = 0)
    (hB : ∀ x : E, B ![u,x] = 0 ∧ B ![x,u] = 0)
    (n : ℕ) (v : Fin (2 * n + 1) → E) (hv : v 0 = u) :
    ch10WedgeCovector A (ch10TwoFormPower B n) v = 0 := by
  rw [ch10WedgeCovector, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = 0
  · subst i
    simp [hv, hA]
  · cases n with
    | zero => exact (hi (Fin.ext (by omega))).elim
    | succ n =>
      have hz := ch10TwoFormPower_zero_of_radical_head B u hB n (i.removeNth v)
        ((ch10_removeNth_keep_head _ i hi 0 rfl).trans hv)
      simp [ContinuousLinearMap.smulRight_apply, hz]

/-- In top degree, a nonzero alternating form cannot have a nonzero
contraction radical. The condition on tuples with u first suffices. -/
theorem ch10TopForm_eq_zero_of_radical [FiniteDimensional ℝ E] {k : ℕ}
    (hd : Module.finrank ℝ E = k + 1) (Ω : E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (u : E) (hu : u ≠ 0) (hz : ∀ v : Fin (k + 1) → E, v 0 = u → Ω v = 0) :
    Ω = 0 := by
  classical
  have hI : LinearIndepOn ℝ id ({u} : Set E) := (linearIndepOn_singleton_iff ℝ).mpr hu
  let b := Module.Basis.extend hI
  let J := hI.extend (subset_univ ({u} : Set E))
  let j : J := ⟨u, hI.subset_extend _ (mem_singleton u)⟩
  letI : Fintype J := Fintype.ofFinite J
  have hc : Fintype.card (Fin (k + 1)) = Fintype.card J := by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b, hd]
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro v hi
  have hs : Function.Surjective v :=
    ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hi, hc⟩).2
  obtain ⟨a, ha⟩ := hs j
  let t : Fin (k + 1) → E := fun i => b (v i)
  have hta : t a = u := by
    change b (v a) = u
    rw [ha]
    exact Module.Basis.extend_apply_self hI j
  change Ω t = 0
  by_cases ha0 : a = 0
  · exact hz t (ha0 ▸ hta)
  · have hw : Ω (t ∘ Equiv.swap 0 a) = 0 := hz _ (by simpa using hta)
    have hh := Ω.toAlternatingMap.map_swap t (Ne.symm ha0)
    change Ω (t ∘ Equiv.swap 0 a) = -Ω t at hh
    exact neg_eq_zero.mp (hh.symm.trans hw)

variable {M : Type*} [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- Proposition 10.3, with the actual wedge, not a determinant proxy.
The smooth locally defined hyperplane field is part of the hypothesis.
This declaration gives the exact statement, not a proof of the equivalence. -/
def ch10LiteralContactCriterionStatement (H : HyperplaneField E M) (n : ℕ) : Prop :=
  Module.finrank ℝ E = 2 * n + 1 →
  (∀ p : M, Module.finrank ℝ ((TangentSpace 𝓘(ℝ, E) p) ⧸ H p) = 1) →
  (∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ α : Form E M 1, IsDefiningFormOn H α U) →
  ((∃ C : ContactStructure E M, C.hyperplanes = H) ↔
    ∀ (U : Set M) (α : Form E M 1), IsOpen U →
      IsDefiningFormOn H α U → ∀ p ∈ U, ch10ContactTopForm α n p ≠ 0)

/-- Pointwise converse of Proposition 10.3. In odd dimension dα
has a nonzero radical. The nonzero top wedge excludes its intersection
with ker α; the resulting transverse radical gives nondegeneracy on H. -/
theorem ch10_nondegenerateOn_of_literalTopForm
    (H : HyperplaneField E M) (n : ℕ) (hd : Module.finrank ℝ E = 2 * n + 1)
    (U : Set M) (α : Form E M 1) (hα : IsDefiningFormOn H α U)
    (p : M) (hp : p ∈ U) (hw : ch10ContactTopForm α n p ≠ 0) :
    Form.IsNondegenerateOn (Form.exteriorDerivative α) p (H p) := by
  let A := ch10ContactCovector α p
  let B : E [⋀^Fin 2]→L[ℝ] ℝ := Form.exteriorDerivative α p
  let C := ch10ContactExteriorPairing α p
  have hC (u v : E) : C u v = B ![u,v] := ch10ContactExteriorPairing_apply α p u v
  have hs (u v : E) : C u v = -C v u := by
    rw [hC, hC]
    have h : (![u,v] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![v,u] := by
      funext i
      fin_cases i <;> rfl
    have hs' := B.toAlternatingMap.map_swap ![u,v] (by decide : (0 : Fin 2) ≠ 1)
    change B (![u,v] ∘ Equiv.swap 0 1) = -B ![u,v] at hs'
    rw [h] at hs'
    linarith
  have ho : Odd (Module.finrank ℝ E) := ⟨n, by omega⟩
  obtain ⟨r, hrd, hr⟩ : ∃ z : E, (∀ v, C z v = 0) ∧ z ≠ 0 := by
    by_contra! hn
    exact (Nat.not_even_iff_odd.mpr ho)
      (ch10_even_finrank_of_nondegenerate_skew C hs hn)
  have hrA : A r ≠ 0 := by
    intro ha
    apply hw
    apply ch10TopForm_eq_zero_of_radical hd _ r hr
    intro v hv
    apply ch10ContactWedge_zero_of_radical_head A B r ha _ n v hv
    intro x
    exact ⟨(hC r x).symm.trans (hrd x),
      (hC x r).symm.trans (by rw [hs, hrd, neg_zero])⟩
  intro u hu hzero
  have hmem (v : E) : v ∈ H p ↔ A v = 0 := by
    change v ∈ H p ↔ ch10ContactCovector α p v = 0
    rw [ch10ContactCovector_apply]
    exact (hα.2 p hp).2 v
  by_contra hun
  apply hw
  apply ch10TopForm_eq_zero_of_radical hd _ u hun
  intro v hv
  apply ch10ContactWedge_zero_of_radical_head A B u ((hmem u).mp hu) _ n v hv
  intro x
  let c : ℝ := A x / A r
  have hx : x - c • r ∈ H p := (hmem _).mpr (by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hrA, sub_self])
  have hzx : C u (x - c • r) = 0 :=
    (hC _ _).trans (hzero _ hx)
  have hzr : C u r = 0 := by rw [hs, hrd, neg_zero]
  rw [map_sub, map_smul, hzr, smul_zero, sub_zero] at hzx
  exact ⟨(hC u x).symm.trans hzx,
    (hC x u).symm.trans (by rw [hs, hzx, neg_zero])⟩

/-- The reverse implication in Proposition 10.3 on the original hyperplane field. -/
theorem ch10_contactStructure_of_literalTopForm (H : HyperplaneField E M) (n : ℕ)
    (hd : Module.finrank ℝ E = 2 * n + 1)
    (hcodim : ∀ p : M, Module.finrank ℝ ((TangentSpace 𝓘(ℝ, E) p) ⧸ H p) = 1)
    (hlocal : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ α : Form E M 1, IsDefiningFormOn H α U)
    (h : ∀ (U : Set M) (α : Form E M 1), IsOpen U →
      IsDefiningFormOn H α U → ∀ p ∈ U, ch10ContactTopForm α n p ≠ 0) :
    ∃ C : ContactStructure E M, C.hyperplanes = H := by
  exact ⟨{
    hyperplanes := H
    codimension_one := hcodim
    locally_defined := hlocal
    contact := fun U α hU hα p hp =>
      ch10_nondegenerateOn_of_literalTopForm H n hd U α hα p hp (h U α hU hα p hp)
  }, rfl⟩

/-- In model dimension one, the kernel of the local defining form is
zero and the zero-th wedge power is one. -/
theorem ch10_contact_topForm_one
    (H : ContactStructure E M) (U : Set M) (hU : IsOpen U)
    (α : Form E M 1) (hα : IsDefiningFormOn H.hyperplanes α U)
    (p : M) (hp : p ∈ U) : ch10ContactTopForm α 0 p ≠ 0 := by
  apply ch10ContactTopForm_ne_zero_of_restriction H U hU α hα p hp 0
    (fun i => Fin.elim0 i)
  · intro i
    exact Fin.elim0 i
  · change (1 : ℝ) ≠ 0
    exact one_ne_zero

/-- The literal criterion is an equivalence in model dimension one. -/
theorem ch10_literalContactCriterion_dim_one (H : HyperplaneField E M) :
    ch10LiteralContactCriterionStatement H 0 := by
  intro hd hcodim hlocal
  refine ⟨?_, ch10_contactStructure_of_literalTopForm H 0 hd hcodim hlocal⟩
  rintro ⟨C, rfl⟩ U α hU hα p hp
  exact ch10_contact_topForm_one C U hU α hα p hp

/-- The literal criterion is an equivalence in model dimension three. -/
theorem ch10_literalContactCriterion_dim_three (H : HyperplaneField E M) :
    ch10LiteralContactCriterionStatement H 1 := by
  intro hd hcodim hlocal
  refine ⟨?_, ch10_contactStructure_of_literalTopForm H 1 hd hcodim hlocal⟩
  rintro ⟨C, rfl⟩ U α hU hα p hp
  exact ch10_contact_topForm_three C U hU α hα p hp hd

#print axioms ch10_contact_topForm_one
#print axioms ch10_literalContactCriterion_dim_one
#print axioms ch10_literalContactCriterion_dim_three

#print axioms ch10_nondegenerateOn_of_literalTopForm
#print axioms ch10_contactStructure_of_literalTopForm

#print axioms ch10TopForm_eq_zero_of_radical
#print axioms ch10TwoFormPower_zero_of_radical_head
#print axioms ch10ContactWedge_zero_of_radical_head
#print axioms ch10LiteralContactCriterionStatement

end CannasHarness.Smooth
