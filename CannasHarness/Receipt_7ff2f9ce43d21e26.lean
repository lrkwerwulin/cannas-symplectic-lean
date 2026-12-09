import Lean
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false
universe u

-- skew
noncomputable def CannasHarness.skew {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Ω : LinearMap.BilinForm ℝ V) : Prop :=
∀ u : V, ∀ v : V, Ω u v = -(Ω v u)

-- flat
noncomputable def CannasHarness.flat (m : ℕ) (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (h_dim : Module.finrank ℝ V = m) (Ω : LinearMap.BilinForm ℝ V) : V →ₗ[ℝ] Module.Dual ℝ V :=
Ω

-- radical
noncomputable def CannasHarness.radical (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Ω : LinearMap.BilinForm ℝ V) : Submodule ℝ V :=
{
  carrier := {u : V | ∀ v : V, Ω u v = 0}
  zero_mem' := by
    intro v
    exact congrArg (fun f : V →ₗ[ℝ] ℝ => f v) (map_zero Ω)
  add_mem' := by
    intro x y hx hy v
    change Ω (x + y) v = 0
    calc
      Ω (x + y) v = Ω x v + Ω y v :=
        congrArg (fun f : V →ₗ[ℝ] ℝ => f v) (map_add Ω x y)
      _ = 0 := by simp only [hx v, hy v, add_zero]
  smul_mem' := by
    intro a x hx v
    change Ω (a • x) v = 0
    calc
      Ω (a • x) v = a • Ω x v :=
        congrArg (fun f : V →ₗ[ℝ] ℝ => f v) (map_smul Ω a x)
      _ = 0 := by simp only [hx v, smul_zero]
}

-- symplectic
noncomputable def CannasHarness.symplectic (m : ℕ) (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (h_dim : Module.finrank ℝ V = m) (Ω : LinearMap.BilinForm ℝ V) : Prop :=
CannasHarness.skew Ω ∧ Function.Bijective (CannasHarness.flat m V h_dim Ω)

-- kernel_eq_radical
theorem CannasHarness.kernel_eq_radical (m : ℕ) (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (h_dim : Module.finrank ℝ V = m) (Ω : LinearMap.BilinForm ℝ V) : LinearMap.ker (CannasHarness.flat m V h_dim Ω) = CannasHarness.radical V Ω :=
by
  apply Submodule.ext
  intro x
  change (Ω x = 0) ↔ ∀ y : V, Ω x y = 0
  constructor
  · intro hx y
    exact congrArg (fun f : Module.Dual ℝ V => f y) hx
  · intro hx
    apply LinearMap.ext
    intro y
    exact hx y

-- bijective_iff_radical_bot
theorem CannasHarness.bijective_iff_radical_bot (m : ℕ) (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (h_dim : Module.finrank ℝ V = m) (Ω : LinearMap.BilinForm ℝ V) (h_skew : CannasHarness.skew Ω) : Function.Bijective (CannasHarness.flat m V h_dim Ω) ↔ CannasHarness.radical V Ω = (⊥ : Submodule ℝ V) :=
by
  rw [← CannasHarness.kernel_eq_radical m V h_dim Ω, LinearMap.ker_eq_bot]
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, ?_⟩
    exact
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (show Module.finrank ℝ V = Module.finrank ℝ (Module.Dual ℝ V) by
          simp)).mp h

-- standard_form
theorem CannasHarness.standard_form {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Ω : LinearMap.BilinForm ℝ V) (hΩ : CannasHarness.skew Ω) : ∃ (k n : ℕ) (b : Module.Basis (Fin k ⊕ (Fin n ⊕ Fin n)) ℝ V),
  (∀ (i : Fin k) (v : V), Ω (b (Sum.inl i)) v = 0) ∧
  (∀ (i j : Fin n), Ω (b (Sum.inr (Sum.inl i))) (b (Sum.inr (Sum.inl j))) = 0) ∧
  (∀ (i j : Fin n), Ω (b (Sum.inr (Sum.inr i))) (b (Sum.inr (Sum.inr j))) = 0) ∧
  (∀ (i j : Fin n), Ω (b (Sum.inr (Sum.inl i))) (b (Sum.inr (Sum.inr j))) = (if i = j then (1 : ℝ) else (0 : ℝ))) :=
by
  classical
  have split_pair {V : Type u} [AddCommGroup V] [Module ℝ V]
      (Ω : LinearMap.BilinForm ℝ V) (hΩ : ∀ v w, Ω v w = - Ω w v)
      (e f : V) (hef : Ω e f = 1) :
      ∃ (W : Submodule ℝ V) (E : ((ℝ × ℝ) × W) ≃ₗ[ℝ] V),
        W ≠ ⊤ ∧
        (∀ w : W, Ω e (w : V) = 0) ∧
        (∀ w : W, Ω f (w : V) = 0) ∧
        (∀ x, E x = x.1.1 • e + x.1.2 • f + x.2) := by
    classical
    have hee : Ω e e = 0 := by have := hΩ e e; linarith
    have hff : Ω f f = 0 := by have := hΩ f f; linarith
    have hfe : Ω f e = -1 := by rw [hΩ, hef]
    let W : Submodule ℝ V := LinearMap.ker (Ω e) ⊓ LinearMap.ker (Ω f)
    have hWe : ∀ w : W, Ω e (w : V) = 0 := fun w => w.property.1
    have hWf : ∀ w : W, Ω f (w : V) = 0 := fun w => w.property.2
    have hwe : ∀ w : W, Ω (w : V) e = 0 := by
      intro w
      rw [hΩ, hWe, neg_zero]
    have hwf : ∀ w : W, Ω (w : V) f = 0 := by
      intro w
      rw [hΩ, hWf, neg_zero]
    let L : ((ℝ × ℝ) × W) →ₗ[ℝ] V :=
      { toFun := fun x => x.1.1 • e + x.1.2 • f + x.2
        map_add' := by
          intro x y
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
          abel
        map_smul' := by
          intro a x
          simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
            smul_add, smul_smul, smul_eq_mul, RingHom.id_apply] }
    have hLf : ∀ x, Ω (L x) f = x.1.1 := by
      intro x
      simp [L, map_add, map_smul, hff, hef, hwf, smul_eq_mul]
    have heL : ∀ x, Ω e (L x) = x.1.2 := by
      intro x
      simp [L, map_add, map_smul, hee, hef, hWe, smul_eq_mul]
    have hLi : Function.Injective L := by
      intro x y h
      have ha : x.1.1 = y.1.1 := by
        simpa only [hLf] using congrArg (fun v => Ω v f) h
      have hb : x.1.2 = y.1.2 := by
        simpa only [heL] using congrArg (fun v => Ω e v) h
      apply Prod.ext (Prod.ext ha hb)
      apply Subtype.ext
      change x.1.1 • e + x.1.2 • f + (x.2 : V) =
        y.1.1 • e + y.1.2 • f + (y.2 : V) at h
      rw [ha, hb] at h
      exact add_left_cancel h
    have hLs : Function.Surjective L := by
      intro v
      have hres : v - (Ω v f) • e - (Ω e v) • f ∈ W := by
        constructor
        · change Ω e (v - (Ω v f) • e - (Ω e v) • f) = 0
          simp [map_sub, map_smul, hee, hef, smul_eq_mul]
        · change Ω f (v - (Ω v f) • e - (Ω e v) • f) = 0
          simp [map_sub, map_smul, hfe, hff, hΩ f v, smul_eq_mul]
      refine ⟨((Ω v f, Ω e v), ⟨_, hres⟩), ?_⟩
      change (Ω v f) • e + (Ω e v) • f +
        (v - (Ω v f) • e - (Ω e v) • f) = v
      abel
    let E := LinearEquiv.ofBijective L ⟨hLi, hLs⟩
    refine ⟨W, E, ?_, hWe, hWf, fun _ => rfl⟩
    intro h
    have hfW : f ∈ W := by rw [h]; trivial
    have hz : Ω e f = 0 := hfW.1
    linarith

  let insertPairIndex (k n : ℕ) :
      (Fin k ⊕ (Fin (n + 1) ⊕ Fin (n + 1))) ≃
        (Fin 2 ⊕ (Fin k ⊕ (Fin n ⊕ Fin n))) :=
    { toFun := Sum.elim
        (fun i => Sum.inr (Sum.inl i))
        (Sum.elim
          (Fin.cases (Sum.inl 0) (fun i => Sum.inr (Sum.inr (Sum.inl i))))
          (Fin.cases (Sum.inl 1) (fun i => Sum.inr (Sum.inr (Sum.inr i)))))
      invFun := Sum.elim
        (Fin.cases (Sum.inr (Sum.inl 0)) (fun _ => Sum.inr (Sum.inr 0)))
        (Sum.elim
          Sum.inl
          (Sum.elim
            (fun i => Sum.inr (Sum.inl i.succ))
            (fun i => Sum.inr (Sum.inr i.succ))))
      left_inv := by
        rintro (i | (i | i))
        · rfl
        · refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        · refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      right_inv := by
        rintro (i | (i | (i | i)))
        · fin_cases i <;> rfl
        · rfl
        · rfl
        · rfl }

  have standardForm_aux : ∀ d : ℕ, ∀ (V : Type u)
      [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d → ∀ (Ω : LinearMap.BilinForm ℝ V),
      (∀ v w, Ω v w = - Ω w v) →
      ∃ (k n : ℕ) (b : Module.Basis (Fin k ⊕ (Fin n ⊕ Fin n)) ℝ V),
        (∀ (i : Fin k) (v : V), Ω (b (Sum.inl i)) v = 0) ∧
        (∀ (i j : Fin n), Ω (b (Sum.inr (Sum.inl i))) (b (Sum.inr (Sum.inl j))) = 0) ∧
        (∀ (i j : Fin n), Ω (b (Sum.inr (Sum.inr i))) (b (Sum.inr (Sum.inr j))) = 0) ∧
        (∀ (i j : Fin n), Ω (b (Sum.inr (Sum.inl i))) (b (Sum.inr (Sum.inr j))) =
          (if i = j then (1 : ℝ) else 0)) := by
    classical
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro V _ _ _ hd Ω hΩ
      by_cases hz : ∀ v w, Ω v w = 0
      · let z : Fin (Module.finrank ℝ V) ≃
            (Fin (Module.finrank ℝ V) ⊕ (Fin 0 ⊕ Fin 0)) :=
          { toFun := Sum.inl
            invFun := Sum.elim id (Sum.elim Fin.elim0 Fin.elim0)
            left_inv := fun _ => rfl
            right_inv := by
              rintro (i | (i | i))
              · rfl
              · exact Fin.elim0 i
              · exact Fin.elim0 i }
        refine ⟨Module.finrank ℝ V, 0, (Module.finBasis ℝ V).reindex z,
          fun i v => hz _ _, ?_, ?_, ?_⟩
        all_goals intro i; exact Fin.elim0 i
      push Not at hz
      obtain ⟨e, g, heg⟩ := hz
      let f : V := (Ω e g)⁻¹ • g
      have hef : Ω e f = 1 := by
        simp [f, map_smul, smul_eq_mul, heg]
      have hee : Ω e e = 0 := by have := hΩ e e; linarith
      have hff : Ω f f = 0 := by have := hΩ f f; linarith
      obtain ⟨W, E, hne, hWe, hWf, hE⟩ := split_pair Ω hΩ e f hef
      have hwe : ∀ w : W, Ω (w : V) e = 0 := by
        intro w
        rw [hΩ, hWe, neg_zero]
      have hwf : ∀ w : W, Ω (w : V) f = 0 := by
        intro w
        rw [hΩ, hWf, neg_zero]
      have hlt : Module.finrank ℝ W < d := by
        rw [← hd]
        exact Submodule.finrank_lt hne
      obtain ⟨k, n, b, hu, he, hf, hefW⟩ :=
        ih (Module.finrank ℝ W) hlt W rfl (Ω.restrict W) (fun v w => hΩ v w)
      let b' : Module.Basis (Fin k ⊕ (Fin (n+1) ⊕ Fin (n+1))) ℝ V :=
        (((Module.Basis.finTwoProd ℝ).prod b).map E).reindex (insertPairIndex k n).symm
      have bU (i : Fin k) : b' (Sum.inl i) = (b (Sum.inl i) : V) := by
        simp [b', Module.Basis.reindex_apply, insertPairIndex, hE]
      have bE0 : b' (Sum.inr (Sum.inl 0)) = e := by
        simp [b', Module.Basis.reindex_apply, insertPairIndex, hE]
      have bF0 : b' (Sum.inr (Sum.inr 0)) = f := by
        simp [b', Module.Basis.reindex_apply, insertPairIndex, hE]
      have bEs (i : Fin n) : b' (Sum.inr (Sum.inl i.succ)) =
          (b (Sum.inr (Sum.inl i)) : V) := by
        simp [b', Module.Basis.reindex_apply, insertPairIndex, hE]
      have bFs (i : Fin n) : b' (Sum.inr (Sum.inr i.succ)) =
          (b (Sum.inr (Sum.inr i)) : V) := by
        simp [b', Module.Basis.reindex_apply, insertPairIndex, hE]
      refine ⟨k, n+1, b', ?_, ?_, ?_, ?_⟩
      · intro i v
        obtain ⟨x, rfl⟩ := E.surjective v
        rw [bU, hE]
        have hux : Ω (b (Sum.inl i) : V) (x.2 : V) = 0 := hu i x.2
        simp [map_add, map_smul, hwe, hwf, hux, smul_eq_mul]
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases ?_ (fun j => ?_) j
          · rw [bE0]; exact hee
          · rw [bE0, bEs]; exact hWe _
        · refine Fin.cases ?_ (fun j => ?_) j
          · rw [bEs, bE0]; exact hwe _
          · rw [bEs, bEs]; exact he i j
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases ?_ (fun j => ?_) j
          · rw [bF0]; exact hff
          · rw [bF0, bFs]; exact hWf _
        · refine Fin.cases ?_ (fun j => ?_) j
          · rw [bFs, bF0]; exact hwf _
          · rw [bFs, bFs]; exact hf i j
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases ?_ (fun j => ?_) j
          · simp [bE0, bF0, hef]
          · simp [bE0, bFs, hWe]
            exact (Fin.succ_ne_zero j).symm
        · refine Fin.cases ?_ (fun j => ?_) j
          · simp [bEs, bF0, hwf]
          · simp only [bEs, bFs, Fin.succ_inj]
            exact hefW i j

  exact standardForm_aux (Module.finrank ℝ V) V rfl Ω hΩ

