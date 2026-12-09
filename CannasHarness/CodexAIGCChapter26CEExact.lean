import CannasHarness.CodexAIGCChapter26CECartan

/-! §26.2 PDF173:b003–005: finite reindexing to the literal signed
Chevalley operator and its square-zero complex in every degree. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth.Ch26InvariantExtension

/-- Double deletion is the unique increasing enumeration of the exact
finite set left after erasing the two original indices. -/
theorem ordered_double_delete {n : ℕ} (i j : Fin (n+1)) (hij : i ≤ j)
    (hcard : ((Finset.univ.erase i.castSucc).erase j.succ).card = n) :
    i.castSucc.succAbove ∘ j.succAbove =
      ((Finset.univ.erase i.castSucc).erase j.succ).orderEmbOfFin hcard := by
  apply Finset.orderEmbOfFin_unique hcard
  · intro k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Function.comp_apply]
    have he : i.castSucc.succAbove j = j.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hij)
    refine ⟨?_, Fin.succAbove_ne _ _⟩
    rw [← he]
    exact fun h => Fin.succAbove_ne j k (Fin.succAbove_right_injective h)
  · exact (Fin.strictMono_succAbove i.castSucc).comp (Fin.strictMono_succAbove j)

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
private theorem vecCons_eq_cons {n : ℕ} (x : D) (f : Fin n → D) :
    Matrix.vecCons x f = Fin.cons x f := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem invariantTransportDifferential_formula (n : ℕ)
    (a : Ch26ChevalleyCochain D (n+1)) (v : Fin (n+2) → D) :
    invariantTransportDifferential (G := G) (n+1) a v = ch26ChevalleyEvalSucc (G := G) n a v := by
  rw [invariantTransportDifferential_Cartan]
  unfold ch26ChevalleyEvalSucc
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [not_lt_of_ge (Fin.le_last _), dite_false, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fin.sum_univ_succ]
  simp only [not_lt_of_ge (Fin.zero_le _), dite_false, zero_add]
  rw [← Finset.sum_neg_distrib]
  symm
  calc
    ∑ j : Fin (n+1), _ = ∑ j ∈ Finset.Ici i, _ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hn : ¬ i.castSucc < j.succ := by
        intro h
        exact hj (Finset.mem_Ici.mpr (Fin.succ_le_succ_iff.mp (Fin.castSucc_lt_iff_succ_le.mp h)))
      exact dif_neg hn
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hij : i ≤ j := Finset.mem_Ici.mp hj
      have hlt : i.castSucc < j.succ := Fin.castSucc_lt_iff_succ_le.mpr (Fin.succ_le_succ_iff.mpr hij)
      simp only [dif_pos hlt,Fin.val_succ,Fin.val_castSucc]
      rw [show i.val + (j.val+1) = i.val + j.val + 1 by omega, pow_succ]
      have heq : (j.removeNth (i.castSucc.removeNth v)) = fun t =>
          v (((Finset.univ.erase i.castSucc).erase j.succ).orderEmbOfFin (by
            rw [Finset.card_erase_of_mem (by simp [Ne.symm (ne_of_lt hlt)]),
              Finset.card_erase_of_mem (Finset.mem_univ i.castSucc), Finset.card_univ, Fintype.card_fin]
            omega) t) := by
        funext t
        simp only [Fin.removeNth_apply]
        exact congrArg v (congrFun (ordered_double_delete i j hij _) t)
      rw [heq,vecCons_eq_cons]
      rw [mul_neg_one, neg_mul]
      rfl

theorem invariantTransportDifferential_degree_zero :
    invariantTransportDifferential (D := D) (G := G) 0 = 0 := by
  apply LinearMap.ext
  intro a
  rw [invariantTransportDifferential_apply]
  let e := chartAt D (1 : G)
  let A := extendLeftInvariant (G := G) a
  have h : Form.inChart A 1 = fun _ => a := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    unfold Form.inChart Form.pullback A extendLeftInvariant
    apply congrArg a
    exact Subsingleton.elim _ _
  unfold Form.exteriorDerivative
  change (extDerivWithin (Form.inChart A 1) e.target (e 1)).compContinuousLinearMap
    (mfderiv ID ID e 1) = 0
  rw [h]
  have he : extDerivWithin (fun _ : D => a) e.target (e 1) = 0 := by
    unfold extDerivWithin
    have hf : fderivWithin ℝ (fun _ : D => a) e.target (e 1) = 0 := by simp
    rw [hf, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  rw [he]
  rfl

/-- The exact existing all-degree CE structure is realized by the native
smooth invariant differential, with its original evaluation rule. -/
def actualChevalleyDifferential : Ch26ChevalleyDifferential (D := D) G where
  d := invariantTransportDifferential
  d_zero := invariantTransportDifferential_degree_zero
  formula_succ := invariantTransportDifferential_formula
  square_zero := invariantTransportDifferential_square_zero

theorem ch26ChevalleyExistenceStatement_verified : ch26ChevalleyExistenceStatement (D := D) (G := G) :=
  ⟨actualChevalleyDifferential⟩

theorem actualChevalleyExteriorDerivativeComparison :
    ch26ChevalleyExteriorDerivativeComparison (actualChevalleyDifferential (D := D) (G := G)) := by
  intro n α _ hα
  change invariantTransportDifferential (D := D) (G := G) n (α 1) = α.exteriorDerivative 1
  rw [invariantTransportDifferential_apply, extendLeftInvariant_eq_of_invariant α hα]

#print axioms actualChevalleyExteriorDerivativeComparison

#print axioms ordered_double_delete
#print axioms invariantTransportDifferential_formula
#print axioms invariantTransportDifferential_degree_zero
#print axioms ch26ChevalleyExistenceStatement_verified
end CannasHarness.Smooth.Ch26InvariantExtension
