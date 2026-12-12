import CannasHarness.Chapter13ActualHomework9PsiForward
import CannasHarness.Chapter13ActualHomework9ComplementGraph
import CannasHarness.Chapter12ActualAlternatingPairSplitting

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open Set Function Module CannasHarness.Smooth.HW08ActualHomogeneous
namespace CannasHarness.Smooth.HW09ActualPsi

universe u

private def bookRotatePlane : Module.End ℝ (ℝ×ℝ) :=
  (-LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)

/-- Independent existence route: start with the previously proved actual
symplectic pair split, rotate its standard plane, and induct on the retained
orthogonal complement. No Lagrangian complement is needed as an input. -/
private theorem bookActualCompatibleInduction (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (B : LinearMap.BilinForm ℝ V), B.IsAlt → B.Nondegenerate →
      finrank ℝ V=n → Nonempty (BookCompatibleStructures B) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ B hAlt hN hd
    by_cases hn : n=0
    · have hzero : ∀ x : V, x=0 := finrank_zero_iff_forall_zero.mp (hd.trans hn)
      refine ⟨⟨0,?_,?_,?_⟩⟩
      · apply LinearMap.ext
        intro x
        change (0 : V) = -x
        rw [hzero x,neg_zero]
      · intro x y
        rw [hzero x,hzero y]
      · intro x hx
        exact (hx (hzero x)).elim
    · obtain ⟨P⟩ := nativeAlternatingPairSplit_exists B hAlt hN (hd ▸ Nat.pos_of_ne_zero hn)
      have hdim : n=2+finrank ℝ P.rest := hd.symm.trans P.finrank_eq
      have hlt : finrank ℝ P.rest<n := by omega
      obtain ⟨K⟩ := ih (finrank ℝ P.rest) hlt P.rest (B.restrict P.rest)
        P.alternates P.nondegenerate rfl
      let E := P.coords
      let G := bookRotatePlane.prodMap K.1
      let J := E.symm.toLinearMap.comp (G.comp E.toLinearMap)
      have hj (x : V) : E (J x)=((-(E x).1.2,(E x).1.1),K.1 (E x).2) := by
        change E (E.symm ((-(E x).1.2,(E x).1.1),K.1 (E x).2))=_
        exact E.apply_symm_apply _
      have hmetric (x y : V) : B x (J y) =
          (E x).1.1*(E y).1.1+(E x).1.2*(E y).1.2+B.restrict P.rest (E x).2 (K.1 (E y).2) := by
        rw [P.formula x (J y)]
        change (E x).1.1*(E (J y)).1.2-(E x).1.2*(E (J y)).1.1+
          B.restrict P.rest (E x).2 (E (J y)).2 = _
        rw [hj y]
        ring
      refine ⟨⟨J,?_,?_,?_⟩⟩
      · apply LinearMap.ext
        intro x
        apply E.injective
        change E (J (J x))=E (-x)
        rw [hj,hj,bookCompatible_sq,map_neg]
        rfl
      · intro x y
        change B x (J y)=B y (J x)
        rw [hmetric x y,hmetric y x,K.2.2.1 (E x).2 (E y).2]
        ring
      · intro x hx
        change 0<B x (J x)
        rw [hmetric]
        let a := (E x).1.1
        let b := (E x).1.2
        let w := (E x).2
        change 0<a*a+b*b+B.restrict P.rest w (K.1 w)
        by_cases hw : w=0
        · have hw0 : B.restrict P.rest w (K.1 w)=0 := by
            rw [hw]
            simp
          rw [hw0,add_zero]
          by_cases ha : a=0
          · have hb : b≠0 := by
              intro hb
              apply hx
              apply E.injective
              rw [map_zero]
              exact Prod.ext (Prod.ext ha hb) hw
            exact add_pos_of_nonneg_of_pos (mul_self_nonneg a) (mul_self_pos.mpr hb)
          · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr ha) (mul_self_nonneg b)
        · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_self_nonneg a) (mul_self_nonneg b))
            (K.2.2.2 w hw)

variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem bookActualCompatibleStructure_exists (Ω : LinearMap.BilinForm ℝ V)
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate) : Nonempty (BookCompatibleStructures Ω) :=
  bookActualCompatibleInduction (finrank ℝ V) V Ω alt hN rfl

/-- Discharge the reference choice for any actual Lagrangian, by a proof
separate from and without rebuilding the historical §8.2 correction. -/
theorem bookActualReferenceLagrangian_exists (Ω : LinearMap.BilinForm ℝ V)
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (L₀ : Submodule ℝ V) (h₀ : BookLagrangian Ω L₀) :
    ∃ R : BookComplements L₀, BookLagrangian Ω R.1 := by
  obtain ⟨J⟩ := bookActualCompatibleStructure_exists Ω alt hN
  exact ⟨⟨Submodule.map J.1 L₀,bookCompatible_image_isCompl J h₀⟩,
    bookCompatible_image_lagrangian alt J h₀⟩

#print axioms bookActualCompatibleStructure_exists
#print axioms bookActualReferenceLagrangian_exists
end CannasHarness.Smooth.HW09ActualPsi
