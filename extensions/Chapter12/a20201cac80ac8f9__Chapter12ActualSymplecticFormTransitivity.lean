import CannasHarness.Chapter12ActualAlternatingPairSplitting

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW08ActualHomogeneous

universe u

private theorem nativeAlternatingIsometry_induction (n : ℕ) :
    ∀ (X Y : Type u) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
      [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
      (B : LinearMap.BilinForm ℝ X) (C : LinearMap.BilinForm ℝ Y),
      B.IsAlt → B.Nondegenerate → C.IsAlt → C.Nondegenerate →
      finrank ℝ X=n → finrank ℝ Y=n →
      ∃ A : X≃ₗ[ℝ]Y, ∀ x y : X, C (A x) (A y)=B x y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X Y _ _ _ _ _ _ B C hBA hBN hCA hCN hX hY
    by_cases hn : n=0
    · let A := LinearEquiv.ofFinrankEq X Y (hX.trans hY.symm)
      refine ⟨A,?_⟩
      intro x y
      have hx : x=0 := (finrank_zero_iff_forall_zero.mp (hX.trans hn)) x
      rw [hx]
      simp
    · have hpos : 0<n := Nat.pos_of_ne_zero hn
      obtain ⟨P⟩ := nativeAlternatingPairSplit_exists B hBA hBN (by rw [hX]; exact hpos)
      obtain ⟨Q⟩ := nativeAlternatingPairSplit_exists C hCA hCN (by rw [hY]; exact hpos)
      have hp : n=2+finrank ℝ P.rest := hX.symm.trans P.finrank_eq
      have hq : n=2+finrank ℝ Q.rest := hY.symm.trans Q.finrank_eq
      have hlt : finrank ℝ P.rest<n := by omega
      have hd : finrank ℝ Q.rest=finrank ℝ P.rest := by omega
      obtain ⟨g,hg⟩ := ih (finrank ℝ P.rest) hlt P.rest Q.rest
        (B.restrict P.rest) (C.restrict Q.rest)
        P.alternates P.nondegenerate Q.alternates Q.nondegenerate rfl hd
      let G := LinearEquiv.prodCongr (LinearEquiv.refl ℝ (ℝ×ℝ)) g
      let A := P.coords.trans (G.trans Q.coords.symm)
      have hA (x : X) : Q.coords (A x)=((P.coords x).1,g (P.coords x).2) :=
        Q.coords.apply_symm_apply _
      refine ⟨A,?_⟩
      intro x y
      rw [Q.formula (A x) (A y),P.formula x y,hA x,hA y]
      simp only [hg]

/-- Direct pair induction gives a genuine isometry between any two actual
nondegenerate alternating real forms of the same finite dimension. -/
theorem nativeAlternatingForms_isometry_of_equal_rank
    {X Y : Type u} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (B : LinearMap.BilinForm ℝ X) (C : LinearMap.BilinForm ℝ Y)
    (hBA : B.IsAlt) (hBN : B.Nondegenerate) (hCA : C.IsAlt) (hCN : C.Nondegenerate)
    (hdim : finrank ℝ X=finrank ℝ Y) :
    ∃ A : X≃ₗ[ℝ]Y, ∀ x y : X, C (A x) (A y)=B x y :=
  nativeAlternatingIsometry_induction (finrank ℝ X) X Y B C hBA hBN hCA hCN rfl hdim.symm

#print axioms nativeAlternatingForms_isometry_of_equal_rank
end CannasHarness.Smooth.HW08ActualHomogeneous
