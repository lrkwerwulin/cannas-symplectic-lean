import CannasHarness.Expansion3000.LinearMaps

/-! Cannas §1.2 PDF14:b001: classification by the actual real dimension,
after and distinct from the standard-basis theorem for alternating forms. -/
set_option autoImplicit false
set_option warningAsError true
namespace CannasHarness.Linear
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- The printed classification criterion on actual alternating nondegenerate
bilinear forms, without assuming any already preserving linear map. -/
def symplecticLinearClassificationStatement (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) : Prop :=
  Ω.IsAlt → Ω.Nondegenerate → Ψ.IsAlt → Ψ.Nondegenerate →
    (Nonempty (SymplecticEquiv Ω Ψ) ↔ Module.finrank ℝ V = Module.finrank ℝ W)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The completeness's necessary direction uses the underlying actual
linear equivalence, independently of any normal-form existence. -/
theorem finrank_eq_of_symplecticEquiv (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) (e : SymplecticEquiv Ω Ψ) :
    Module.finrank ℝ V = Module.finrank ℝ W :=
  e.toLinearEquiv.finrank_eq

/-- Actual classification corollary, using the verified basis theorem
rather than reproving a bilinear normal form. -/
theorem symplecticLinearClassification (Ω : LinearMap.BilinForm ℝ V)
    (Ψ : LinearMap.BilinForm ℝ W) : symplecticLinearClassificationStatement Ω Ψ := by
  classical
  intro hΩ hnΩ hΨ hnΨ
  constructor
  · rintro ⟨e⟩
    exact finrank_eq_of_symplecticEquiv Ω Ψ e
  · intro hdim
    have hsΩ : CannasHarness.skew Ω := fun x y => (hΩ.neg_eq y x).symm
    have hsΨ : CannasHarness.skew Ψ := fun x y => (hΨ.neg_eq y x).symm
    obtain ⟨k,n,b,hbr,hbe,hbf,hbef⟩ := CannasHarness.standard_form Ω hsΩ
    obtain ⟨l,m,c,hcr,hce,hcf,hcef⟩ := CannasHarness.standard_form Ψ hsΨ
    have hk : k = 0 := by
      by_contra hn
      let i : Fin k := ⟨0,by omega⟩
      exact b.ne_zero (Sum.inl i) (hnΩ.1 _ (hbr i))
    have hl : l = 0 := by
      by_contra hn
      let i : Fin l := ⟨0,by omega⟩
      exact c.ne_zero (Sum.inl i) (hnΨ.1 _ (hcr i))
    subst k l
    have hb : Module.finrank ℝ V = n+n := by simpa using Module.finrank_eq_card_basis b
    have hc : Module.finrank ℝ W = m+m := by simpa using Module.finrank_eq_card_basis c
    have hnm : n=m := by omega
    subst m
    let e := b.equiv c (Equiv.refl _)
    refine ⟨symplecticEquivOfLinearEquiv e ((preservesForm_iff_pullback Ω Ψ _).mpr ?_)⟩
    apply LinearMap.BilinForm.ext_basis b
    intro i j
    have hev (x : Fin 0 ⊕ (Fin n ⊕ Fin n)) : e (b x) = c x :=
      b.equiv_apply (b' := c) (e := Equiv.refl _) x
    change Ψ (e (b i)) (e (b j)) = Ω (b i) (b j)
    rw [hev,hev]
    rcases i with i | i
    · exact Fin.elim0 i
    rcases j with j | j
    · exact Fin.elim0 j
    rcases i with i | i <;> rcases j with j | j
    · rw [hce,hbe]
    · rw [hcef,hbef]
    · rw [hsΨ,hsΩ,hcef,hbef]
    · rw [hcf,hbf]

#print axioms symplecticLinearClassification
#print axioms symplecticLinearClassificationStatement
#print axioms finrank_eq_of_symplecticEquiv
end CannasHarness.Linear
