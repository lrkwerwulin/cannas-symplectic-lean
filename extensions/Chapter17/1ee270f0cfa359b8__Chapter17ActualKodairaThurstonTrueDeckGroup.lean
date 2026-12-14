import CannasHarness.Chapter17ActualKodairaThurstonCoverLabel
import Mathlib.Topology.Homeomorph.Defs

/-! The true group of covering-preserving homeomorphisms of the actual
printed real phase space is precisely the original affine subgroup.
Neither a fundamental-group theorem nor a Hurewicz theorem is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualKodairaThurston

/-- Exactly the homeomorphisms of the original covering space commuting
with its given projection, with usual function-composition multiplication. -/
def ktActualDeckGroup : Subgroup (Phase ≃ₜ Phase) where
  carrier := {D | ∀ x, ktProjection (D x) = ktProjection x}
  one_mem' := fun _ => rfl
  mul_mem' := fun {D E} hD hE x => (hD (E x)).trans (hE x)
  inv_mem' := by
    intro D hD x
    have h := hD (D.symm x)
    change ktProjection (D (D.symm x)) = ktProjection (D.symm x) at h
    rw [D.apply_symm_apply] at h
    exact h.symm

theorem ktActualDeckGroup_mem_iff (D : Phase ≃ₜ Phase) :
    D ∈ ktActualDeckGroup ↔ ktProjection ∘ D = ktProjection :=
  ⟨fun h => funext h,fun h x => congrFun h x⟩

/-- The actual affine action of the original printed permutation regarded
as a homeomorphism, with the inverse given by the same action of γ⁻¹. -/
def ktDeckHomeomorph (γ : PrintedGamma) : Phase ≃ₜ Phase where
  toFun := (γ • ·)
  invFun := (γ⁻¹ • ·)
  left_inv x := by
    change γ⁻¹ • (γ • x) = x
    rw [← mul_smul,inv_mul_cancel,one_smul]
  right_inv x := by
    change γ • (γ⁻¹ • x) = x
    rw [← mul_smul,mul_inv_cancel,one_smul]
  continuous_toFun := continuous_const_smul γ
  continuous_invFun := continuous_const_smul γ⁻¹

@[simp] theorem ktDeckHomeomorph_apply (γ : PrintedGamma) (x : Phase) :
    ktDeckHomeomorph γ x = γ • x := rfl

def ktPrintedGammaDeckHom : PrintedGamma →* ktActualDeckGroup where
  toFun γ := ⟨ktDeckHomeomorph γ,ktProjection_smul γ⟩
  map_one' := Subtype.ext (Homeomorph.ext fun x => one_smul PrintedGamma x)
  map_mul' γ η := Subtype.ext (Homeomorph.ext fun x => mul_smul γ η x)

theorem ktPrintedGammaDeckHom_bijective : Bijective ktPrintedGammaDeckHom := by
  constructor
  · intro γ η h
    exact IsCancelSMul.right_cancel γ η (0 : Phase)
      (congrArg (fun D : ktActualDeckGroup => D.val (0 : Phase)) h)
  · intro D
    obtain ⟨γ,hγ,_⟩ := ktContinuousProjectionPreserving_existsUnique
      D.val D.val.continuous D.property
    exact ⟨γ,Subtype.ext (Homeomorph.ext fun x => (hγ x).symm)⟩

/-- The entire deck transformation group of the actual cover is Γ. -/
def ktActualDeckGroupEquiv : PrintedGamma ≃* ktActualDeckGroup :=
  MulEquiv.ofBijective ktPrintedGammaDeckHom ktPrintedGammaDeckHom_bijective

@[simp] theorem ktActualDeckGroupEquiv_apply (γ : PrintedGamma) (x : Phase) :
    (ktActualDeckGroupEquiv γ).val x = γ • x := rfl

/-- The inverse isomorphism can be read from the displacement of any
one genuine point; it is not an abstract choice of label for the group. -/
theorem ktActualDeckGroupEquiv_symm_is_label (D : ktActualDeckGroup) (x : Phase) :
    ktActualDeckGroupEquiv.symm D = ktProjectionPreservingLabel D.val D.property x := by
  apply ktProjectionPreservingLabel_unique D.val D.property x
  have h := congrArg (fun E : ktActualDeckGroup => E.val x) (ktActualDeckGroupEquiv.apply_symm_apply D)
  exact h

/-- Genuine deck evaluation into the literal fiber of the orbit map. -/
def ktActualDeckEvaluate (x : Phase) (D : ktActualDeckGroup) :
    (ktProjection ⁻¹' ({ktProjection x} : Set ActualKTQuotient)) :=
  ⟨D.val x,D.property x⟩

theorem ktActualDeckEvaluate_bijective (x : Phase) : Bijective (ktActualDeckEvaluate x) := by
  constructor
  · intro D E he
    apply ktActualDeckGroupEquiv.symm.injective
    have hD : ktActualDeckGroupEquiv.symm D • x = D.val x :=
      congrArg (fun G : ktActualDeckGroup => G.val x) (ktActualDeckGroupEquiv.apply_symm_apply D)
    have hE : ktActualDeckGroupEquiv.symm E • x = E.val x :=
      congrArg (fun G : ktActualDeckGroup => G.val x) (ktActualDeckGroupEquiv.apply_symm_apply E)
    exact IsCancelSMul.right_cancel _ _ x (hD.trans ((congrArg Subtype.val he).trans hE.symm))
  · intro y
    have hy : ktProjection y = ktProjection x := y.2
    obtain ⟨γ,hγ⟩ := (ktProjection_eq_iff_exists_smul x y).1 hy.symm
    exact ⟨ktActualDeckGroupEquiv γ,Subtype.ext hγ⟩

def ktActualDeckFiberEquiv (x : Phase) :
    ktActualDeckGroup ≃ (ktProjection ⁻¹' ({ktProjection x} : Set ActualKTQuotient)) :=
  Equiv.ofBijective (ktActualDeckEvaluate x) (ktActualDeckEvaluate_bijective x)

theorem ktActualDeckGroup_eq_identity_of_fixed (D : ktActualDeckGroup) (x : Phase) (hx : D.val x = x) :
    D = 1 :=
  (ktActualDeckEvaluate_bijective x).1 (Subtype.ext hx)

#print axioms ktActualDeckGroup_mem_iff
#print axioms ktDeckHomeomorph
#print axioms ktPrintedGammaDeckHom_bijective
#print axioms ktActualDeckGroupEquiv
#print axioms ktActualDeckGroupEquiv_symm_is_label
#print axioms ktActualDeckEvaluate_bijective
#print axioms ktActualDeckGroup_eq_identity_of_fixed

end CannasHarness.Ch17ActualKodairaThurston
