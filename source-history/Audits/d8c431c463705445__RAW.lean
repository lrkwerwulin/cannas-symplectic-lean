import CannasHarness.Chapter25ActualBalancedLinkPhaseQuotient

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CannasHarness.Smooth.Ch25Conifold
namespace CannasHarness.Independent.Ch25BalancedLink

local instance : MulAction Circle
    ({u : ℂ × ℂ // Complex.normSq u.1 + Complex.normSq u.2 = 1} ×
     {v : ℂ × ℂ // Complex.normSq v.1 + Complex.normSq v.2 = 1}) :=
  oppositePhaseMulAction

/-- All types and coordinates in this check are literal. The quotient
uses the actual phase action on the indicated two unit complex rows. -/
theorem normalized_zero_level_native_quotient :
    ∃ h : Quotient (MulAction.orbitRel Circle
      ({u : ℂ × ℂ // Complex.normSq u.1 + Complex.normSq u.2 = 1} ×
       {v : ℂ × ℂ // Complex.normSq v.1 + Complex.normSq v.2 = 1})) ≃ₜ
        {m : (ℂ × ℂ) × (ℂ × ℂ) //
          m.1.1*m.2.2 - m.1.2*m.2.1 = 0 ∧
          (Complex.normSq m.1.1 + Complex.normSq m.1.2) +
            (Complex.normSq m.2.1 + Complex.normSq m.2.2) = 1},
      ∀ u v, (h (Quotient.mk _ (u,v))).val =
        ((u.val.1*v.val.1,u.val.1*v.val.2),(u.val.2*v.val.1,u.val.2*v.val.2)) := by
  exact ⟨actualOppositePhaseLinkHomeomorph,fun _ _ => rfl⟩

theorem normalized_zero_level_matrix_fibers
    (u u' : {u : ℂ × ℂ // Complex.normSq u.1 + Complex.normSq u.2 = 1})
    (v v' : {v : ℂ × ℂ // Complex.normSq v.1 + Complex.normSq v.2 = 1}) :
    ((u.val.1*v.val.1,u.val.1*v.val.2),(u.val.2*v.val.1,u.val.2*v.val.2)) =
      ((u'.val.1*v'.val.1,u'.val.1*v'.val.2),(u'.val.2*v'.val.1,u'.val.2*v'.val.2)) ↔
    ∃ z : Circle,
      u'.val = ((z : ℂ)*u.val.1,(z : ℂ)*u.val.2) ∧
      v'.val = ((z : ℂ)⁻¹*v.val.1,(z : ℂ)⁻¹*v.val.2) := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (pairToDetLink_fibers (u,v) (u',v')).mp (Subtype.ext h)
    exact ⟨z,(congrArg (fun p : UnitPair => p.1.val) hz).symm,
      (congrArg (fun p : UnitPair => p.2.val) hz).symm⟩
  · rintro ⟨z,hu,hv⟩
    have hz : z • ((u,v) : UnitPair) = (u',v') :=
      Prod.ext (Subtype.ext hu.symm) (Subtype.ext hv.symm)
    exact congrArg Subtype.val ((pairToDetLink_fibers (u,v) (u',v')).mpr ⟨z,hz⟩)

#print axioms normalized_zero_level_native_quotient
#print axioms normalized_zero_level_matrix_fibers
end CannasHarness.Independent.Ch25BalancedLink
