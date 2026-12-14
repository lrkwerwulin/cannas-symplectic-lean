import CannasHarness.Chapter25ActualFullBalancedConeQuotient

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CannasHarness.Smooth.Ch25Conifold
namespace CannasHarness.Independent.Ch25FullBalancedCone

private abbrev B := {p : (ℂ × ℂ) × (ℂ × ℂ) //
  Complex.normSq p.1.1 + Complex.normSq p.1.2 =
  Complex.normSq p.2.1 + Complex.normSq p.2.2}
private abbrev C := {m : (ℂ × ℂ) × (ℂ × ℂ) // m.1.1*m.2.2 - m.1.2*m.2.1 = 0}

local instance : MulAction Circle B := fullBalancedMulAction

theorem literal_full_balanced_quotient_including_vertex :
    ∃ e : Quotient (MulAction.orbitRel Circle B) ≃ₜ C,
      (∀ p : B, (e (Quotient.mk _ p)).val =
        ((p.val.1.1*p.val.2.1,p.val.1.1*p.val.2.2),
         (p.val.1.2*p.val.2.1,p.val.1.2*p.val.2.2))) ∧
      (e (Quotient.mk _ (⟨0,rfl⟩ : B))).val = 0 := by
  refine ⟨actualFullBalancedConeHomeomorph,fun _ => rfl,?_⟩
  exact congrArg Subtype.val actualFullBalancedConeHomeomorph_zero

theorem literal_full_balanced_outer_product_proper :
    ∃ f : B → C, IsProperMap f ∧
      ∀ p : B, (f p).val =
        ((p.val.1.1*p.val.2.1,p.val.1.1*p.val.2.2),
         (p.val.1.2*p.val.2.1,p.val.1.2*p.val.2.2)) := by
  exact ⟨balancedToCone,balancedToCone_proper,fun _ => rfl⟩

theorem literal_full_balanced_outer_product_fibers (p q : B) :
    ((p.val.1.1*p.val.2.1,p.val.1.1*p.val.2.2),
     (p.val.1.2*p.val.2.1,p.val.1.2*p.val.2.2)) =
    ((q.val.1.1*q.val.2.1,q.val.1.1*q.val.2.2),
     (q.val.1.2*q.val.2.1,q.val.1.2*q.val.2.2)) ↔
    ∃ z : Circle,
      q.val.1 = ((z : ℂ)*p.val.1.1,(z : ℂ)*p.val.1.2) ∧
      q.val.2 = ((z : ℂ)⁻¹*p.val.2.1,(z : ℂ)⁻¹*p.val.2.2) := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (balancedToCone_fibers p q).mp (Subtype.ext h)
    exact ⟨z,(congrArg (fun a : BalancedLevel => a.val.1) hz).symm,
      (congrArg (fun a : BalancedLevel => a.val.2) hz).symm⟩
  · rintro ⟨z,h₁,h₂⟩
    have hz : z • (p : BalancedLevel) = (q : BalancedLevel) :=
      Subtype.ext (Prod.ext h₁.symm h₂.symm)
    exact congrArg Subtype.val ((balancedToCone_fibers p q).mpr ⟨z,hz⟩)

#print axioms literal_full_balanced_quotient_including_vertex
#print axioms literal_full_balanced_outer_product_proper
#print axioms literal_full_balanced_outer_product_fibers
end CannasHarness.Independent.Ch25FullBalancedCone
