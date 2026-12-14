import CannasHarness.HW23ActualBorelBaseChange

set_option autoImplicit false
set_option warningAsError true
open Set Topology
open scoped CannasHarness.Smooth.HW23ActualBorelBaseChange

namespace CannasHarness.Raw
open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelBaseChange

theorem literal_radian_borel_arbitrary_base_change {P E X : Type*}
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]
    [AddAction (AddCircle (2 * Real.pi)) P] [ContinuousVAdd (AddCircle (2 * Real.pi)) P]
    [AddAction (AddCircle (2 * Real.pi)) E] [ContinuousVAdd (AddCircle (2 * Real.pi)) E]
    (f : X → Quotient (AddAction.orbitRel (AddCircle (2 * Real.pi)) P)) :
    let G := AddCircle (2 * Real.pi)
    let B := Quotient (AddAction.orbitRel G P)
    let Q := Quotient (AddAction.orbitRel G (P × E))
    let proj : Q → B := borelProjection G P E
    let P' := PrincipalPullback G P X f
    let R := AddAction.orbitRel G (P' × E)
    let T : Set (X × Q) := {z | f z.1 = proj z.2}
    let C : P' × E → T := fun z =>
      ⟨(z.1.1.1,Quotient.mk (AddAction.orbitRel G (P × E)) (z.1.1.2,z.2)),z.1.property⟩
    IsOpenQuotientMap C ∧
    (∀ z w, C z = C w ↔ R z w) ∧
    ∃ H : Quotient R ≃ₜ T,
      (∀ z, H (Quotient.mk R z) = C z) ∧
      (∀ z, H.symm (C z) = Quotient.mk R z) ∧
      (∀ q, (H q).1.1 = pulledBorelProjection G P E X f q) := by
  let G := AddCircle (2 * Real.pi)
  refine ⟨actualRawBorelBaseChange_isOpenQuotientMap G P E X f,
    actualRawBorelBaseChange_eq_iff G P E X f,actualBorelBaseChangeHomeo G P E X f,
    ?_,?_,actualBorelBaseChangeHomeo_over_base G P E X f⟩
  · intro z
    exact Subtype.ext (actualBorelBaseChangeHomeo_mk G P E X f z.1 z.2)
  · intro z
    exact actualBorelBaseChangeHomeo_symm_mk G P E X f z.1 z.2

#print axioms literal_radian_borel_arbitrary_base_change
end CannasHarness.Raw
