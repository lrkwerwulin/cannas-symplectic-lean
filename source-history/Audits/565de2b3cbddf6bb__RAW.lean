import CannasHarness.HW23ActualPrincipalOpenBorel

set_option autoImplicit false
set_option warningAsError true
open Set Topology
namespace CannasHarness.Raw
open CannasHarness.Smooth.HW23ActualLocalBorel

theorem literal_actual_radian_principal_open_borel {P E : Type*}
    [TopologicalSpace P] [TopologicalSpace E]
    [AddAction (AddCircle (2 * Real.pi)) P] [ContinuousVAdd (AddCircle (2 * Real.pi)) P]
    [AddAction (AddCircle (2 * Real.pi)) E] [ContinuousVAdd (AddCircle (2 * Real.pi)) E]
    {U : Set (Quotient (AddAction.orbitRel (AddCircle (2 * Real.pi)) P))}
    (C : PrincipalOpenCoordinates (AddCircle (2 * Real.pi)) P U) :
    let G := AddCircle (2 * Real.pi)
    let π := borelProjection G P E
    let Q := Quotient (AddAction.orbitRel G (P × E))
    let V : Set Q := π ⁻¹' U
    (∀ p : P, ∀ e : E,
      π (Quotient.mk (AddAction.orbitRel G (P × E)) (p,e)) =
        Quotient.mk (AddAction.orbitRel G P) p) ∧
    IsOpen V ∧ IsOpenQuotientMap (restrictedBorelMk G P E U) ∧
    ∃ H : V ≃ₜ U × E,
      (∀ (p : PrincipalRegion G P U) (e : E),
        H (⟨Quotient.mk (AddAction.orbitRel G (P × E)) (p.1,e),p.property⟩ : V) =
          ((C.coordinates p).1,-(C.coordinates p).2 +ᵥ e)) ∧
      (∀ (b : U) (e : E), (H.symm (b,e) : Q) =
        Quotient.mk (AddAction.orbitRel G (P × E)) ((C.coordinates.symm (b,0)).1,e)) ∧
      (∀ q : V, (H q).1 = ⟨π q,q.property⟩) := by
  let G := AddCircle (2 * Real.pi)
  exact ⟨borelProjection_mk G P E,actualLocalBorelRegion_isOpen G P E C.base_open,
    restrictedBorelMk_isOpenQuotientMap G P E C.base_open,
    actualLocalBorelHomeo G P E C,actualLocalBorelHomeo_mk G P E C,
    actualLocalBorelHomeo_symm_center G P E C,actualLocalBorelHomeo_over_base G P E C⟩

#print axioms literal_actual_radian_principal_open_borel
end CannasHarness.Raw
