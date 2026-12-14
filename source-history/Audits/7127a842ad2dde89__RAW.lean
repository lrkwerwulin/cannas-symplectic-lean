import CannasHarness.HW23ActualPrincipalOpenBorelOverlap

set_option autoImplicit false
set_option warningAsError true
open Set Topology

namespace CannasHarness.Raw
open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelOverlap

theorem literal_radian_borel_double_overlap {P E : Type*}
    [TopologicalSpace P] [TopologicalSpace E]
    [AddAction (AddCircle (2 * Real.pi)) P] [ContinuousVAdd (AddCircle (2 * Real.pi)) P]
    [AddAction (AddCircle (2 * Real.pi)) E] [ContinuousVAdd (AddCircle (2 * Real.pi)) E]
    {U V : Set (Quotient (AddAction.orbitRel (AddCircle (2 * Real.pi)) P))}
    (C : PrincipalOpenCoordinates (AddCircle (2 * Real.pi)) P U)
    (D : PrincipalOpenCoordinates (AddCircle (2 * Real.pi)) P V) :
    let G := AddCircle (2 * Real.pi)
    let B := Quotient (AddAction.orbitRel G P)
    let Q := Quotient (AddAction.orbitRel G (P × E))
    let π : Q → B := borelProjection G P E
    let S := U ∩ V
    let hu : S ⊆ U := inter_subset_left
    let hv : S ⊆ V := inter_subset_right
    let a := actualPrincipalOverlapPhase G P C D hu hv
    Continuous a ∧
    (∀ b : S, a b +ᵥ ((D.coordinates.symm (⟨b.1,b.2.2⟩,0)).1) =
      ((C.coordinates.symm (⟨b.1,b.2.1⟩,0)).1)) ∧
    ∃ H : S × E ≃ₜ S × E,
      (∀ b : S, ∀ e : E, H (b,e) = (b,-a b +ᵥ e)) ∧
      (∀ q : {q : Q // π q ∈ S},
        actualLocalBorelHomeo G P E D ⟨q.1,q.2.2⟩ =
          (⟨π q,q.2.2⟩,(H (⟨π q,q.property⟩,
            (actualLocalBorelHomeo G P E C ⟨q.1,q.2.1⟩).2)).2)) := by
  let G := AddCircle (2 * Real.pi)
  let S := U ∩ V
  let hu : S ⊆ U := inter_subset_left
  let hv : S ⊆ V := inter_subset_right
  refine ⟨actualPrincipalOverlapPhase_continuous G P C D hu hv,?_,
    actualBorelOverlapHomeo G P C D hu hv E,?_,?_⟩
  · intro b
    exact congrArg Subtype.val (actualPrincipalOverlapPhase_transports_center G P C D hu hv b)
  · intro b e
    rfl
  · intro q
    exact actualBorelOverlapHomeo_compares_quotient G P C D hu hv E q

theorem literal_radian_borel_triple_overlap {P E : Type*}
    [TopologicalSpace P] [TopologicalSpace E]
    [AddAction (AddCircle (2 * Real.pi)) P]
    [AddAction (AddCircle (2 * Real.pi)) E] [ContinuousVAdd (AddCircle (2 * Real.pi)) E]
    {U V W : Set (Quotient (AddAction.orbitRel (AddCircle (2 * Real.pi)) P))}
    (C : PrincipalOpenCoordinates (AddCircle (2 * Real.pi)) P U)
    (D : PrincipalOpenCoordinates (AddCircle (2 * Real.pi)) P V)
    (F : PrincipalOpenCoordinates (AddCircle (2 * Real.pi)) P W) :
    let G := AddCircle (2 * Real.pi)
    let S := (U ∩ V) ∩ W
    let hu : S ⊆ U := fun _ h => h.1.1
    let hv : S ⊆ V := fun _ h => h.1.2
    let hw : S ⊆ W := fun _ h => h.2
    (∀ b : S, actualPrincipalOverlapPhase G P C F hu hw b =
        actualPrincipalOverlapPhase G P C D hu hv b +
          actualPrincipalOverlapPhase G P D F hv hw b) ∧
    (actualBorelOverlapHomeo G P C D hu hv E).trans
      (actualBorelOverlapHomeo G P D F hv hw E) =
        actualBorelOverlapHomeo G P C F hu hw E := by
  let G := AddCircle (2 * Real.pi)
  let S := (U ∩ V) ∩ W
  let hu : S ⊆ U := fun _ h => h.1.1
  let hv : S ⊆ V := fun _ h => h.1.2
  let hw : S ⊆ W := fun _ h => h.2
  exact ⟨actualPrincipalOverlapPhase_cocycle G P C D F hu hv hw,
    actualBorelOverlapHomeo_cocycle G P C D F hu hv hw E⟩

#print axioms literal_radian_borel_double_overlap
#print axioms literal_radian_borel_triple_overlap
end CannasHarness.Raw
