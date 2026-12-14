import CannasHarness.HW23ActualStockBorelBundle

set_option autoImplicit false
set_option warningAsError true
open Set Topology Bundle
open scoped CannasHarness.Smooth.HW23ActualStockBorelBundle

namespace CannasHarness.Raw
open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelOverlap
open CannasHarness.Smooth.HW23ActualStockBorelBundle

theorem literal_radian_borel_native_local_trivialization {P E : Type*}
    [TopologicalSpace P] [TopologicalSpace E]
    [AddAction (AddCircle (2 * Real.pi)) P] [ContinuousVAdd (AddCircle (2 * Real.pi)) P]
    [AddAction (AddCircle (2 * Real.pi)) E] [ContinuousVAdd (AddCircle (2 * Real.pi)) E]
    {U : Set (Quotient (AddAction.orbitRel (AddCircle (2 * Real.pi)) P))}
    (C : PrincipalOpenCoordinates (AddCircle (2 * Real.pi)) P U) :
    let G := AddCircle (2 * Real.pi)
    let Q := Quotient (AddAction.orbitRel G (P × E))
    let B := Quotient (AddAction.orbitRel G P)
    let proj : Q → B := borelProjection G P E
    ∃ T : Trivialization E proj,
      T.source = proj ⁻¹' U ∧ T.target = U ×ˢ univ ∧
      (∀ q, ∀ (hq : proj q ∈ U), T q =
        (proj q,(actualLocalBorelHomeo G P E C ⟨q,hq⟩).2)) ∧
      (∀ b : U, ∀ e : E, T.toOpenPartialHomeomorph.symm (b.1,e) =
        Quotient.mk (AddAction.orbitRel G (P × E)) ((C.coordinates.symm (b,0)).1,e)) := by
  let G := AddCircle (2 * Real.pi)
  refine ⟨actualBorelTrivialization G P E C,rfl,rfl,?_,actualBorelTrivialization_inv G P E C⟩
  intro q hq
  rw [actualBorelTrivialization_apply G P E C q hq,actualLocalBorelHomeo_over_base]

theorem literal_radian_borel_native_bundle_atlas {ι P E : Type*}
    [TopologicalSpace P] [TopologicalSpace E]
    [AddAction (AddCircle (2 * Real.pi)) P] [ContinuousVAdd (AddCircle (2 * Real.pi)) P]
    [AddAction (AddCircle (2 * Real.pi)) E] [ContinuousVAdd (AddCircle (2 * Real.pi)) E]
    (U : ι → Set (Quotient (AddAction.orbitRel (AddCircle (2 * Real.pi)) P)))
    (C : ∀ i, PrincipalOpenCoordinates (AddCircle (2 * Real.pi)) P (U i))
    (covers : ∀ b, ∃ i, b ∈ U i) :
    let G := AddCircle (2 * Real.pi)
    let Q := Quotient (AddAction.orbitRel G (P × E))
    let B := Quotient (AddAction.orbitRel G P)
    let proj : Q → B := borelProjection G P E
    let F := fun b => {q : Q // proj q = b}
    ∃ H : Bundle.TotalSpace E F ≃ₜ Q,
      (∀ x, H x = x.snd.1 ∧ proj (H x) = x.proj) ∧
      ∃ FB : FiberBundle E F,
        (∀ i, actualBorelFiberTrivialization G P E (C i) ∈ FB.trivializationAtlas') ∧
        (∀ i j, ∀ (b : ↥(U i ∩ U j)) (e : E),
          (actualBorelFiberTrivialization G P E (C i)).coordChange
            (actualBorelFiberTrivialization G P E (C j)) b.1 e =
              -actualPrincipalOverlapPhase G P (C i) (C j)
                inter_subset_left inter_subset_right b +ᵥ e) := by
  let G := AddCircle (2 * Real.pi)
  refine ⟨actualBorelTotalHomeo G P E,?_,actualBorelFiberBundle G P E U C covers,?_,?_⟩
  · intro x
    exact ⟨rfl,actualBorelTotalHomeo_over_base G P E x⟩
  · intro i
    exact ⟨i,rfl⟩
  · intro i j b e
    exact actualBorelFiberTrivialization_coordChange G P E (C i) (C j) b e

#print axioms literal_radian_borel_native_local_trivialization
#print axioms literal_radian_borel_native_bundle_atlas
end CannasHarness.Raw
