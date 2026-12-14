import CannasHarness.HW23ActualStockBorelPullback

set_option autoImplicit false
set_option warningAsError true
open Set Topology Bundle
open scoped Bundle
open scoped CannasHarness.Smooth.HW23ActualStockBorelBundle
open scoped CannasHarness.Smooth.HW23ActualBorelBaseChange

namespace CannasHarness.Raw
open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelOverlap
open CannasHarness.Smooth.HW23ActualStockBorelBundle
open CannasHarness.Smooth.HW23ActualBorelBaseChange
open CannasHarness.Smooth.HW23ActualStockBorelPullback

theorem literal_radian_borel_stock_pullback_atlas {ι P E X : Type*}
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]
    [AddAction (AddCircle (2 * Real.pi)) P] [ContinuousVAdd (AddCircle (2 * Real.pi)) P]
    [AddAction (AddCircle (2 * Real.pi)) E] [ContinuousVAdd (AddCircle (2 * Real.pi)) E]
    (f : C(X,Quotient (AddAction.orbitRel (AddCircle (2 * Real.pi)) P))) (e₀ : E)
    (U : ι → Set (Quotient (AddAction.orbitRel (AddCircle (2 * Real.pi)) P)))
    (c : ∀ i, PrincipalOpenCoordinates (AddCircle (2 * Real.pi)) P (U i))
    (covers : ∀ b, ∃ i, b ∈ U i) :
    let G := AddCircle (2 * Real.pi)
    let B := Quotient (AddAction.orbitRel G P)
    let Q := Quotient (AddAction.orbitRel G (P × E))
    let proj : Q → B := borelProjection G P E
    let F := fun b => {q : Q // proj q = b}
    let F' := ((f : X → B) *ᵖ F)
    let P' := PrincipalPullback G P X f
    let R := AddAction.orbitRel G (P' × E)
    letI : ∀ b : B, Zero (F b) := actualBorelFiberZeros G P E e₀
    let T := fun i => actualStockPulledBorelChart G P E X f (c i)
    ∃ H : Bundle.TotalSpace E F' ≃ₜ Quotient R,
      (∀ z, pulledBorelProjection G P E X f (H z) = z.proj) ∧
      (∀ p : P', ∀ e : E, H.symm (Quotient.mk R (p,e)) =
        ⟨p.1.1,⟨Quotient.mk (AddAction.orbitRel G (P × E)) (p.1.2,e),p.property.symm⟩⟩) ∧
      ∃ atlas : FiberBundle E F',
        atlas.trivializationAtlas' = range T ∧
        (∀ i, (T i).baseSet = (f : X → B) ⁻¹' U i) ∧
        (∀ i, ∀ (p : P') (e : E) (hp : orbitMk G P p.1.2 ∈ U i),
          T i (H.symm (Quotient.mk R (p,e))) =
            (p.1.1,-((c i).coordinates ⟨p.1.2,hp⟩).2 +ᵥ e)) ∧
        (∀ i, ∀ (x : X) (hx : f x ∈ U i) (e : E),
          H ((T i).toOpenPartialHomeomorph.symm (x,e)) =
            Quotient.mk R (actualPulledPrincipalCenter G P X f (c i) x hx,e)) ∧
        (∀ i j, ∀ (x : X) (hx : f x ∈ U i ∩ U j) (e : E),
          (T i).coordChange (T j) x e =
            -actualPrincipalOverlapPhase G P (c i) (c j)
              inter_subset_left inter_subset_right ⟨f x,hx⟩ +ᵥ e) := by
  let G := AddCircle (2 * Real.pi)
  letI : ∀ b : OrbitSpace G P, Zero (ActualBorelFiber G P E b) :=
    actualBorelFiberZeros G P E e₀
  refine ⟨actualStockPullbackQuotientHomeo G P E X f,
    actualStockPullbackQuotientHomeo_over_base G P E X f,
    actualStockPullbackQuotientHomeo_symm_mk G P E X f,
    actualStockPulledBorelBundle G P E X f U c covers,
    actualStockPulledBorelBundle_atlas G P E X f U c covers,?_,?_,?_,?_⟩
  · intro i
    rfl
  · intro i p e hp
    exact actualStockPulledBorelChart_mk G P E X f (c i) p e hp
  · intro i x hx e
    exact actualStockPulledBorelChart_symm_center G P E X f (c i) x hx e
  · intro i j x hx e
    exact actualStockPulledBorelChart_coordChange G P E X f (c i) (c j) hx e

#print axioms literal_radian_borel_stock_pullback_atlas
end CannasHarness.Raw
