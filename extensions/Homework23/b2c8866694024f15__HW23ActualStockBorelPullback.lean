import CannasHarness.HW23ActualStockBorelBundle
import CannasHarness.HW23ActualBorelBaseChange
import Mathlib.Topology.FiberBundle.Constructions

/-! Transport the actual Borel quotient through Mathlib's stock pullback
topology. The ambient and pulled-back fibers are literal inverse images. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Topology Function Bundle
open scoped Bundle
open scoped CannasHarness.Smooth.HW23ActualStockBorelBundle
open scoped CannasHarness.Smooth.HW23ActualBorelBaseChange

namespace CannasHarness.Smooth.HW23ActualStockBorelPullback

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelOverlap
open CannasHarness.Smooth.HW23ActualStockBorelBundle

variable (G P E X : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace X]

/-- Mathlib needs a fallback value in every fiber outside its chart. A
single point of the model fiber supplies these points, without positing
that they make up a continuous section. -/
@[implicit_reducible]
def actualBorelFiberZeros (e₀ : E) (b : OrbitSpace G P) : Zero (ActualBorelFiber G P E b) :=
  let h : ∃ p : P, orbitMk G P p = b := Quot.mk_surjective b
  ⟨⟨borelMk G P E (Classical.choose h,e₀),Classical.choose_spec h⟩⟩

variable (f : C(X,OrbitSpace G P))

abbrev StockBorelPullbackFiber :=
  Bundle.Pullback (f : X → OrbitSpace G P) (ActualBorelFiber G P E)

abbrev StockBorelPullbackTotal := Bundle.TotalSpace E (StockBorelPullbackFiber G P E X f)

variable [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]
  [∀ b : OrbitSpace G P, Zero (ActualBorelFiber G P E b)]

variable {U V : Set (OrbitSpace G P)} (C : PrincipalOpenCoordinates G P U)
  (D : PrincipalOpenCoordinates G P V)

/-- This is Mathlib's genuine pullback chart, not a new atlas component
defined from the quotient point formulas. -/
def actualStockPulledBorelChart :
    Trivialization E (@Bundle.TotalSpace.proj X E (StockBorelPullbackFiber G P E X f)) :=
  (actualBorelFiberTrivialization G P E C).pullback f

theorem actualStockPulledBorelChart_baseSet :
    (actualStockPulledBorelChart G P E X f C).baseSet = (f : X → OrbitSpace G P) ⁻¹' U :=
  rfl

theorem actualStockPulledBorelChart_coordChange {x : X} (hx : f x ∈ U ∩ V) (e : E) :
    (actualStockPulledBorelChart G P E X f C).coordChange
      (actualStockPulledBorelChart G P E X f D) x e =
        -actualPrincipalOverlapPhase G P C D inter_subset_left inter_subset_right ⟨f x,hx⟩ +ᵥ e := by
  let T := actualBorelFiberTrivialization G P E C
  change ((actualBorelFiberTrivialization G P E D)
    (Bundle.TotalSpace.mk (f x) (T.symm (f x) e))).2 = _
  rw [T.mk_symm hx.1]
  exact actualBorelFiberTrivialization_coordChange G P E C D ⟨f x,hx⟩ e

variable {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i)) (covers : ∀ b, ∃ i, b ∈ opens i)

/-- The stock pullback of the entire already verified actual bundle. -/
@[implicit_reducible]
def actualStockPulledBorelBundle : FiberBundle E (StockBorelPullbackFiber G P E X f) := by
  letI := actualBorelFiberBundle G P E opens charts covers
  exact FiberBundle.pullback f

theorem actualStockPulledBorelBundle_atlas :
    (actualStockPulledBorelBundle G P E X f opens charts covers).trivializationAtlas' =
      range (fun i => actualStockPulledBorelChart G P E X f (charts i)) := by
  letI := actualBorelFiberBundle G P E opens charts covers
  ext q
  constructor
  · intro hq
    change ∃ T : Trivialization E (@Bundle.TotalSpace.proj _ E (ActualBorelFiber G P E)),
      ∃ _ : MemTrivializationAtlas T, q = T.pullback f at hq
    obtain ⟨T,hT,hq⟩ := hq
    obtain ⟨i,hi⟩ := hT.out
    exact ⟨i,by rw [hq,← hi]; rfl⟩
  · rintro ⟨i,rfl⟩
    change ∃ T : Trivialization E (@Bundle.TotalSpace.proj _ E (ActualBorelFiber G P E)),
      ∃ _ : MemTrivializationAtlas T, _ = T.pullback f
    exact ⟨actualBorelFiberTrivialization G P E (charts i),⟨⟨i,rfl⟩⟩,rfl⟩

#print axioms actualStockPulledBorelChart_coordChange
#print axioms actualStockPulledBorelBundle
#print axioms actualStockPulledBorelBundle_atlas

section LiteralTransport
open CannasHarness.Smooth.HW23ActualBorelBaseChange

/-- The underlying pair is the new base point and the very same actual
Borel quotient point in its fiber; the inverse remembers the fiber proof. -/
def actualStockPullbackLiteralEquiv :
    StockBorelPullbackTotal G P E X f ≃ ActualBorelPullback G P E X f where
  toFun z := ⟨(z.proj,z.snd.1),z.snd.property.symm⟩
  invFun z := ⟨z.1.1,⟨z.1.2,z.property.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Mathlib's actual inducing pullback topology agrees with the subspace
fiber-product topology, by the exact original reassembly homeomorphism. -/
def actualStockPullbackLiteralHomeo :
    StockBorelPullbackTotal G P E X f ≃ₜ ActualBorelPullback G P E X f :=
  (actualStockPullbackLiteralEquiv G P E X f).toHomeomorphOfIsInducing (by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact ((Homeomorph.refl X).prodCongr
      (actualBorelTotalHomeo G P E)).isInducing.comp
      (inducing_pullbackTotalSpaceEmbedding E (ActualBorelFiber G P E)
        (f : X → OrbitSpace G P)))

/-- Transport Mathlib's stock pullback bundle total to the actual orbit
quotient, not to an auxiliary model. -/
def actualStockPullbackQuotientHomeo :
    StockBorelPullbackTotal G P E X f ≃ₜ PullbackDiagonalQuotient G P E X f :=
  (actualStockPullbackLiteralHomeo G P E X f).trans
    (actualBorelBaseChangeHomeo G P E X f).symm

omit [IsTopologicalAddGroup G] [(b : OrbitSpace G P) → Zero (ActualBorelFiber G P E b)] in
theorem actualStockPullbackQuotientHomeo_over_base (z : StockBorelPullbackTotal G P E X f) :
    pulledBorelProjection G P E X f (actualStockPullbackQuotientHomeo G P E X f z) = z.proj := by
  let H := actualBorelBaseChangeHomeo G P E X f
  let J := actualStockPullbackLiteralHomeo G P E X f
  change pulledBorelProjection G P E X f (H.symm (J z)) = z.proj
  rw [← actualBorelBaseChangeHomeo_over_base G P E X f, H.apply_symm_apply]
  rfl

omit [IsTopologicalAddGroup G] [(b : OrbitSpace G P) → Zero (ActualBorelFiber G P E b)] in
theorem actualStockPullbackQuotientHomeo_symm_mk
    (p : PrincipalPullback G P X f) (e : E) :
    (actualStockPullbackQuotientHomeo G P E X f).symm
      (Quotient.mk (AddAction.orbitRel G (PrincipalPullback G P X f × E)) (p,e)) =
        ⟨p.1.1,⟨borelMk G P E (p.1.2,e),p.property.symm⟩⟩ := by
  let H := actualBorelBaseChangeHomeo G P E X f
  let J := actualStockPullbackLiteralHomeo G P E X f
  let q := Quotient.mk (AddAction.orbitRel G (PrincipalPullback G P X f × E)) (p,e)
  let z : StockBorelPullbackTotal G P E X f := ⟨p.1.1,⟨borelMk G P E (p.1.2,e),p.property.symm⟩⟩
  change J.symm (H q) = z
  have h : H q = J z := Subtype.ext (actualBorelBaseChangeHomeo_mk G P E X f p e)
  rw [h,J.symm_apply_apply]

/-- The normalized phase of the original principal point is retained in
the stock pullback chart on the actual pulled-back orbit representative. -/
theorem actualStockPulledBorelChart_mk (p : PrincipalPullback G P X f) (e : E)
    (hp : orbitMk G P p.1.2 ∈ U) :
    actualStockPulledBorelChart G P E X f C
      ((actualStockPullbackQuotientHomeo G P E X f).symm
        (Quotient.mk (AddAction.orbitRel G (PrincipalPullback G P X f × E)) (p,e))) =
          (p.1.1,-(C.coordinates ⟨p.1.2,hp⟩).2 +ᵥ e) := by
  rw [actualStockPullbackQuotientHomeo_symm_mk]
  change (p.1.1,(actualBorelTrivialization G P E C (borelMk G P E (p.1.2,e))).2) = _
  rw [actualBorelTrivialization_apply G P E C (borelMk G P E (p.1.2,e)) hp]
  change (p.1.1,(actualLocalBorelHomeo G P E C
    (restrictedBorelMk G P E U ⟨(p.1.2,e),hp⟩)).2) = _
  rw [actualLocalBorelHomeo_mk G P E C ⟨p.1.2,hp⟩ e]

/-- Zero principal phase at the point `f(x)`, lying in the very same
pulled-back principal space. -/
def actualPulledPrincipalCenter (x : X) (hx : f x ∈ U) : PrincipalPullback G P X f :=
  let b : U := ⟨f x,hx⟩
  ⟨(x,(commonPrincipalCenter G P C Subset.rfl b).1),
    (commonPrincipalCenter_over_base G P C Subset.rfl b).symm⟩

/-- The inverse stock chart, carried to the literal quotient, returns
exactly the normalized zero-phase representative. -/
theorem actualStockPulledBorelChart_symm_center (x : X) (hx : f x ∈ U) (e : E) :
    actualStockPullbackQuotientHomeo G P E X f
      ((actualStockPulledBorelChart G P E X f C).toOpenPartialHomeomorph.symm (x,e)) =
        Quotient.mk (AddAction.orbitRel G (PrincipalPullback G P X f × E))
          (actualPulledPrincipalCenter G P X f C x hx,e) := by
  apply (actualStockPullbackQuotientHomeo G P E X f).symm.injective
  rw [Homeomorph.symm_apply_apply,actualStockPullbackQuotientHomeo_symm_mk]
  apply (actualStockPullbackLiteralHomeo G P E X f).injective
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · let T := actualBorelFiberTrivialization G P E C
    let J := actualBorelTotalHomeo G P E
    change (T.symm (f x) e).1 =
      borelMk G P E ((C.coordinates.symm (⟨f x,hx⟩,0)).1,e)
    calc
      (T.symm (f x) e).1 = J (T.toOpenPartialHomeomorph.symm (f x,e)) :=
        congrArg J (T.mk_symm hx e)
      _ = borelMk G P E ((C.coordinates.symm (⟨f x,hx⟩,0)).1,e) := by
        change J (J.symm ((actualBorelTrivialization G P E C).toOpenPartialHomeomorph.symm
          (f x,e))) = _
        rw [J.apply_symm_apply]
        exact actualBorelTrivialization_inv G P E C ⟨f x,hx⟩ e

#print axioms actualStockPullbackLiteralHomeo
#print axioms actualStockPullbackQuotientHomeo
#print axioms actualStockPullbackQuotientHomeo_over_base
#print axioms actualStockPulledBorelChart_mk
#print axioms actualStockPulledBorelChart_symm_center

end LiteralTransport

end CannasHarness.Smooth.HW23ActualStockBorelPullback
