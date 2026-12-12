import CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace CannasHarness.Chapter28ActualAssociatedMixedOrbitBase
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
open CannasHarness.Chapter28ActualMarkedTorusFactorProjections
open CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
variable {n : ℕ} {I J X : Type}
variable (H : Subgroup (Fin n→Circle)) [MulAction H X]

/-- Genuine ambient left action on the exact original balanced quotient:
it is defined on raw representatives and descends by the same relation. -/
def stockAssociatedAmbientAct (a : Fin n→Circle) (q : StockMarkedAssociated (X:=X) H) :
    StockMarkedAssociated (X:=X) H :=
  Quotient.map (fun p : (Fin n→Circle)×X => (a*p.1,p.2))
    (by
      intro p q h
      obtain ⟨k,hk,hx⟩ := h
      refine ⟨k,?_,hx⟩
      change a*p.1=(a*q.1)*(k:Fin n→Circle)
      rw [hk,mul_assoc]) q

theorem stockAssociatedAmbientAct_projection (a g : Fin n→Circle) (x : X) :
    stockAssociatedAmbientAct H a (stockAssociatedProjection H (g,x))=
      stockAssociatedProjection H (a*g,x) := rfl

variable (F : ((I⊕J)→Circle)≃*(Fin n→Circle))
variable (hF : range (fun z : I→Circle=>F (stockLeftCirclePart z))=(H : Set (Fin n→Circle)))

theorem stockAssociatedForward_equivariant (a : Fin n→Circle) (q : StockMarkedAssociated (X:=X) H) :
    stockAssociatedProductForward H F hF (stockAssociatedAmbientAct H a q)=
      (stockRightFactor F a*(stockAssociatedProductForward H F hF q).1,
        stockLeftFactor H F hF a • (stockAssociatedProductForward H F hF q).2) := by
  induction q using Quotient.inductionOn with
  | h x => exact rawStockAssociatedProduct_ambient_action H F hF a x.1 x.2

section Coordinates

variable (χ : H≃*(I→Circle))

/-- This is an actual surjective map of the old ambient group onto BOTH
mixed circle coordinate blocks, using the actual complementary
inclusion and the original H-equivariance data. -/
theorem stockAmbientMixedFactor_surjective :
    Surjective (fun g : Fin n→Circle => (stockRightFactor F g,χ (stockLeftFactor H F hF g))) := by
  intro u
  let h := χ.symm u.2
  refine ⟨stockRightInclude F u.1*(h:Fin n→Circle),Prod.ext ?_ ?_⟩
  · change stockRightFactor F (stockRightInclude F u.1*(h:Fin n→Circle))=u.1
    rw [stockRightFactor_mul,stockRightFactor_rightInclude,stockRightFactor_subgroup H F hF h,mul_one]
  · change χ (stockLeftFactor H F hF (stockRightInclude F u.1*(h:Fin n→Circle)))=u.2
    rw [stockLeftFactor_mul,stockLeftFactor_rightInclude,stockLeftFactor_subgroup,one_mul]
    exact χ.apply_symm_apply _

variable [MulAction H ((J→ℝ)×(I→ℂ))]
variable (hχ : ∀ (h : H) (p : (J→ℝ)×(I→ℂ)), h • p=(p.1,fun i=>(χ h i:ℂ)*p.2 i))

include hχ in
theorem stockAssociatedMixedForward_equivariant
    (a : Fin n→Circle) (q : StockMarkedAssociated (X:=((J→ℝ)×(I→ℂ))) H) :
    stockAssociatedProductForward H F hF (stockAssociatedAmbientAct H a q)=
      stockMixedAct (stockRightFactor F a,χ (stockLeftFactor H F hF a))
        (stockAssociatedProductForward H F hF q) := by
  rw [stockAssociatedForward_equivariant H F hF]
  unfold stockMixedAct
  rw [hχ]

def stockAssociatedMixedMoment (q : StockMarkedAssociated (X:=((J→ℝ)×(I→ℂ))) H) :
    StockMixedMomentBase I J := actualMixedMoment (stockAssociatedProductForward H F hF q)

include hχ in
/-- For the actual standard rotation slice model the genuine
associated-space moment fibers are actual ambient torus orbits.
The original H-action must already have the stated coordinate form;
this does not assume or assert a nonlinear symplectic normal form. -/
theorem stockAssociatedMixedMoment_fiber_iff
    (q q' : StockMarkedAssociated (X:=((J→ℝ)×(I→ℂ))) H) :
    stockAssociatedMixedMoment H F hF q=stockAssociatedMixedMoment H F hF q' ↔
      ∃ a : Fin n→Circle,stockAssociatedAmbientAct H a q=q' := by
  constructor
  · intro he
    obtain ⟨u,hu⟩ := (actualMixedMoment_fiber_iff_orbit _ _).mp he
    obtain ⟨a,ha⟩ := stockAmbientMixedFactor_surjective H F hF χ u
    refine ⟨a,?_⟩
    apply (stockAssociatedProduct_leftInverse H F hF).injective
    rw [stockAssociatedMixedForward_equivariant H F hF χ hχ]
    change (stockRightFactor F a,χ (stockLeftFactor H F hF a))=u at ha
    rw [ha]
    exact hu
  · rintro ⟨a,rfl⟩
    change actualMixedMoment (stockAssociatedProductForward H F hF q)=
      actualMixedMoment (stockAssociatedProductForward H F hF (stockAssociatedAmbientAct H a q))
    rw [stockAssociatedMixedForward_equivariant H F hF χ hχ,actualMixedMoment_invariant]

variable [ContinuousSMul H ((J→ℝ)×(I→ℂ))]
variable (E : ((I⊕J)→Circle)≃ₜ(Fin n→Circle)) (hE : ∀ z,E z=F z)

include hE in
theorem stockAssociatedMixedMoment_continuous : Continuous (stockAssociatedMixedMoment H F hF) :=
  actualMixedMoment_continuous.comp (stockAssociatedProductHomeomorph H F hF E hE).continuous

include hE in
/-- The quotient of the associated mixed model by the genuine ambient
orbits has the actual moment topology. The lifted section is the
continuous square-root section followed by the actual inverse
complement map. -/
def stockAssociatedMixedMomentOrbitHomeomorph :
    Quotient (Setoid.ker (stockAssociatedMixedMoment H F hF)) ≃ₜ StockMixedMomentBase I J where
  toFun := Quotient.lift (stockAssociatedMixedMoment H F hF) (fun _ _ h=>h)
  invFun := fun m => Quotient.mk _ (stockAssociatedProductBackward H F (actualMixedMomentSection m))
  left_inv := by
    intro p
    induction p using Quotient.inductionOn with
    | h q =>
      apply Quotient.sound
      change actualMixedMoment (stockAssociatedProductForward H F hF
        (stockAssociatedProductBackward H F (actualMixedMomentSection (stockAssociatedMixedMoment H F hF q))))=
        stockAssociatedMixedMoment H F hF q
      rw [stockAssociatedProduct_rightInverse,actualMixedMoment_rightInverse]
  right_inv := by
    intro q
    change actualMixedMoment (stockAssociatedProductForward H F hF
      (stockAssociatedProductBackward H F (actualMixedMomentSection q)))=q
    rw [stockAssociatedProduct_rightInverse,actualMixedMoment_rightInverse]
  continuous_toFun := (stockAssociatedMixedMoment_continuous H F hF E hE).quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp
    ((stockAssociatedProductHomeomorph H F hF E hE).symm.continuous.comp actualMixedMomentSection_continuous)

end Coordinates
end CannasHarness.Chapter28ActualAssociatedMixedOrbitBase
