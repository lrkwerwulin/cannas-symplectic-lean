import CannasHarness.Chapter28ActualAssociatedMixedOrbitBase
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Function Topology Module
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
open CannasHarness.Chapter28ActualMarkedTorusFactorProjections
open CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter28ActualAssociatedMixedOrbitBase

namespace RawMarkedAssociatedMixed

def actualZeroCorner : StockMixedMomentBase (Fin 2) (Fin 1) :=
  (fun _ => -3,fun _ => ⟨0,by change (0:ℝ)≤0; exact le_rfl⟩)

theorem zero_corner_free_momentum_is_negative :
    (actualMixedMoment (actualMixedMomentSection actualZeroCorner)).1 0=-3 := by
  rw [actualMixedMoment_rightInverse]
  rfl

theorem zero_corner_collapsed_are_zero (i : Fin 2) :
    (actualMixedMomentSection actualZeroCorner).2.2 i=0 := by
  change (Real.sqrt 0:ℂ)=0
  rw [Real.sqrt_zero,Complex.ofReal_zero]

example : actualMixedMoment (actualMixedMomentSection actualZeroCorner)=actualZeroCorner :=
  actualMixedMoment_rightInverse _

example (z w : StockMixedCell (Fin 2) (Fin 1))
    (h : actualMixedMoment z=actualMixedMoment w) :
    ∃ a : StockMixedGroup (Fin 2) (Fin 1),stockMixedAct a z=w :=
  (actualMixedMoment_fiber_iff_orbit _ _).mp h

example (z w : ℂ) (h : ‖z‖^2=‖w‖^2) : ∃ a : Circle,(a:ℂ)*z=w :=
  same_square_norm_exists_actual_circle_phase _ _ h

example (z : StockMixedCell (Fin 2) (Fin 1)) :
    actualMixedMomentOrbitHomeomorph (Quotient.mk (actualMixedOrbitSetoid (Fin 2) (Fin 1)) z)=
      actualMixedMoment z := rfl

example {I J X : Type} [TopologicalSpace X] (H : Subgroup (Fin 3→Circle)) [MulAction H X]
    [ContinuousSMul H X] (F : ((I⊕J)→Circle)≃*(Fin 3→Circle))
    (hF : range (fun z : I→Circle=>F (stockLeftCirclePart z))=(H : Set (Fin 3→Circle)))
    (E : ((I⊕J)→Circle)≃ₜ(Fin 3→Circle)) (hE : ∀ z,E z=F z)
    (S : Setoid ((Fin 3→Circle)×X))
    (hS : ∀ p q,S.r p q↔∃ h:H,p.1=q.1*(h:Fin 3→Circle)∧q.2=h•p.2) :
    ∃ e : Quotient S≃ₜ((J→Circle)×X),∀ p,e (Quotient.mk S p)=rawStockAssociatedProduct H F hF p :=
  stockAssociatedHomeomorphism_existing_relation H F hF E hE S hS

end RawMarkedAssociatedMixed

#print axioms CannasHarness.Chapter28ActualAssociatedMixedOrbitBase.stockAssociatedAmbientAct
#print axioms CannasHarness.Chapter28ActualAssociatedMixedOrbitBase.stockAssociatedAmbientAct_projection
#print axioms CannasHarness.Chapter28ActualAssociatedMixedOrbitBase.stockAssociatedForward_equivariant
#print axioms CannasHarness.Chapter28ActualAssociatedMixedOrbitBase.stockAmbientMixedFactor_surjective
#print axioms CannasHarness.Chapter28ActualAssociatedMixedOrbitBase.stockAssociatedMixedForward_equivariant
#print axioms CannasHarness.Chapter28ActualAssociatedMixedOrbitBase.stockAssociatedMixedMoment
#print axioms CannasHarness.Chapter28ActualAssociatedMixedOrbitBase.stockAssociatedMixedMoment_fiber_iff
#print axioms CannasHarness.Chapter28ActualAssociatedMixedOrbitBase.stockAssociatedMixedMoment_continuous
#print axioms CannasHarness.Chapter28ActualAssociatedMixedOrbitBase.stockAssociatedMixedMomentOrbitHomeomorph
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.stockMarkedAssociatedSetoid
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.StockMarkedAssociated
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.stockAssociatedProjection
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.rawStockAssociatedProduct
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.rawStockAssociatedProduct_equal_of_rel
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.rawStockAssociatedProduct_ambient_action
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.stockAssociatedProductForward
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.stockAssociatedProductBackward
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.stockAssociatedProduct_leftInverse
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.stockAssociatedProduct_rightInverse
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.stockAssociatedProductHomeomorph
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.stockAssociatedHomeomorphism_existing_relation
#print axioms CannasHarness.Chapter28ActualMarkedAssociatedProductHomeomorph.exists_original_marked_associated_product
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockLeftFactor
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockRightFactor
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockRightInclude
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockLeftCirclePart_mul
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockRightFactor_mul
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockLeftFactor_mul
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockRightFactor_subgroup
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockLeftFactor_subgroup
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockRightFactor_rightInclude
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockLeftFactor_rightInclude
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockRightInclude_mul_leftFactor
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockMarkedFactor_backward_continuous
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockMarkedFactor_forward_continuous
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockRightFactor_continuous
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockLeftFactor_continuous
#print axioms CannasHarness.Chapter28ActualMarkedTorusFactorProjections.stockRightInclude_continuous
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.StockMixedCell
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.StockMixedMomentBase
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.StockMixedGroup
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.stockMixedAct
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.stockMixedAction
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.actualMixedMoment
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.actualMixedMomentSection
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.actualMixedMoment_continuous
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.actualMixedMomentSection_continuous
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.actualMixedMoment_rightInverse
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.actualMixedMoment_invariant
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.same_square_norm_exists_actual_circle_phase
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.actualMixedMoment_fiber_iff_orbit
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.actualMixedOrbitSetoid
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.actualMixedOrbitSetoid_iff
#print axioms CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates.actualMixedMomentOrbitHomeomorph
#print axioms RawMarkedAssociatedMixed.zero_corner_free_momentum_is_negative
#print axioms RawMarkedAssociatedMixed.zero_corner_collapsed_are_zero
