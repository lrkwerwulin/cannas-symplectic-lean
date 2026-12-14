import CannasHarness.Chapter17ActualTopExteriorShuffle

/-! The true pointwise integrand of the book's Hodge pairing,
without integrating or invoking an adjoint. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

noncomputable section
open scoped BigOperators Matrix

namespace CannasHarness.Ch17HodgeStar
open Ch17ScalarHodge

variable {d k l : ℕ}

/-- The scalar metric pairing of true alternating covectors. -/
def actualHodgePointwisePairing (α β : CoordAlt d k) : ℝ :=
  ∑ s : CoordSubset d k, α (orderedCoordFrame s) * β (orderedCoordFrame s)

theorem actualTopWedge_star_is_pairing_volume (h : k+l=d) (α β : CoordAlt d k) :
    actualTopWedge h α (coordinateHodgeStar h β) =
      actualHodgePointwisePairing α β • allDegreeDet d := by
  rw [actualTopWedge,topWedgeCoefficient,actualHodgePointwisePairing]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [coordinateHodgeStar_complement_readout]
  rcases orderedComplementOrientation_unit h s with hs|hs <;> rw [hs] <;> ring

theorem actualHodgePointwisePairing_symm (α β : CoordAlt d k) :
    actualHodgePointwisePairing α β = actualHodgePointwisePairing β α := by
  unfold actualHodgePointwisePairing
  apply Finset.sum_congr rfl
  intro s _
  exact mul_comm _ _

theorem actualHodgePointwisePairing_nonneg (α : CoordAlt d k) :
    0 ≤ actualHodgePointwisePairing α α :=
  Finset.sum_nonneg fun s _ => mul_self_nonneg (α (orderedCoordFrame s))

theorem actualHodgePointwisePairing_eq_zero_iff (α : CoordAlt d k) :
    actualHodgePointwisePairing α α = 0 ↔ α = 0 := by
  constructor
  · intro hz
    apply coordinateAlt_ext_ordered_frame
    intro s
    have h := (Finset.sum_mul_self_eq_zero_iff Finset.univ
      (fun t : CoordSubset d k => α (orderedCoordFrame t))).mp hz s (Finset.mem_univ s)
    exact h
  · rintro rfl
    simp [actualHodgePointwisePairing]

theorem actualHodgePointwisePairing_pos (α : CoordAlt d k) (hα : α ≠ 0) :
    0 < actualHodgePointwisePairing α α :=
  lt_of_le_of_ne (actualHodgePointwisePairing_nonneg α)
    (fun hz => hα ((actualHodgePointwisePairing_eq_zero_iff α).mp hz.symm))

theorem actualHodgePointwisePairing_on_positive_frame (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A*Aᵀ=1) (hp : 0<A.det) (h : k+l=d) (α β : CoordAlt d k) :
    actualHodgePointwisePairing (hodgeRowPull A k α) (hodgeRowPull A k β) =
      actualHodgePointwisePairing α β := by
  have hdet := positive_orthogonal_det_one A hA hp
  have he := hodgeRowPull_topWedge A h α (coordinateHodgeStar h β)
  rw [hodgeRowPull_commutes_star A hA hdet h β,actualTopWedge_star_is_pairing_volume,
    actualTopWedge_star_is_pairing_volume] at he
  have hv := congrArg (fun η : CoordAlt d d => η euclideanAxis) he
  change hodgeRowPull A d (actualHodgePointwisePairing α β • allDegreeDet d) euclideanAxis =
    (actualHodgePointwisePairing (hodgeRowPull A k α) (hodgeRowPull A k β) • allDegreeDet d) euclideanAxis
    at hv
  rw [hodgeRowPull_eval,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,
    hodgeRowAction_preserves_volume A hdet,allDegreeDet_euclidean_axes,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hv
  exact hv.symm

#print axioms actualTopWedge_star_is_pairing_volume
#print axioms actualHodgePointwisePairing_symm
#print axioms actualHodgePointwisePairing_nonneg
#print axioms actualHodgePointwisePairing_eq_zero_iff
#print axioms actualHodgePointwisePairing_pos
#print axioms actualHodgePointwisePairing_on_positive_frame
end CannasHarness.Ch17HodgeStar
