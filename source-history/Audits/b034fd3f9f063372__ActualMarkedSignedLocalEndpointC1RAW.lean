import CannasHarness.Chapter30MarkedActualSignedEndpointC1

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 490000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Manifold Topology

private def affineClockForce (z : ℝ × ℝ) : ℝ := ((1+z.2)/64)*z.1

private theorem affineClockForce_smooth : ContDiff ℝ ∞ affineClockForce := by
  unfold affineClockForce
  fun_prop

private theorem affineClockForce_spatial (x t : ℝ) :
    markedSpatialVariation affineClockForce (x,t) = ContinuousLinearMap.toSpanSingleton ℝ ((1+t)/64) := by
  have ha := marked_spatial_variation_is_actual isOpen_univ affineClockForce_smooth.contDiffOn
    (show (x,t) ∈ (univ : Set (ℝ × ℝ)) from mem_univ _)
  have hb : HasDerivAt (fun y => affineClockForce (y,t)) ((1+t)/64) x := by
    have hc := ((hasDerivAt_id x).const_mul ((1+t)/64))
    simpa only [affineClockForce,id_eq,mul_one] using hc
  exact ha.fderiv.symm.trans hb.hasFDerivAt.fderiv

-- Genuinely depends on the clock in the spatial derivative.
-- Reflection uses 1−t and changes sign, not just either operation.
example : markedSpatialVariation (markedReverseClockField affineClockForce) (1/3,3/4) 1 =
    -(5/256:ℝ) := by
  have hZ : ((1/3:ℝ), (3/4:ℝ)) ∈ markedReverseClockDomain (univ : Set (ℝ × ℝ)) :=
    mem_univ _
  rw [marked_reverse_spatial_variation_at isOpen_univ affineClockForce_smooth.contDiffOn hZ,
    affineClockForce_spatial,neg_apply,ContinuousLinearMap.toSpanSingleton_apply]
  norm_num

private abbrev P := ℝ × ℝ
private abbrev Cov := P →L[ℝ] ℝ
private abbrev Two := P [⋀^Fin 2]→L[ℝ] ℝ
private abbrev T := (Unit →* ℝ ≃L[ℝ] ℝ)
private def unitR : T := 1
private theorem unitR_cont : Continuous (fun q : Unit × ℝ => unitR q.1 q.2) :=
  continuous_snd
local notation "Id" => (ContinuousLinearMap.id ℝ P)

-- The actual original signed inverse is the reverse endpoint on
-- the same native open quotient-free subtype. At an off-mark point
-- the forward/back variational operators are true ambient inverses.
example {O : Set P} {B δ : P → Two} {α : P → Cov}
    (h : MarkedActualMoserPencilData unitR unitR O B δ α) {x : ℝ}
    (hx : (x,(0:ℝ)) ∈ O) :
    let F := markedRelativeMoserVector B δ α
    let Fb := markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α)
    ∃ e : OpenPartialHomeomorph P P,
      ∃ φ : Diffeomorph 𝓘(ℝ,P) 𝓘(ℝ,P) (markedEndpointSourceOpens e) (markedEndpointTargetOpens e) 1,
      ∃ p : markedEndpointSourceOpens e, (p : P).2 ≠ 0 ∧
        ((φ p : markedEndpointTargetOpens e) : P) = markedPicardTimeOne F p ∧
        ((φ.symm (φ p) : markedEndpointSourceOpens e) : P) = markedPicardTimeOne Fb (e p) ∧
        (markedSelectedVariationalOperator Fb (e p) 1).comp
          (markedSelectedVariationalOperator F p 1) = Id ∧
        (markedSelectedVariationalOperator F p 1).comp
          (markedSelectedVariationalOperator Fb (e p) 1) = Id := by
  have hFix (g : Unit) : unitR g x = x := rfl
  obtain ⟨_,_,_,_,_,e,H⟩ :=
    exists_actual_marked_signed_time_one_native_C1_diffeomorph unitR unitR unitR_cont unitR_cont
      h hx hFix
  obtain ⟨φ,hF,hB⟩ := H.nativeOpenDiffeomorph
  obtain ⟨ε,hε,hSmall⟩ := Metric.isOpen_iff.1 e.open_source (x,(0:ℝ)) H.matching.centerSource
  let q : P := (x,ε/2)
  have hq : q ∈ Metric.ball (x,(0:ℝ)) ε := by
    rw [Metric.mem_ball]
    change dist (x,ε/2) (x,(0:ℝ)) < ε
    rw [dist_prod_same_left,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  let p : markedEndpointSourceOpens e := ⟨q,hSmall hq⟩
  have hInv := H.pairedInverseDerivative q (hSmall hq)
  refine ⟨e,φ,p,(half_pos hε).ne',?_,?_,hInv.1,hInv.2⟩
  · rw [hF p,H.matching.forward_eq]
  · rw [hB (φ p),hF p,H.matching.reverse_eq]

-- A wholly different marked point in the same actual entry is
-- fixed by BOTH endpoint maps, with literal identity first jets.
example {O : Set P} {B δ : P → Two} {α : P → Cov}
    (h : MarkedActualMoserPencilData unitR unitR O B δ α) {x : ℝ}
    (hx : (x,(0:ℝ)) ∈ O) :
    ∃ e : OpenPartialHomeomorph P P, ∃ y : ℝ, y ≠ x ∧
      (y,(0:ℝ)) ∈ e.source ∧ (y,(0:ℝ)) ∈ e.target ∧
      e (y,0) = (y,0) ∧ e.symm (y,0) = (y,0) ∧
      HasFDerivAt e Id (y,0) ∧ HasFDerivAt e.symm Id (y,0) := by
  have hFix (g : Unit) : unitR g x = x := rfl
  obtain ⟨_,_,_,_,_,e,H⟩ :=
    exists_actual_marked_signed_time_one_native_C1_diffeomorph unitR unitR unitR_cont unitR_cont
      h hx hFix
  obtain ⟨ε,hε,hSmall⟩ := Metric.isOpen_iff.1 e.open_source (x,(0:ℝ)) H.matching.centerSource
  let y := x+ε/2
  have hy : (y,(0:ℝ)) ∈ Metric.ball (x,(0:ℝ)) ε := by
    rw [Metric.mem_ball,dist_prod_same_right,Real.dist_eq]
    change |x+ε/2-x| < ε
    have hEq : x+ε/2-x = ε/2 := by ring
    rw [hEq,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hS := hSmall hy
  rw [H.matching.source_eq] at hS
  refine ⟨e,y,?_,H.markedInEntry y hS.1⟩
  dsimp only [y]
  linarith only [hε]

#print axioms marked_reverse_spatial_field_smooth
#print axioms marked_reverse_spatial_variation_at
#print axioms MarkedSpatialSmallWindow.reflected_clock
#print axioms marked_actual_reflected_spatial_window
#print axioms MarkedSelectedJointC1.time_one_contDiffOn
#print axioms markedEndpointNativeC1Diffeomorph
#print axioms marked_endpoint_inverse_derivative_at
#print axioms MarkedSpatialSmallWindow.selected_fixed_of_zero_field
#print axioms MarkedSpatialSmallWindow.fixed_time_one_first_jet
#print axioms exists_actual_marked_signed_time_one_native_C1_diffeomorph
end Cannas.ActualCoisotropicAffine
