import CannasHarness.Chapter19ActualOscillatorBoundaryPaths
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Apply the literal §4.1 second-momentum reflection to the actual
fixed-position oscillator in §§18.4, 19.3–4. The signed generator is
not defined as an action integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Chapter19ActualOscillatorShootingGenerator
open CannasHarness.Chapter18ActualOscillatorFlow
open CannasHarness.Chapter19ActualOscillatorPositionShooting
open CannasHarness.Chapter19ActualOscillatorBoundaryPaths

abbrev PositionPair := ℝ × ℝ
abbrev PositionCovector := PositionPair →L[ℝ] ℝ

def signedEndpointCovector (p P : ℝ) : PositionCovector :=
  p • ContinuousLinearMap.fst ℝ ℝ ℝ - P • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem signedEndpointCovector_apply (p P : ℝ) (v : PositionPair) :
    signedEndpointCovector p P v = p*v.1 - P*v.2 := by
  simp [signedEndpointCovector, smul_eq_mul]

def outgoingMomentum (m k T q y : ℝ) : ℝ :=
  springScale m k * (y*Real.cos (frequency m k*T)-q) / Real.sin (frequency m k*T)

def twistedShootingGenerator (m k T : ℝ) (Q : PositionPair) : ℝ :=
  (springScale m k/(2*Real.sin (frequency m k*T))) *
    (2*Q.1*Q.2 - Real.cos (frequency m k*T)*(Q.1^2+Q.2^2))

theorem shootingGenerator_contDiff (m k T : ℝ) :
    ContDiff ℝ ∞ (twistedShootingGenerator m k T) := by
  have hq : ContDiff ℝ ∞ (Prod.fst : PositionPair → ℝ) := contDiff_fst
  have hy : ContDiff ℝ ∞ (Prod.snd : PositionPair → ℝ) := contDiff_snd
  unfold twistedShootingGenerator
  exact contDiff_const.mul (((contDiff_const.mul hq).mul hy).sub
    (contDiff_const.mul ((hq.pow 2).add (hy.pow 2))))

theorem shootingGenerator_hasFDerivAt {m k T : ℝ}
    (hs : Real.sin (frequency m k*T) ≠ 0) (Q : PositionPair) :
    HasFDerivAt (twistedShootingGenerator m k T)
      (signedEndpointCovector (shootingMomentum m k T Q.1 Q.2)
        (outgoingMomentum m k T Q.1 Q.2)) Q := by
  let c := Real.cos (frequency m k*T)
  let s := Real.sin (frequency m k*T)
  let b := springScale m k
  have hq := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := Q)
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := Q)
  have h := (((hq.const_mul (2:ℝ)).mul hy).sub
    (((hq.pow 2).add (hy.pow 2)).const_mul c)).const_mul (b/(2*s))
  change HasFDerivAt (twistedShootingGenerator m k T) _ Q at h
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  norm_num [signedEndpointCovector,shootingMomentum,outgoingMomentum,c,s,b,smul_eq_mul,nsmul_eq_mul]
  field_simp [hs]
  ring

theorem shootingGenerator_mixed_derivative {m k T : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hs : Real.sin (frequency m k*T) ≠ 0) (q y : ℝ) :
    HasDerivAt (fun w : ℝ => fderiv ℝ (twistedShootingGenerator m k T) (q,w) (1,0))
      (springScale m k / Real.sin (frequency m k*T)) y ∧
      springScale m k / Real.sin (frequency m k*T) ≠ 0 := by
  have hf : (fun w : ℝ => fderiv ℝ (twistedShootingGenerator m k T) (q,w) (1,0)) =
      shootingMomentum m k T q := by
    funext w
    rw [(shootingGenerator_hasFDerivAt hs ((q,w) : PositionPair)).fderiv,
      signedEndpointCovector_apply]
    simp
  refine ⟨?_,div_ne_zero (springScale_pos hm hk).ne' hs⟩
  rw [hf]
  change HasDerivAt (fun w : ℝ => springScale m k *
    (w-q*Real.cos (frequency m k*T)) / Real.sin (frequency m k*T)) _ y
  simpa only [id_eq,mul_one] using (((hasDerivAt_id y).sub_const
    (q*Real.cos (frequency m k*T))).const_mul (springScale m k)).div_const
      (Real.sin (frequency m k*T))

theorem shooting_actual_outgoing {m k T : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hs : Real.sin (frequency m k*T) ≠ 0) (q y : ℝ) :
    flow m k T (q,shootingMomentum m k T q y) = (y,outgoingMomentum m k T q y) := by
  apply Prod.ext
  · exact (terminalPosition_eq_iff_momentum hm hk hs).2 rfl
  · rw [actual_flow_qp_formula hm hk]
    let c := Real.cos (frequency m k*T)
    let s := Real.sin (frequency m k*T)
    let b := springScale m k
    have hc : s^2+c^2=1 := Real.sin_sq_add_cos_sq _
    change b*(y-q*c)/s*c - b*q*s = b*(y*c-q)/s
    calc
      _ = b*(y*c-q*(s^2+c^2))/s := by
        field_simp [show s ≠ 0 from hs]
        ring
      _ = _ := by rw [hc,mul_one]

/-- The original time graph, in position-pair base order, with the
second momentum reflected exactly as in the printed twist. -/
def oscillatorTwistedGraphPoint (m k T : ℝ) (z : Phase) : PositionPair × PositionCovector :=
  let w := flow m k T z
  ((z.1,w.1),signedEndpointCovector z.2 w.2)

def oscillatorTwistedTimeGraph (m k T : ℝ) : Set (PositionPair × PositionCovector) :=
  Set.range (oscillatorTwistedGraphPoint m k T)

theorem literal_twisted_time_graph_of_generator {m k T : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hs : Real.sin (frequency m k*T) ≠ 0) :
    oscillatorTwistedTimeGraph m k T = Set.range (fun Q : PositionPair =>
      (Q,fderiv ℝ (twistedShootingGenerator m k T) Q)) := by
  unfold oscillatorTwistedTimeGraph
  ext w
  constructor
  · rintro ⟨⟨q,p⟩,rfl⟩
    let y := terminalPosition m k T q p
    have hp : p = shootingMomentum m k T q y := (terminalPosition_eq_iff_momentum hm hk hs).1 rfl
    have hw : (flow m k T (q,p)).2 = outgoingMomentum m k T q y :=
      (congrArg (fun v : ℝ => (flow m k T (q,v)).2) hp).trans
        (congrArg Prod.snd (shooting_actual_outgoing hm hk hs q y))
    refine ⟨(q,y),?_⟩
    change ((q,y), fderiv ℝ (twistedShootingGenerator m k T) (q,y)) =
      ((q,(flow m k T (q,p)).1), signedEndpointCovector p (flow m k T (q,p)).2)
    have hd := (shootingGenerator_hasFDerivAt hs ((q,y) : PositionPair)).fderiv
    exact Prod.ext rfl (hd.trans (congrArg₂ signedEndpointCovector hp.symm hw.symm))
  · rintro ⟨⟨q,y⟩,rfl⟩
    let p := shootingMomentum m k T q y
    refine ⟨(q,p),?_⟩
    change ((q,(flow m k T (q,p)).1), signedEndpointCovector p (flow m k T (q,p)).2) =
      ((q,y), fderiv ℝ (twistedShootingGenerator m k T) (q,y))
    have ht := shooting_actual_outgoing hm hk hs q y
    have hd := (shootingGenerator_hasFDerivAt hs ((q,y) : PositionPair)).fderiv
    exact Prod.ext (Prod.ext rfl (congrArg Prod.fst ht))
      ((congrArg (signedEndpointCovector p) (congrArg Prod.snd ht)).trans hd.symm)

theorem generator_derivative_on_true_fixed_position_path {m k a b q y : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hab : a ≤ b)
    (hs : Real.sin (frequency m k*(b-a)) ≠ 0) (z : ℝ → Phase)
    (hz : ActualFixedPositionProblem m k a b q y z) :
    fderiv ℝ (twistedShootingGenerator m k (b-a)) (q,y) =
      signedEndpointCovector (z a).2 (z b).2 := by
  have he := (actual_fixed_positions_nonresonant hm hk hab hs z).1 hz
  have h0 := he (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
  have h1 := he (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
  rw [shiftedOscillator_initial hm hk] at h0
  change z b = flow m k (b-a) (q,shootingMomentum m k (b-a) q y) at h1
  rw [shooting_actual_outgoing hm hk hs] at h1
  rw [(shootingGenerator_hasFDerivAt hs ((q,y) : PositionPair)).fderiv]
  exact congrArg₂ signedEndpointCovector (congrArg Prod.snd h0).symm (congrArg Prod.snd h1).symm

theorem resonant_twisted_graph_is_not_single_covector_section {m k T : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hs : Real.sin (frequency m k*T) = 0)
    (G : PositionPair → PositionCovector) :
    oscillatorTwistedTimeGraph m k T ≠ Set.range (fun Q : PositionPair => (Q,G Q)) := by
  intro he
  have ht (p : ℝ) : (flow m k T (0,p)).1 = 0 :=
    (terminalPosition_resonant_iff hm hk hs 0 0 p).2 (by simp)
  have hG (p : ℝ) : (G (0,0)) (1,0) = p := by
    have hz : oscillatorTwistedGraphPoint m k T (0,p) ∈
        Set.range (fun Q : PositionPair => (Q,G Q)) := by
      rw [← he]
      exact Set.mem_range_self (0,p)
    obtain ⟨Q,hQ⟩ := hz
    have hbase : Q = (0,0) := (congrArg Prod.fst hQ).trans (Prod.ext rfl (ht p))
    have hv : G Q = signedEndpointCovector p (flow m k T (0,p)).2 := congrArg Prod.snd hQ
    have hcov := (congrArg G hbase).symm.trans hv
    rw [hcov,signedEndpointCovector_apply]
    simp
  exact zero_ne_one ((hG 0).symm.trans (hG 1))

theorem twisted_time_graph_is_single_smooth_differential_iff {m k T : ℝ}
    (hm : 0 < m) (hk : 0 < k) :
    (∃ G : PositionPair → ℝ, ContDiff ℝ ∞ G ∧ oscillatorTwistedTimeGraph m k T =
      Set.range (fun Q : PositionPair => (Q,fderiv ℝ G Q))) ↔
      Real.sin (frequency m k*T) ≠ 0 := by
  constructor
  · rintro ⟨G,_,hG⟩ hs
    exact resonant_twisted_graph_is_not_single_covector_section hm hk hs (fderiv ℝ G) hG
  · intro hs
    exact ⟨twistedShootingGenerator m k T,shootingGenerator_contDiff m k T,
      literal_twisted_time_graph_of_generator hm hk hs⟩

#print axioms shootingGenerator_contDiff
#print axioms shootingGenerator_hasFDerivAt
#print axioms shootingGenerator_mixed_derivative
#print axioms shooting_actual_outgoing
#print axioms literal_twisted_time_graph_of_generator
#print axioms generator_derivative_on_true_fixed_position_path
#print axioms resonant_twisted_graph_is_not_single_covector_section
#print axioms twisted_time_graph_is_single_smooth_differential_iff
end CannasHarness.Chapter19ActualOscillatorShootingGenerator
