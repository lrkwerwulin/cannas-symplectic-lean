import CannasHarness.Chapter11ViterboActualPeriodicLpBounded
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The same actual formula on the full native L² space is a compact
operator into the true sup-norm space of continuous curves. No dense
smooth subspace and no presupposed Sobolev regularity are used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace CannasHarness.Smooth.Ch11ViterboActualPeriodicLpCompact
open Ch11ViterboSmoothLinearRotation Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboActualPeriodicL1Bounds Ch11ViterboActualPeriodicLpRepresentative
open Ch11ViterboActualPeriodicLpBounded

abbrev ActualViterboLpInterval (T : ℝ) := ↥(Icc (0:ℝ) T)

local instance (T : ℝ) : CompactSpace (ActualViterboLpInterval T) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_viterbo_rotation_difference_bound (J : E→L[ℝ]E) (a b : ℝ) (u : E) :
    ‖actualViterboRotation J a u-actualViterboRotation J b u‖≤
      (1+‖J‖)*|a-b| * ‖u‖ := by
  have hc : ‖Real.cos a-Real.cos b‖≤|a-b| := by
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_sub_cos_le _ _
  have hs : ‖Real.sin a-Real.sin b‖≤|a-b| := by
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_sub_sin_le _ _
  have he : actualViterboRotation J a u-actualViterboRotation J b u=
      (Real.cos a-Real.cos b)•u+(Real.sin a-Real.sin b)•J u := by
    simp only [actual_viterbo_rotation_eval]
    module
  rw [he]
  calc
    _ ≤ ‖(Real.cos a-Real.cos b)•u‖+‖(Real.sin a-Real.sin b)•J u‖ := norm_add_le _ _
    _ ≤ |a-b| * ‖u‖+|a-b| * ‖J u‖ := by
      rw [norm_smul,norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    _≤|a-b| * ‖u‖+|a-b| * (‖J‖*‖u‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (J.le_opNorm _) (abs_nonneg _)) _
    _=_ := by ring

def actualViterboFullLpModulus (J : E→L[ℝ]E) (k T δ : ℝ) : ℝ :=
  (1+‖J‖)*((1+‖J‖)*‖J‖)*Real.sqrt δ+
    (|k| * δ)*(actualViterboL1BoundConst J k T*Real.sqrt T)

theorem actual_viterbo_full_Lp_modulus_nonneg (J : E→L[ℝ]E) (k T : ℝ)
    {δ : ℝ} (hδ : 0≤δ) : 0≤actualViterboFullLpModulus J k T δ := by
  have := actual_viterbo_L1_const_nonneg J k T
  unfold actualViterboFullLpModulus
  positivity

theorem actual_viterbo_full_Lp_modulus_limit (J : E→L[ℝ]E) (k T : ℝ) :
    Tendsto (actualViterboFullLpModulus J k T) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (actualViterboFullLpModulus J k T) :=
    (continuous_const.mul Real.continuous_sqrt).add
      ((continuous_const.mul continuous_id).mul continuous_const)
  have h0 : actualViterboFullLpModulus J k T 0=0 := by simp [actualViterboFullLpModulus]
  have ht : Tendsto (actualViterboFullLpModulus J k T) (𝓝 0)
    (𝓝 (actualViterboFullLpModulus J k T 0)) := hc.continuousAt
  simpa only [h0] using ht

theorem actual_viterbo_full_Lp_time_modulus (J : E→L[ℝ]E) (k T : ℝ)
    (f : ActualViterboLpForcing E T) {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    ‖actualViterboPeriodicInverse J k T f t-actualViterboPeriodicInverse J k T f s‖≤
      actualViterboFullLpModulus J k T (t-s)*‖f‖ := by
  let R := actualViterboRotation J
  let L := actualViterboMonodromyInverse J (k*T)
  let p := actualViterboPrimitive J k f
  let x₀ := L (p T)
  let C : ℝ := 1+‖J‖
  let A : ℝ := C*‖J‖
  let D := (‖L‖+1)*A*(Real.sqrt T*‖f‖)
  have hC : 0≤C := by dsimp [C]; positivity
  have hA : 0≤A := by dsimp [A,C]; positivity
  have hT : 0≤T := hs.trans (hst.trans ht)
  have hpT : ‖p T‖≤A*(Real.sqrt T*‖f‖) := by
    simpa only [actual_viterbo_primitive_zero,sub_zero] using
      actual_viterbo_Lp_primitive_difference_bound J k T f le_rfl hT le_rfl
  have hps : ‖p s‖≤A*(Real.sqrt T*‖f‖) := by
    have h := actual_viterbo_Lp_primitive_difference_bound J k T f le_rfl hs (hst.trans ht)
    rw [actual_viterbo_primitive_zero,sub_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hst.trans ht)) (norm_nonneg _)) hA)
  have hx : ‖x₀+p s‖≤D := by
    calc
      ‖x₀+p s‖≤‖L (p T)‖+‖p s‖ := norm_add_le _ _
      _≤‖L‖*(A*(Real.sqrt T*‖f‖))+A*(Real.sqrt T*‖f‖) :=
        add_le_add ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hpT (norm_nonneg _))) hps
      _=D := by unfold D; ring
  have hr : |(-k)*t-(-k)*s|=|k| * (t-s) := by
    rw [←mul_sub,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hst)]
  change ‖R ((-k)*t) (x₀+p t)-R ((-k)*s) (x₀+p s)‖≤_
  have he : R ((-k)*t) (x₀+p t)-R ((-k)*s) (x₀+p s)=
      R ((-k)*t) (p t-p s)+(R ((-k)*t) (x₀+p s)-R ((-k)*s) (x₀+p s)) := by
    simp only [map_add,map_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖R ((-k)*t) (p t-p s)‖+
      ‖R ((-k)*t) (x₀+p s)-R ((-k)*s) (x₀+p s)‖ := norm_add_le _ _
    _≤C*(A*(Real.sqrt (t-s)*‖f‖))+(C*(|k| * (t-s)))*D := by
      refine add_le_add ((actual_viterbo_rotation_norm_bound J _ _).trans
        (mul_le_mul_of_nonneg_left (actual_viterbo_Lp_primitive_difference_bound J k T f hs hst ht)
          hC)) ?_
      have h := actual_viterbo_rotation_difference_bound J ((-k)*t) ((-k)*s) (x₀+p s)
      rw [hr] at h
      exact h.trans (mul_le_mul_of_nonneg_left hx
        (mul_nonneg hC (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hst))))
    _=_ := by unfold actualViterboFullLpModulus actualViterboL1BoundConst D C A L; ring

theorem actual_viterbo_full_Lp_unit_modulus (J : E→L[ℝ]E) (k T : ℝ)
    (f : ActualViterboLpForcing E T) (hf : ‖f‖≤1) (r s : ActualViterboLpInterval T):
    dist (actualViterboPeriodicInverse J k T f r) (actualViterboPeriodicInverse J k T f s)≤
      actualViterboFullLpModulus J k T (dist r s) := by
  have h (a b : ActualViterboLpInterval T) (hab : (a:ℝ)≤b) :
      dist (actualViterboPeriodicInverse J k T f b) (actualViterboPeriodicInverse J k T f a)≤
        actualViterboFullLpModulus J k T ((b:ℝ)-a) := by
    rw [dist_eq_norm]
    refine (actual_viterbo_full_Lp_time_modulus J k T f a.2.1 hab b.2.2).trans ?_
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hf (actual_viterbo_full_Lp_modulus_nonneg J k T (sub_nonneg.mpr hab))
  rcases le_total (r:ℝ) (s:ℝ) with hrs | hsr
  · rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hrs),neg_sub,dist_comm]
    exact h r s hrs
  · rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hsr)]
    exact h s r hsr

theorem actual_viterbo_full_Lp_compact_operator [FiniteDimensional ℝ E]
    (J : E→L[ℝ]E) (k T : ℝ) (hT : 0≤T) :
    IsCompactOperator (actualViterboLpBoundedContinuousInverse J k T hT) := by
  let U := actualViterboLpBoundedContinuousInverse J k T hT
  let X := ActualViterboLpInterval T
  let K : Set C(X,E) := U '' Metric.closedBall (0:ActualViterboLpForcing E T) 1
  let e := ContinuousMap.isometryEquivBoundedOfCompact X E
  let A := e '' K
  let rad := actualViterboL1BoundConst J k T*Real.sqrt T
  have hrad : 0≤rad := mul_nonneg (actual_viterbo_L1_const_nonneg J k T) (Real.sqrt_nonneg _)
  have h (w : X →ᵇ E) (hw : w∈A) :
      ∃ f : ActualViterboLpForcing E T, ‖f‖≤1 ∧
        ∀ t : X,w t=actualViterboPeriodicInverse J k T f t := by
    obtain ⟨v,⟨f,hf,rfl⟩,rfl⟩ := hw
    refine ⟨f,?_,fun t=>?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hf
    · change U f t=_
      exact actual_viterbo_Lp_bounded_eval J k T hT f t
  have hK : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0:E) rad)
      (isCompact_closedBall _ _) A ?_ ?_
    · intro w t hw
      obtain ⟨f,hf,he⟩ := h w hw
      rw [Metric.mem_closedBall,dist_zero_right,he]
      exact (actual_viterbo_Lp_formula_pointwise_bound J k T f t.2).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hrad)
    · refine Metric.equicontinuous_of_continuity_modulus (actualViterboFullLpModulus J k T)
        (actual_viterbo_full_Lp_modulus_limit J k T) _ ?_
      intro a b w
      obtain ⟨f,hf,he⟩ := h w.1 w.2
      change dist (w.1 a) (w.1 b)≤_
      rw [he,he]
      exact actual_viterbo_full_Lp_unit_modulus J k T f hf a b
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall U.toLinearMap zero_lt_one).mpr
  change IsCompact (closure K)
  apply e.isometry.isEmbedding.isCompact_iff.mpr
  change IsCompact (e.toHomeomorph '' closure K)
  rw [e.toHomeomorph.image_closure K]
  exact hK

#print axioms actual_viterbo_full_Lp_time_modulus
#print axioms actual_viterbo_full_Lp_unit_modulus
#print axioms actual_viterbo_full_Lp_compact_operator
end CannasHarness.Smooth.Ch11ViterboActualPeriodicLpCompact

