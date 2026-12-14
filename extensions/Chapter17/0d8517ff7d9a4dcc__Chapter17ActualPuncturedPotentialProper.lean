import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith

/-! The genuine punctured complex plane: a two-ended proper potential
can tend to minus infinity at a noncompact end. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

noncomputable section
open Set Filter
open scoped Topology

namespace CannasHarness.Ch17ActualPuncturedPotential

abbrev Puncture := {z : ℂ // z ≠ 0}

def scalarPotential (z : ℂ) : ℝ := Complex.normSq z + Real.log (Complex.normSq z)

def puncturedPotential (z : Puncture) : ℝ := scalarPotential z.val

private theorem normSq_pos_puncture (z : Puncture) : 0 < Complex.normSq z.val :=
  Complex.normSq_pos.mpr z.property

theorem puncturedPotential_continuous : Continuous puncturedPotential := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let S : Puncture → ℝ := fun q => Complex.normSq q.val
  have h : Continuous S := Complex.continuous_normSq.comp continuous_subtype_val
  have hL : ContinuousAt (fun q : Puncture => Real.log (S q)) z :=
    (Real.continuousAt_log (show S z ≠ 0 from ne_of_gt (normSq_pos_puncture z))).comp
      (show ContinuousAt S z from h.continuousAt)
  exact h.continuousAt.add hL

private theorem normSq_between_of_potential_between (a : ℝ) (z : Puncture)
    (hl : a-1 < puncturedPotential z) (hu : puncturedPotential z < a+1) :
    min 1 (Real.exp (a-2)) ≤ Complex.normSq z.val ∧
      Complex.normSq z.val ≤ max 1 (a+1) := by
  let s := Complex.normSq z.val
  have hs : 0 < s := normSq_pos_puncture z
  change a-1 < s + Real.log s at hl
  change s + Real.log s < a+1 at hu
  constructor
  · by_contra hn
    have hmin : s < min 1 (Real.exp (a-2)) := lt_of_not_ge hn
    have h1 : s ≤ 1 := (hmin.trans_le (min_le_left _ _)).le
    have hex : s ≤ Real.exp (a-2) := (hmin.trans_le (min_le_right _ _)).le
    have hlog := Real.log_le_log hs hex
    rw [Real.log_exp] at hlog
    linarith
  · by_contra hn
    have hmax : max 1 (a+1) < s := lt_of_not_ge hn
    have h1 : 1 ≤ s := (lt_of_le_of_lt (le_max_left _ _) hmax).le
    have h2 : a+1 < s := lt_of_le_of_lt (le_max_right _ _) hmax
    linarith [Real.log_nonneg h1]

private def puncturedAnnulus (r R : ℝ) : Set Puncture :=
  {z | r ≤ Complex.normSq z.val ∧ Complex.normSq z.val ≤ R}

private theorem puncturedAnnulus_compact {r R : ℝ} (hr : 0<r) :
    IsCompact (puncturedAnnulus r R) := by
  let K : Set ℂ := {z | r ≤ Complex.normSq z ∧ Complex.normSq z ≤ R}
  have hC : IsClosed K :=
    (isClosed_le continuous_const Complex.continuous_normSq).inter
      (isClosed_le Complex.continuous_normSq continuous_const)
  have hB : K ⊆ Metric.closedBall 0 (max 1 R + 1) := by
    intro z hz
    have hS : Complex.normSq z ≤ R := hz.2
    rw [Complex.normSq_eq_norm_sq] at hS
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra hf
    have hGt := lt_of_not_ge hf
    have h1 : 1 ≤ max 1 R := le_max_left _ _
    have h2 : R ≤ max 1 R := le_max_right _ _
    nlinarith [sq_nonneg (‖z‖-1)]
  have hK := (isCompact_closedBall (0 : ℂ) (max 1 R+1)).of_isClosed_subset hC hB
  have hSub : K ⊆ range (Subtype.val : Puncture→ℂ) := by
    intro z hz
    refine ⟨⟨z,?_⟩,rfl⟩
    intro he
    have hpos : 0 < Complex.normSq z := hr.trans_le hz.1
    rw [he,Complex.normSq_zero] at hpos
    exact (lt_irrefl _ hpos)
  exact Topology.IsInducing.subtypeVal.isCompact_preimage' hK hSub

/-- Properness follows from the actual bounded annuli, controlling
both ends of the punctured complex plane. -/
theorem puncturedPotential_isProper : IsProperMap puncturedPotential := by
  rw [isProperMap_iff_ultrafilter_of_t2]
  refine ⟨puncturedPotential_continuous,?_⟩
  intro U a hU
  let r := min 1 (Real.exp (a-2))
  let R := max 1 (a+1)
  have hr : 0 < r := lt_min (by norm_num) (Real.exp_pos _)
  have hL : a-1 < a := by linarith
  have hR : a < a+1 := by linarith
  have h1 := hU.eventually (lt_mem_nhds hL)
  have h2 := hU.eventually (gt_mem_nhds hR)
  have hA : puncturedAnnulus r R ∈ U := by
    change ∀ᶠ z in (U : Filter Puncture), z ∈ puncturedAnnulus r R
    filter_upwards [h1,h2] with z hzL hzR
    exact normSq_between_of_potential_between a z hzL hzR
  obtain ⟨z,_,hz⟩ := (puncturedAnnulus_compact hr).ultrafilter_le_nhds' U hA
  exact ⟨z,hz⟩

/-- The real positive ray approaches the actual deleted origin. -/
def towardPuncture (t : ℝ) : Puncture :=
  ⟨(Real.exp (-t) : ℂ),by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos _))⟩

theorem towardPuncture_escapes : Tendsto towardPuncture atTop (cocompact Puncture) := by
  have h0 : Tendsto (fun t : ℝ => (towardPuncture t).val) atTop (𝓝 (0 : ℂ)) := by
    have hReal : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa only [Function.comp_def,Complex.ofReal_zero,towardPuncture] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hReal
  refine hasBasis_cocompact.tendsto_right_iff.mpr ?_
  intro K hK
  let S := (Subtype.val : Puncture→ℂ) '' K
  have hClosed : IsClosed S := (hK.image continuous_subtype_val).isClosed
  have hn : (0 : ℂ) ∈ Sᶜ := by
    rintro ⟨z,_,he⟩
    exact z.property he
  filter_upwards [h0.eventually (hClosed.isOpen_compl.mem_nhds hn)] with t ht
  intro h
  exact ht ⟨towardPuncture t,h,rfl⟩

theorem towardPuncture_potential_value (t : ℝ) :
    puncturedPotential (towardPuncture t) = Real.exp (-t + -t)+(-t + -t) := by
  change Complex.normSq (Real.exp (-t) : ℂ) + Real.log (Complex.normSq
    (Real.exp (-t) : ℂ)) = _
  rw [Complex.normSq_ofReal, ← Real.exp_add, Real.log_exp]

theorem towardPuncture_potential_tends_negInfinity :
    Tendsto (fun t => puncturedPotential (towardPuncture t)) atTop atBot := by
  refine tendsto_atBot.2 (fun b => ?_)
  filter_upwards [eventually_ge_atTop (max 0 ((1-b)/2))] with t ht
  have h0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hb : (1-b)/2 ≤ t := (le_max_right _ _).trans ht
  have he : Real.exp (-t + -t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [towardPuncture_potential_value]
  linarith

/-- Properness alone is not the literal positive-infinity condition,
even for this potential whose actual Levi tensor is computed separately. -/
theorem puncturedPotential_not_positive_exhaustion :
    ¬ Tendsto puncturedPotential (cocompact Puncture) atTop := by
  intro h
  have hI := tendsto_atTop.1 (h.comp towardPuncture_escapes) (2 : ℝ)
  have hII := tendsto_atBot.1 towardPuncture_potential_tends_negInfinity (1 : ℝ)
  obtain ⟨t,ht₁,ht₂⟩ := (hI.and hII).exists
  change 2 ≤ puncturedPotential (towardPuncture t) at ht₁
  linarith

/-- The familiar bounded-below proper version does imply the intended
positive exhaustion, by using compact intervals rather than rays. -/
theorem boundedBelow_proper_tends_posInfinity {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (hf : IsProperMap f) (L : ℝ) (hL : ∀ x, L ≤ f x) :
    Tendsto f (cocompact X) atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  have hK := hf.isCompact_preimage (isCompact_Icc (a := L) (b := b))
  filter_upwards [hK.compl_mem_cocompact] with x hx
  by_contra hn
  exact hx ⟨hL x,(lt_of_not_ge hn).le⟩

#print axioms puncturedPotential_isProper
#print axioms towardPuncture_escapes
#print axioms towardPuncture_potential_tends_negInfinity
#print axioms puncturedPotential_not_positive_exhaustion
#print axioms boundedBelow_proper_tends_posInfinity

end CannasHarness.Ch17ActualPuncturedPotential
