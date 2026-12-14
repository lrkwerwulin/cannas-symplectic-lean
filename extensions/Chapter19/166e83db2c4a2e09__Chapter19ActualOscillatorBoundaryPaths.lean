import CannasHarness.Chapter19ActualOscillatorPositionShooting
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The actual finite-time Dirichlet-position problem for the
harmonic oscillator. Continuous phase paths with the true interior
differential equation are classified up to equality on the interval. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter
open scoped Topology

namespace CannasHarness.Chapter19ActualOscillatorBoundaryPaths
open CannasHarness.Chapter18ActualOscillatorFlow
open CannasHarness.Chapter19ActualOscillatorPositionShooting

def shiftedOscillator (m k a : ℝ) (u : Phase) (t : ℝ) : Phase :=
  flow m k (t-a) u

theorem shiftedOscillator_hasDerivAt {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : ℝ) (u : Phase) (t : ℝ) :
    HasDerivAt (shiftedOscillator m k a u)
      (vectorField m k (shiftedOscillator m k a u t)) t := by
  change HasDerivAt (fun s : ℝ => flow m k (s-a) u)
    (vectorField m k (flow m k (t-a) u)) t
  simpa only [Function.comp_def,id_eq,one_smul] using
    (flow_hasDerivAt hm hk (t-a) u).scomp t ((hasDerivAt_id t).sub_const a)

theorem shiftedOscillator_initial {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : ℝ) (u : Phase) : shiftedOscillator m k a u a = u := by
  rw [shiftedOscillator,sub_self,flow_zero hm hk]

def ActualPhasePathOn (m k a b : ℝ) (z : ℝ → Phase) : Prop :=
  ContinuousOn z (Icc a b) ∧
    ∀ t ∈ Ioo a b, HasDerivAt z (vectorField m k (z t)) t

theorem shiftedOscillator_is_actual_path {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a b : ℝ) (u : Phase) : ActualPhasePathOn m k a b (shiftedOscillator m k a u) :=
  ⟨(continuous_iff_continuousAt.2 (fun t => (shiftedOscillator_hasDerivAt hm hk a u t).continuousAt)).continuousOn,
    fun t _ => shiftedOscillator_hasDerivAt hm hk a u t⟩

private theorem energy_zero_phase {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {u : Phase}
    (h : energy m k u = 0) : u = 0 := by
  have hE : Complex.normSq (encode (springScale m k) u) / (2*m) = 0 :=
    (energy_encoded hm hk u).symm.trans h
  have hN := (div_eq_iff (by positivity : (2:ℝ)*m ≠ 0)).1 hE
  have hz : encode (springScale m k) u = 0 := Complex.normSq_eq_zero.1 (by simpa using hN)
  rw [← decode_encode (springScale_pos hm hk).ne' u,hz,map_zero]

private theorem vectorField_sub (m k : ℝ) (u v : Phase) :
    vectorField m k (u-v) = vectorField m k u - vectorField m k v := by
  apply Prod.ext
  · change (u.2-v.2)/m = u.2/m-v.2/m
    exact sub_div u.2 v.2 m
  · change -k*(u.1-v.1) = -k*u.1-(-k*v.1)
    ring

private theorem energyDerivative_vectorField (m k : ℝ) (z : Phase) :
    energyDerivative m k z (vectorField m k z) = 0 := by
  change (k*z.1)*(z.2/m)+(z.2/m)*(-k*z.1) = 0
  ring

theorem actual_phase_path_eq_shiftedOscillator {m k a b : ℝ} (hm : 0 < m) (hk : 0 < k)
    (_hab : a ≤ b) {z : ℝ → Phase} (hz : ActualPhasePathOn m k a b z) :
    EqOn z (shiftedOscillator m k a (z a)) (Icc a b) := by
  let c := shiftedOscillator m k a (z a)
  let d : ℝ → Phase := fun t => z t-c t
  let e : ℝ → ℝ := fun t => energy m k (d t)
  have hcontD : ContinuousOn d (Icc a b) :=
    hz.1.sub (shiftedOscillator_is_actual_path hm hk a b (z a)).1
  have hcE : Continuous (energy m k) := continuous_iff_continuousAt.2
    (fun u => (energy_hasFDerivAt hm u).continuousAt)
  have heCont : ContinuousOn e (Icc a b) := hcE.comp_continuousOn hcontD
  have heZero (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt e 0 t := by
    have hd : HasDerivAt d (vectorField m k (d t)) t := by
      refine ((hz.2 t ht).sub (shiftedOscillator_hasDerivAt hm hk a (z a) t)).congr_deriv ?_
      exact (vectorField_sub m k (z t) (c t)).symm
    have he := ((energy_hasFDerivAt (k := k) hm (d t)).comp t hd.hasFDerivAt).hasDerivAt
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul] at he
    exact he.congr_deriv (energyDerivative_vectorField m k (d t))
  have hea : e a = 0 := by
    change energy m k (z a - c a) = 0
    rw [show c a = z a from shiftedOscillator_initial hm hk a (z a),sub_self]
    simp [energy]
  intro t ht
  have het : e t = 0 := by
    rcases (eq_or_lt_of_le ht.1) with ht₀|ht₀
    · simpa only [← ht₀] using hea
    · have hsub : Icc a t ⊆ Icc a b := fun _ hu => ⟨hu.1,hu.2.trans ht.2⟩
      obtain ⟨v,_,hv⟩ := exists_hasDerivAt_eq_slope e (fun _ : ℝ => 0) ht₀
        (heCont.mono hsub) (fun v hv => heZero v ⟨hv.1,hv.2.trans_le ht.2⟩)
      have heq := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt ht₀))).1 hv.symm
      linarith only [heq,hea]
  exact sub_eq_zero.mp (energy_zero_phase hm hk het)

def ActualFixedPositionProblem (m k a b q y : ℝ) (z : ℝ → Phase) : Prop :=
  ActualPhasePathOn m k a b z ∧ (z a).1 = q ∧ (z b).1 = y

theorem actual_fixed_positions_iff_shooting {m k a b q y : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hab : a ≤ b) (z : ℝ → Phase) :
    ActualFixedPositionProblem m k a b q y z ↔
      ∃ p : ℝ, terminalPosition m k (b-a) q p = y ∧
        EqOn z (shiftedOscillator m k a (q,p)) (Icc a b) := by
  constructor
  · rintro ⟨hPath,hq,hy⟩
    have hStart : z a = (q,(z a).2) := Prod.ext hq rfl
    have hEq := actual_phase_path_eq_shiftedOscillator hm hk hab hPath
    rw [hStart] at hEq
    exact ⟨(z a).2,(congrArg Prod.fst (hEq ⟨hab,le_rfl⟩)).symm.trans hy,hEq⟩
  · rintro ⟨p,hEnd,hEq⟩
    let c := shiftedOscillator m k a (q,p)
    have hc := shiftedOscillator_is_actual_path hm hk a b (q,p)
    have ht : ActualPhasePathOn m k a b z := by
      refine ⟨hc.1.congr hEq,?_⟩
      intro t hto
      have he : z =ᶠ[𝓝 t] c := by
        filter_upwards [(isOpen_Ioo.mem_nhds hto)] with s hs
        exact hEq (Ioo_subset_Icc_self hs)
      rw [hEq (Ioo_subset_Icc_self hto)]
      exact (shiftedOscillator_hasDerivAt hm hk a (q,p) t).congr_of_eventuallyEq he
    exact ⟨ht,(congrArg Prod.fst (hEq ⟨le_rfl,hab⟩)).trans
      (congrArg Prod.fst (shiftedOscillator_initial hm hk a (q,p))), (congrArg Prod.fst (hEq ⟨hab,le_rfl⟩)).trans hEnd⟩

theorem actual_fixed_positions_nonresonant {m k a b q y : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hab : a ≤ b)
    (hs : Real.sin (frequency m k*(b-a)) ≠ 0) (z : ℝ → Phase) :
    ActualFixedPositionProblem m k a b q y z ↔
      EqOn z (shiftedOscillator m k a (q,shootingMomentum m k (b-a) q y)) (Icc a b) := by
  rw [actual_fixed_positions_iff_shooting hm hk hab]
  constructor
  · rintro ⟨p,hEnd,hEq⟩
    rwa [(terminalPosition_eq_iff_momentum hm hk hs).1 hEnd] at hEq
  · intro hEq
    exact ⟨_,(terminalPosition_eq_iff_momentum hm hk hs).2 rfl,hEq⟩

theorem actual_fixed_positions_resonant {m k a b q y : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hab : a ≤ b)
    (hs : Real.sin (frequency m k*(b-a)) = 0) (z : ℝ → Phase) :
    ActualFixedPositionProblem m k a b q y z ↔
      y = q*Real.cos (frequency m k*(b-a)) ∧
        ∃ p : ℝ, EqOn z (shiftedOscillator m k a (q,p)) (Icc a b) := by
  rw [actual_fixed_positions_iff_shooting hm hk hab]
  constructor
  · rintro ⟨p,hEnd,he⟩
    exact ⟨(terminalPosition_resonant_iff hm hk hs q y p).1 hEnd, p,he⟩
  · rintro ⟨hCompatible,p,he⟩
    exact ⟨p,(terminalPosition_resonant_iff hm hk hs q y p).2 hCompatible,he⟩

#print axioms shiftedOscillator_is_actual_path
#print axioms actual_phase_path_eq_shiftedOscillator
#print axioms actual_fixed_positions_iff_shooting
#print axioms actual_fixed_positions_nonresonant
#print axioms actual_fixed_positions_resonant
end CannasHarness.Chapter19ActualOscillatorBoundaryPaths
