import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact

/-! A scope calibration of the actual Legendre-condition IVP in §19.4.
The one-dimensional mechanical Lagrangian has velocity Hessian exactly
one at every phase point. Its initial data (1,1) have a unique explicit
forward solution for every closed interval ending before time one, and
no continuous phase solution on an interval reaching time one. This
does not change the book's local IVP or assert action minimality. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Chapter19ActualPositiveHessianQuarticEscape

def quarticLagrangian (z : ℝ × ℝ) : ℝ := (1/2 : ℝ)*(z.2^2+z.1^4)

def quarticLagrangianJet (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (2*z.1^3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem quarticLagrangian_contDiff : ContDiff ℝ ∞ quarticLagrangian := by
  have hq : ContDiff ℝ ∞ (Prod.fst : (ℝ × ℝ) → ℝ) := contDiff_fst
  have hv : ContDiff ℝ ∞ (Prod.snd : (ℝ × ℝ) → ℝ) := contDiff_snd
  exact contDiff_const.mul ((hv.pow 2).add (hq.pow 4))

theorem quarticLagrangian_hasFDerivAt (z : ℝ × ℝ) :
    HasFDerivAt quarticLagrangian (quarticLagrangianJet z) z := by
  have hq := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hv := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  have h := ((hv.pow 2).add (hq.pow 4)).const_mul (1/2 : ℝ)
  change HasFDerivAt quarticLagrangian _ z at h
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  norm_num [quarticLagrangianJet,smul_eq_mul,nsmul_eq_mul]
  ring

theorem quartic_momentum (q v : ℝ) : fderiv ℝ quarticLagrangian (q,v) (0,1) = v := by
  rw [(quarticLagrangian_hasFDerivAt (q,v)).fderiv]
  simp [quarticLagrangianJet,smul_eq_mul]

theorem quartic_position_force (q v : ℝ) :
    fderiv ℝ quarticLagrangian (q,v) (1,0) = 2*q^3 := by
  rw [(quarticLagrangian_hasFDerivAt (q,v)).fderiv]
  simp [quarticLagrangianJet,smul_eq_mul]

theorem quartic_velocity_hessian_one (q v : ℝ) :
    HasDerivAt (fun w : ℝ => fderiv ℝ quarticLagrangian (q,w) (0,1)) 1 v := by
  have h : (fun w : ℝ => fderiv ℝ quarticLagrangian (q,w) (0,1)) = id :=
    funext (fun w => quartic_momentum q w)
  rw [h]
  exact hasDerivAt_id v

structure QuarticPhaseOn (b : ℝ) (x v : ℝ → ℝ) : Prop where
  position_cont : ContinuousOn x (Icc 0 b)
  velocity_cont : ContinuousOn v (Icc 0 b)
  position_initial : x 0 = 1
  velocity_initial : v 0 = 1
  position_jet : ∀ t ∈ Ioo 0 b, HasDerivAt x (v t) t
  velocity_jet : ∀ t ∈ Ioo 0 b, HasDerivAt v (2*(x t)^3) t

structure ActualQuarticEulerLagrangeOn (b : ℝ) (x v : ℝ → ℝ) : Prop where
  position_cont : ContinuousOn x (Icc 0 b)
  velocity_cont : ContinuousOn v (Icc 0 b)
  position_initial : x 0 = 1
  velocity_initial : v 0 = 1
  position_jet : ∀ t ∈ Ioo 0 b, HasDerivAt x (v t) t
  momentum_jet : ∀ t ∈ Ioo 0 b,
    HasDerivAt (fun s : ℝ => fderiv ℝ quarticLagrangian (x s,v s) (0,1))
      (fderiv ℝ quarticLagrangian (x t,v t) (1,0)) t

theorem actual_quartic_euler_lagrange_iff {b : ℝ} {x v : ℝ → ℝ} :
    ActualQuarticEulerLagrangeOn b x v ↔ QuarticPhaseOn b x v := by
  have hm : (fun s : ℝ => fderiv ℝ quarticLagrangian (x s,v s) (0,1)) = v :=
    funext (fun s => quartic_momentum (x s) (v s))
  constructor
  · intro h
    refine ⟨h.position_cont,h.velocity_cont,h.position_initial,h.velocity_initial,h.position_jet,?_⟩
    intro t ht
    have he := h.momentum_jet t ht
    rw [hm,quartic_position_force] at he
    exact he
  · intro h
    refine ⟨h.position_cont,h.velocity_cont,h.position_initial,h.velocity_initial,h.position_jet,?_⟩
    intro t ht
    rw [hm,quartic_position_force]
    exact h.velocity_jet t ht

private theorem closedWindow {b c : ℝ} (h : c ≤ b) : Icc (0:ℝ) c ⊆ Icc 0 b :=
  fun _ hu => ⟨hu.1,hu.2.trans h⟩

private theorem openWindow {b c : ℝ} (h : c ≤ b) : Ioo (0:ℝ) c ⊆ Ioo 0 b :=
  fun _ hu => ⟨hu.1,hu.2.trans_le h⟩

private theorem value_ge_initial {c : ℝ} (hc : 0 ≤ c) {f d : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 c))
    (hder : ∀ u ∈ Ioo 0 c, HasDerivAt f (d u) u)
    (hnonneg : ∀ u ∈ Ioo 0 c, 0 ≤ d u) : f 0 ≤ f c := by
  rcases eq_or_lt_of_le hc with h|h
  · subst c
    exact le_rfl
  · obtain ⟨s,hs,hm⟩ := exists_hasDerivAt_eq_slope f d h hcont hder
    by_contra! hlt
    have hneg := div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr h)
    linarith only [hnonneg s hs,hm,hneg]

private theorem zero_derivative_value {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 c)) (hder : ∀ u ∈ Ioo 0 c, HasDerivAt f 0 u) :
    f c = f 0 := by
  rcases eq_or_lt_of_le hc with h|h
  · subst c
    rfl
  · obtain ⟨s,_,hm⟩ := exists_hasDerivAt_eq_slope f (fun _ : ℝ => 0) h hcont hder
    have hz := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt h))).1 hm.symm
    exact sub_eq_zero.1 (hz.trans (zero_mul _))

private theorem velocity_ge_one_before {b c : ℝ} {x v : ℝ → ℝ} (h : QuarticPhaseOn b x v)
    (hc : c ∈ Icc 0 b) (hp : ∀ s ∈ Ioo 0 c, 0 < x s) : 1 ≤ v c := by
  rw [← h.velocity_initial]
  refine value_ge_initial hc.1 (h.velocity_cont.mono (closedWindow hc.2))
    (fun s hs => h.velocity_jet s (openWindow hc.2 hs)) ?_
  intro s hs
  exact mul_nonneg (by norm_num) (pow_nonneg (hp s hs).le 3)

theorem quartic_position_stays_positive {b : ℝ} {x v : ℝ → ℝ} (h : QuarticPhaseOn b x v)
    {t : ℝ} (ht : t ∈ Icc 0 b) : 0 < x t := by
  by_contra! hbad
  let S : Set ℝ := Icc 0 b ∩ x ⁻¹' Iic 0
  have hclosed : IsClosed S := h.position_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨u,hu,hmin⟩ := hcompact.exists_isMinOn ⟨t,ht,hbad⟩
    (continuousOn_id : ContinuousOn (id : ℝ → ℝ) S)
  have huB : u ∈ Icc 0 b := hu.1
  have huBad : x u ≤ 0 := hu.2
  have huPos : 0 < u := by
    rcases eq_or_lt_of_le huB.1 with hu0|hu0
    · have h0 : x 0 ≤ 0 := by simpa only [← hu0] using huBad
      rw [h.position_initial] at h0
      norm_num at h0
    · exact hu0
  have before (s : ℝ) (hs : s ∈ Ioo 0 u) : 0 < x s := by
    by_contra! hsBad
    have hsS : s ∈ S := ⟨⟨hs.1.le,hs.2.le.trans huB.2⟩,hsBad⟩
    exact (not_le_of_gt hs.2) ((isMinOn_iff.1 hmin) s hsS)
  obtain ⟨s,hs,hm⟩ := exists_hasDerivAt_eq_slope x v huPos
    (h.position_cont.mono (closedWindow huB.2)) (fun s hs => h.position_jet s (openWindow huB.2 hs))
  have hv : 1 ≤ v s := velocity_ge_one_before h ⟨hs.1.le,hs.2.le.trans huB.2⟩
    (fun r hr => before r ⟨hr.1,hr.2.trans hs.2⟩)
  have hxlt : x u < x 0 := by
    rw [h.position_initial]
    exact huBad.trans_lt zero_lt_one
  have hneg := div_neg_of_neg_of_pos (sub_neg.mpr hxlt) (sub_pos.mpr huPos)
  linarith only [hm,hv,hneg]

theorem quartic_zero_energy_on_trajectory {b : ℝ} {x v : ℝ → ℝ} (h : QuarticPhaseOn b x v)
    {t : ℝ} (ht : t ∈ Icc 0 b) : (v t)^2-(x t)^4=0 := by
  let energyAt : ℝ → ℝ := fun s => (v s)^2-(x s)^4
  have hc : ContinuousOn energyAt (Icc 0 t) :=
    ((h.velocity_cont.pow 2).sub (h.position_cont.pow 4)).mono (closedWindow ht.2)
  have hjet (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt energyAt 0 s := by
    have hs' := openWindow ht.2 hs
    have he := ((h.velocity_jet s hs').pow 2).sub ((h.position_jet s hs').pow 4)
    change HasDerivAt energyAt _ s at he
    refine he.congr_deriv ?_
    norm_num
    ring
  have he := zero_derivative_value ht.1 hc hjet
  exact he.trans (by simp [energyAt,h.velocity_initial,h.position_initial])

theorem quartic_velocity_eq_square {b : ℝ} {x v : ℝ → ℝ} (h : QuarticPhaseOn b x v)
    {t : ℝ} (ht : t ∈ Icc 0 b) : v t = (x t)^2 := by
  have hv := velocity_ge_one_before h ht
    (fun s hs => quartic_position_stays_positive h ⟨hs.1.le,hs.2.le.trans ht.2⟩)
  have hm : (v t-(x t)^2)*(v t+(x t)^2)=0 := by
    calc
      _ = (v t)^2-(x t)^4 := by ring
      _ = 0 := quartic_zero_energy_on_trajectory h ht
  have hpos : 0 < v t+(x t)^2 :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hv) (sq_nonneg _)
  exact sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_right hpos.ne')

theorem quartic_reciprocal_clock {b : ℝ} {x v : ℝ → ℝ} (h : QuarticPhaseOn b x v)
    {t : ℝ} (ht : t ∈ Icc 0 b) : 1/x t+t=1 := by
  let clock : ℝ → ℝ := fun s => 1/x s+s
  have hne (s : ℝ) (hs : s ∈ Icc 0 t) : x s ≠ 0 :=
    (quartic_position_stays_positive h (closedWindow ht.2 hs)).ne'
  have hc : ContinuousOn clock (Icc 0 t) :=
    (continuousOn_const.div (h.position_cont.mono (closedWindow ht.2)) hne).add continuousOn_id
  have hj (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt clock 0 s := by
    have hs' := openWindow ht.2 hs
    have hne' := hne s (Ioo_subset_Icc_self hs)
    have he := ((hasDerivAt_const s (1:ℝ)).fun_div (h.position_jet s hs') hne').add
      (hasDerivAt_id s)
    change HasDerivAt clock _ s at he
    refine he.congr_deriv ?_
    rw [quartic_velocity_eq_square h (Ioo_subset_Icc_self hs')]
    simp [pow_ne_zero 2 hne']
  have hc' := zero_derivative_value ht.1 hc hj
  exact hc'.trans (by simp [clock,h.position_initial])

def polePosition (t : ℝ) : ℝ := 1/(1-t)
def poleVelocity (t : ℝ) : ℝ := (polePosition t)^2

theorem polePosition_smooth_before_one : ContDiffOn ℝ ∞ polePosition (Iio 1) := by
  have hlin : ContDiff ℝ ∞ (fun t : ℝ => 1-t) := contDiff_const.sub contDiff_id
  have hp : ContDiffOn ℝ ∞ (fun t : ℝ => (1-t)⁻¹) (Iio 1) :=
    hlin.contDiffOn.inv (fun t ht => (sub_pos.mpr ht).ne')
  have hf : polePosition = (fun t : ℝ => (1-t)⁻¹) :=
    funext (fun t => one_div (1-t))
  rw [hf]
  exact hp

theorem pole_position_hasDerivAt {t : ℝ} (ht : t < 1) :
    HasDerivAt polePosition (poleVelocity t) t := by
  have hlin := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
  have hp := (hasDerivAt_const t (1:ℝ)).fun_div hlin ((sub_pos.mpr ht).ne')
  change HasDerivAt polePosition _ t at hp
  refine hp.congr_deriv ?_
  simp [poleVelocity,polePosition]

theorem pole_velocity_hasDerivAt {t : ℝ} (ht : t < 1) :
    HasDerivAt poleVelocity (2*(polePosition t)^3) t := by
  have hp := (pole_position_hasDerivAt ht).pow 2
  change HasDerivAt poleVelocity _ t at hp
  refine hp.congr_deriv ?_
  norm_num [poleVelocity]
  ring

theorem pole_is_actual_quartic_path {b : ℝ} (hb : b < 1) : QuarticPhaseOn b polePosition poleVelocity :=
  ⟨fun t ht => (pole_position_hasDerivAt (ht.2.trans_lt hb)).continuousAt.continuousWithinAt,
   fun t ht => (pole_velocity_hasDerivAt (ht.2.trans_lt hb)).continuousAt.continuousWithinAt,
   by simp [polePosition],by simp [poleVelocity,polePosition],
   fun t ht => pole_position_hasDerivAt (ht.2.trans hb),
   fun t ht => pole_velocity_hasDerivAt (ht.2.trans hb)⟩

theorem quartic_phase_unique_and_escape {b : ℝ} (hb : 0 ≤ b) {x v : ℝ → ℝ}
    (h : QuarticPhaseOn b x v) :
    b < 1 ∧ EqOn x polePosition (Icc 0 b) ∧ EqOn v poleVelocity (Icc 0 b) := by
  have hbmem : b ∈ Icc (0:ℝ) b := ⟨hb,le_rfl⟩
  have hbPos : 0 < 1/x b := one_div_pos.mpr (quartic_position_stays_positive h hbmem)
  have hB := quartic_reciprocal_clock h hbmem
  have hbOne : b < 1 := by linarith only [hbPos,hB]
  have hX : EqOn x polePosition (Icc 0 b) := by
    intro t ht
    have hclock := quartic_reciprocal_clock h ht
    have hrec : 1/x t = 1-t := by linarith only [hclock]
    have hxne := (quartic_position_stays_positive h ht).ne'
    have hsne := (sub_pos.mpr (ht.2.trans_lt hbOne)).ne'
    change x t = 1/(1-t)
    apply (eq_div_iff hsne).2
    have hmul := (div_eq_iff hxne).1 hrec
    calc
      _ = (1-t)*x t := mul_comm _ _
      _ = 1 := hmul.symm
  exact ⟨hbOne,hX,fun t ht => (quartic_velocity_eq_square h ht).trans
    (congrArg (fun z : ℝ => z^2) (hX ht))⟩

theorem actual_quartic_euler_lagrange_exists_iff {b : ℝ} (hb : 0 ≤ b) :
    (∃ x v : ℝ → ℝ, ActualQuarticEulerLagrangeOn b x v) ↔ b < 1 := by
  constructor
  · rintro ⟨x,v,h⟩
    exact (quartic_phase_unique_and_escape hb (actual_quartic_euler_lagrange_iff.1 h)).1
  · intro hbOne
    exact ⟨polePosition,poleVelocity,
      actual_quartic_euler_lagrange_iff.2 (pole_is_actual_quartic_path hbOne)⟩

#print axioms quarticLagrangian_contDiff
#print axioms quarticLagrangian_hasFDerivAt
#print axioms quartic_velocity_hessian_one
#print axioms actual_quartic_euler_lagrange_iff
#print axioms quartic_position_stays_positive
#print axioms quartic_zero_energy_on_trajectory
#print axioms quartic_reciprocal_clock
#print axioms polePosition_smooth_before_one
#print axioms pole_is_actual_quartic_path
#print axioms quartic_phase_unique_and_escape
#print axioms actual_quartic_euler_lagrange_exists_iff
end CannasHarness.Chapter19ActualPositiveHessianQuarticEscape
