import CannasHarness.Chapter11ViterboActualNativePeriodicTimeShift
import CannasHarness.Chapter11ViterboActualLpIntegratedUnique

/-! The actual cyclic integrated ODE commutes with translations of the
period circle. The proof explicitly handles the cut and reassembles
both intervals; any AE change of the forcing uses native L². -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 75000000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace CannasHarness.Smooth.Ch11ViterboActualCyclicIntegratedTimeShift
open Ch11ViterboActualNativePeriodicTimeShift
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpIntegratedODE
open Ch11ViterboActualLpIntegratedUnique

theorem actual_viterbo_period_rotate_real_add (T : ℝ) (hT : 0<T) (r t : ℝ)
    (ht : t+r∈Ioc 0 T) :
    actualViterboPeriodRotate T hT (r:AddCircle T) t=t+r := by
  letI : Fact (0<T) := ⟨hT⟩
  change (AddCircle.equivIoc T 0 ((r:AddCircle T)+(t:AddCircle T)):ℝ)=t+r
  rw [add_comm (r:AddCircle T),←AddCircle.coe_add]
  exact AddCircle.equivIoc_coe_of_mem (by simpa only [zero_add] using ht)

theorem actual_viterbo_period_rotate_real_wrap (T : ℝ) (hT : 0<T) (r t : ℝ)
    (ht : t+r-T∈Ioc 0 T) :
    actualViterboPeriodRotate T hT (r:AddCircle T) t=t+r-T := by
  letI : Fact (0<T) := ⟨hT⟩
  change (AddCircle.equivIoc T 0 ((r:AddCircle T)+(t:AddCircle T)):ℝ)=t+r-T
  have he : ((t+r:ℝ):AddCircle T)=((t+r-T:ℝ):AddCircle T) := by
    rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
  rw [add_comm (r:AddCircle T),←AddCircle.coe_add,he]
  exact AddCircle.equivIoc_coe_of_mem (by simpa only [zero_add] using ht)

variable {E : Type*}

def actualViterboFoldedTrace (T r : ℝ) (x : ℝ→E) (t : ℝ) : E :=
  if t+r≤T then x (t+r) else x (t+r-T)

theorem actual_viterbo_foldedTrace_left (T r : ℝ) (x : ℝ→E) {t : ℝ}
    (ht : t≤T-r) : actualViterboFoldedTrace T r x t=x (t+r) :=
  if_pos (by linarith only [ht])

theorem actual_viterbo_foldedTrace_right (T r : ℝ) (x : ℝ→E) (hEnd : x T=x 0) {t : ℝ}
    (ht : T-r≤t) : actualViterboFoldedTrace T r x t=x (t+r-T) := by
  by_cases hr : t+r≤T
  · have he : t+r=T := le_antisymm hr (by linarith only [ht])
    rw [actualViterboFoldedTrace,if_pos hr,he,sub_self,hEnd]
  · exact if_neg hr

theorem actual_viterbo_foldedTrace_eq_rotate (T : ℝ) (hT : 0<T) {r : ℝ} (hr : r∈Ico 0 T)
    (x : ℝ→E) {t : ℝ} (ht : t∈Ioc 0 T) :
    actualViterboFoldedTrace T r x t=x (actualViterboPeriodRotate T hT (r:AddCircle T) t) := by
  by_cases htr : t+r≤T
  · rw [actualViterboFoldedTrace,if_pos htr,actual_viterbo_period_rotate_real_add T hT r t
      ⟨add_pos_of_pos_of_nonneg ht.1 hr.1,htr⟩]
  · rw [actualViterboFoldedTrace,if_neg htr,actual_viterbo_period_rotate_real_wrap T hT r t]
    exact ⟨sub_pos.mpr (lt_of_not_ge htr),by linarith only [ht.2,hr.2]⟩

variable [NormedAddCommGroup E]

theorem actual_viterbo_foldedTrace_continuousOn_period (T : ℝ) {r : ℝ} (hr : r∈Ico 0 T)
    (x : ℝ→E) (hx : ContinuousOn x (Icc 0 T)) (hEnd : x T=x 0) :
    ContinuousOn (actualViterboFoldedTrace T r x) (Icc 0 T) := by
  have hI₁ : 0≤T-r := sub_nonneg.mpr hr.2.le
  have hI₂ : T-r≤T := sub_le_self _ hr.1
  have hleft : ContinuousOn (actualViterboFoldedTrace T r x) (Icc 0 (T-r)) := by
    have ht : MapsTo (fun t : ℝ=>t+r) (Icc 0 (T-r)) (Icc 0 T) := by
      intro t ht
      exact ⟨add_nonneg ht.1 hr.1,by linarith only [ht.2]⟩
    apply (hx.comp (continuous_id.add continuous_const).continuousOn ht).congr
    exact fun t ht=>actual_viterbo_foldedTrace_left T r x ht.2
  have hright : ContinuousOn (actualViterboFoldedTrace T r x) (Icc (T-r) T) := by
    have ht : MapsTo (fun t : ℝ=>t+r-T) (Icc (T-r) T) (Icc 0 T) := by
      intro t ht
      exact ⟨by linarith only [ht.1],by linarith only [ht.2,hr.2]⟩
    apply (hx.comp ((continuous_id.add continuous_const).sub continuous_const).continuousOn ht).congr
    exact fun t ht=>actual_viterbo_foldedTrace_right T r x hEnd ht.1
  rw [←Icc_union_Icc_eq_Icc hI₁ hI₂]
  exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

variable [NormedSpace ℝ E]

theorem actual_viterbo_translate_integrated_ode_piece (J : E→L[ℝ]E) (k T : ℝ) (hT : 0<T)
    (a : AddCircle T) (f : ActualViterboLpForcing E T) (x y : ℝ→E)
    (hx : ActualViterboCyclicIntegralSolution J k T f x) {s t b : ℝ}
    (hs : 0≤s) (hst : s≤t) (ht : t≤T) (hsb : 0≤s+b) (htb : t+b≤T)
    (hStart : y s=x (s+b)) (hEnd : y t=x (t+b))
    (hy : EqOn y (fun u=>x (u+b)) (Ioc s t))
    (hRot : EqOn (actualViterboPeriodRotate T hT a) (fun u=>u+b) (Ioc s t)) :
    y t-y s=∫ u in s..t,actualViterboIntegratedVelocity J k
      (actualViterboNativeTimeShift T hT a f) y u := by
  let sf := actualViterboNativeTimeShift T hT a f
  let g := actualViterboIntegratedVelocity J k f x
  have hf := actual_viterbo_native_time_shift_ae T hT a f
  have hsub : Ioc s t⊆Ioc (0:ℝ) T := Ioc_subset_Ioc hs ht
  have hfa := ae_mono (Measure.restrict_mono hsub le_rfl) hf
  have hInt :
      (∫ u in s..t,actualViterboIntegratedVelocity J k sf y u)=∫ u in s..t,g (u+b) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hst]
    filter_upwards [hfa,ae_restrict_mem (μ:=(volume : Measure ℝ))
      (measurableSet_Ioc (a:=s) (b:=t))] with u hu hm
    have hY := hy hm
    have hR := hRot hm
    change sf u=f (actualViterboPeriodRotate T hT a u) at hu
    change J (sf u)-k•J (y u)=J (f (u+b))-k•J (x (u+b))
    rw [hu,hR,hY]
  rw [hStart,hEnd,hInt,intervalIntegral.integral_comp_add_right]
  exact hx.2.2 (s+b) (t+b) hsb (add_le_add_left hst b) htb

theorem actual_viterbo_cyclic_integral_solution_translate (J : E→L[ℝ]E) (k T : ℝ)
    (hT : 0<T) {r : ℝ} (hr : r∈Ico 0 T) (f : ActualViterboLpForcing E T)
    (x : ℝ→E) (hx : ActualViterboCyclicIntegralSolution J k T f x) :
    ActualViterboCyclicIntegralSolution J k T
      (actualViterboNativeTimeShift T hT (r:AddCircle T) f) (actualViterboFoldedTrace T r x) := by
  let y := actualViterboFoldedTrace T r x
  let sf := actualViterboNativeTimeShift T hT (r:AddCircle T) f
  let d := T-r
  have hd₀ : 0≤d := sub_nonneg.mpr hr.2.le
  have hd₁ : d≤T := sub_le_self _ hr.1
  have hy : ContinuousOn y (Icc 0 T) :=
    actual_viterbo_foldedTrace_continuousOn_period T hr x hx.1 hx.2.1
  have hEnd : y T=y 0 := by
    rw [show y T=x (T+r-T) from actual_viterbo_foldedTrace_right T r x hx.2.1 hd₁,
      show y 0=x ((0:ℝ)+r) from actual_viterbo_foldedTrace_left T r x hd₀,
      add_sub_cancel_left,zero_add]
  refine ⟨hy,hEnd,?_⟩
  intro s t hs hst ht
  let g := actualViterboIntegratedVelocity J k sf y
  change y t-y s=∫ u in s..t,g u
  have left {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤d) :
      y t-y s=∫ u in s..t,g u := by
    apply actual_viterbo_translate_integrated_ode_piece J k T hT (r:AddCircle T) f x y hx
      hs hst (ht.trans hd₁) (b:=r) (add_nonneg hs hr.1) (by linarith only [ht])
      (actual_viterbo_foldedTrace_left T r x (hst.trans ht)) (actual_viterbo_foldedTrace_left T r x ht)
    · exact fun _ hu=>actual_viterbo_foldedTrace_left T r x (hu.2.trans ht)
    · intro u hu
      exact actual_viterbo_period_rotate_real_add T hT r u
        ⟨add_pos_of_pos_of_nonneg (lt_of_le_of_lt hs hu.1) hr.1,by linarith only [hu.2,ht]⟩
  have right {s t : ℝ} (hd : d≤s) (hst : s≤t) (ht : t≤T) :
      y t-y s=∫ u in s..t,g u := by
    have he (u : ℝ) : u+r-T=u+(r-T) := by ring
    have eStart : y s=x (s+(r-T)) := by
      rw [←he]
      exact actual_viterbo_foldedTrace_right T r x hx.2.1 hd
    have eEnd : y t=x (t+(r-T)) := by
      rw [←he]
      exact actual_viterbo_foldedTrace_right T r x hx.2.1 (hd.trans hst)
    apply actual_viterbo_translate_integrated_ode_piece J k T hT (r:AddCircle T) f x y hx
      (hd₀.trans hd) hst ht (b:=r-T) (by linarith only [hd]) (by linarith only [ht,hr.2]) eStart eEnd
    · intro u hu
      change y u=x (u+(r-T))
      rw [←he]
      exact actual_viterbo_foldedTrace_right T r x hx.2.1 (hd.trans hu.1.le)
    · intro u hu
      change actualViterboPeriodRotate T hT (r:AddCircle T) u=u+(r-T)
      rw [←he]
      exact actual_viterbo_period_rotate_real_wrap T hT r u
        ⟨by linarith only [hd,hu.1],by linarith only [hu.2,ht,hr.2]⟩
  by_cases hl : t≤d
  · exact left hs hst hl
  by_cases hr' : d≤s
  · exact right hr' hst ht
  have hsd : s≤d := (lt_of_not_ge hr').le
  have hdt : d≤t := (lt_of_not_ge hl).le
  have hInt₁ : IntervalIntegrable g volume s d :=
    actual_viterbo_integrated_velocity_intervalIntegrable J k T sf y hy hs hsd hd₁
  have hInt₂ : IntervalIntegrable g volume d t :=
    actual_viterbo_integrated_velocity_intervalIntegrable J k T sf y hy hd₀ hdt ht
  rw [←intervalIntegral.integral_add_adjacent_intervals hInt₁ hInt₂,←left hs hsd le_rfl,
    ←right le_rfl hdt ht]
  abel

#print axioms actual_viterbo_foldedTrace_continuousOn_period
#print axioms actual_viterbo_cyclic_integral_solution_translate
end CannasHarness.Smooth.Ch11ViterboActualCyclicIntegratedTimeShift
