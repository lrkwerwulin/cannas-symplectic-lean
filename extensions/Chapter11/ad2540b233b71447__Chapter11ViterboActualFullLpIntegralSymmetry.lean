import CannasHarness.Chapter11ViterboActualBilinearIntegralRule
import CannasHarness.Chapter11ViterboActualLpIntegratedUnique
import CannasHarness.Chapter11ViterboActualPeriodicSymmetry

/-! The actual periodic inverse is symmetric in the real integral pairing
on the full native L² space, not only on smooth forcings. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualFullLpIntegralSymmetry
open Ch11ViterboActualBilinearIntegralRule Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpIntegratedODE
open Ch11ViterboActualLpIntegratedUnique Ch11ViterboActualPeriodicSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem actual_viterbo_continuousOn_to_memLp (T : ℝ) (x : ℝ→E)
    (hx : ContinuousOn x (Icc 0 T)) :
    MemLp x 2 (actualViterboPeriodMeasure T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hx.norm
  have hmeas : AEStronglyMeasurable x (actualViterboPeriodMeasure T) :=
    (hx.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine MemLp.of_bound hmeas C ?_
  change ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)),‖x t‖≤C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC (mem_image_of_mem _ (Ioc_subset_Icc_self ht))

theorem actual_viterbo_memLp_inner_integrable (T : ℝ) (f g : ℝ→E)
    (hf : MemLp f 2 (actualViterboPeriodMeasure T)) (hg : MemLp g 2 (actualViterboPeriodMeasure T)) :
    Integrable (fun t=>⟪f t,g t⟫) (actualViterboPeriodMeasure T) := by
  have hnorm : Integrable (fun t=>‖f t‖*‖g t‖) (actualViterboPeriodMeasure T) :=
    hf.norm.integrable_mul hg.norm
  exact hnorm.mono' (continuous_inner.comp_aestronglyMeasurable₂
    hf.aestronglyMeasurable hg.aestronglyMeasurable)
    (Eventually.of_forall fun t=>norm_inner_le_norm _ _)

variable [CompleteSpace E]

theorem actual_viterbo_cyclic_integral_pairing_boundary (J : E→L[ℝ]E) (k T : ℝ) (hT : 0≤T)
    (f g : ActualViterboLpForcing E T) (x y : ℝ→E)
    (hx : ActualViterboCyclicIntegralSolution J k T f x)
    (hy : ActualViterboCyclicIntegralSolution J k T g y) :
    let v := actualViterboIntegratedVelocity J k f x
    let w := actualViterboIntegratedVelocity J k g y
    (∫ t in (0:ℝ)..T,⟪v t,J (y t)⟫)+(∫ t in (0:ℝ)..T,⟪x t,J (w t)⟫)=0 := by
  let v := actualViterboIntegratedVelocity J k f x
  let w := actualViterboIntegratedVelocity J k g y
  let jw := fun u=>J (w u)
  let B : E→L[ℝ]E→L[ℝ]ℝ := innerSL ℝ
  have hv : IntervalIntegrable v volume 0 T :=
    actual_viterbo_integrated_velocity_intervalIntegrable J k T f x hx.1 le_rfl hT le_rfl
  have hw : IntervalIntegrable w volume 0 T :=
    actual_viterbo_integrated_velocity_intervalIntegrable J k T g y hy.1 le_rfl hT le_rfl
  have hjw : IntervalIntegrable jw volume 0 T :=
    ⟨J.integrable_comp hw.1,J.integrable_comp hw.2⟩
  have hxRep {u : ℝ} (hu : u∈Icc (0:ℝ) T) :
      x u=x 0+∫ t in (0:ℝ)..u,v t := by
    rw [←hx.2.2 0 u le_rfl hu.1 hu.2]
    abel
  have hyRep {u : ℝ} (hu : u∈Icc (0:ℝ) T) :
      J (y u)=J (y 0)+∫ t in (0:ℝ)..u,jw t := by
    have hwu : IntervalIntegrable w volume 0 u :=
      actual_viterbo_integrated_velocity_intervalIntegrable J k T g y hy.1 le_rfl hu.1 hu.2
    calc
      J (y u)=J (y 0+∫ t in (0:ℝ)..u,w t) := by
        rw [←hy.2.2 0 u le_rfl hu.1 hu.2]
        abel
      _=_ := by rw [map_add,J.intervalIntegral_comp_comm hwu]
  have hb := actual_bochner_bilinear_boundary hT B v jw hv hjw (x 0) (J (y 0))
  rw [←hxRep (right_mem_Icc.mpr hT),←hyRep (right_mem_Icc.mpr hT),hx.2.1,hy.2.1,sub_self] at hb
  have hL :
      (∫ t in (0:ℝ)..T,B (v t) (J (y 0)+∫ s in (0:ℝ)..t,jw s))=
        ∫ t in (0:ℝ)..T,⟪v t,J (y t)⟫ := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hT] at hu
    change B (v u) (J (y 0)+∫ s in (0:ℝ)..u,jw s)=_
    rw [←hyRep hu]
    rfl
  have hR :
      (∫ t in (0:ℝ)..T,B (x 0+∫ s in (0:ℝ)..t,v s) (jw t))=
        ∫ t in (0:ℝ)..T,⟪x t,J (w t)⟫ := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hT] at hu
    change B (x 0+∫ s in (0:ℝ)..u,v s) (jw u)=_
    rw [←hxRep hu]
    rfl
  rw [hL,hR] at hb
  exact hb

theorem actual_viterbo_full_native_Lp_integral_symmetric (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJiso : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (f g : ActualViterboLpForcing E T) :
    (∫ t in (0:ℝ)..T,⟪actualViterboPeriodicInverse J k T f t,g t⟫)=
      (∫ t in (0:ℝ)..T,⟪f t,actualViterboPeriodicInverse J k T g t⟫) := by
  let x := actualViterboPeriodicInverse J k T f
  let y := actualViterboPeriodicInverse J k T g
  let v := actualViterboIntegratedVelocity J k f x
  let w := actualViterboIntegratedVelocity J k g y
  have hx : ActualViterboCyclicIntegralSolution J k T f x :=
    (actual_viterbo_Lp_integrated_ode_exists_unique J hJ k T hT hn f).1
  have hy : ActualViterboCyclicIntegralSolution J k T g y :=
    (actual_viterbo_Lp_integrated_ode_exists_unique J hJ k T hT hn g).1
  have hxLp := actual_viterbo_continuousOn_to_memLp T x hx.1
  have hyLp := actual_viterbo_continuousOn_to_memLp T y hy.1
  have hvLp := actual_viterbo_integrated_velocity_memLp J k T f x hx.1
  have hwLp := actual_viterbo_integrated_velocity_memLp J k T g y hy.1
  have hj {u : ℝ→E} (hu : MemLp u 2 (actualViterboPeriodMeasure T)) :
      MemLp (fun t=>J (u t)) 2 (actualViterboPeriodMeasure T) :=
    hu.of_le_mul (J.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (Eventually.of_forall fun t=>J.le_opNorm (u t))
  have hi₁ : IntervalIntegrable (fun t=>⟪f t,y t⟫) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (actual_viterbo_memLp_inner_integrable T f y (Lp.memLp f) hyLp)
  have hi₂ : IntervalIntegrable (fun t=>⟪x t,g t⟫) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (actual_viterbo_memLp_inner_integrable T x g hxLp (Lp.memLp g))
  have hi₃ : IntervalIntegrable (fun t=>⟪v t,J (y t)⟫) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (actual_viterbo_memLp_inner_integrable T v _ hvLp (hj hyLp))
  have hi₄ : IntervalIntegrable (fun t=>⟪x t,J (w t)⟫) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (actual_viterbo_memLp_inner_integrable T x _ hxLp (hj hwLp))
  have hskew : ∀ u v,⟪J u,v⟫=-⟪u,J v⟫ :=
    actual_viterbo_complex_structure_skew J hJ hJiso
  suffices he :
      (∫ t in (0:ℝ)..T,⟪f t,y t⟫)-(∫ t in (0:ℝ)..T,⟪x t,g t⟫)=0 by
    exact (sub_eq_zero.mp he).symm
  rw [←intervalIntegral.integral_sub hi₁ hi₂]
  calc
    _=(∫ t in (0:ℝ)..T,⟪v t,J (y t)⟫+⟪x t,J (w t)⟫) := by
      apply intervalIntegral.integral_congr
      intro u _
      have hf' : -J (v u)+k•x u=f u := actual_viterbo_integrated_velocity_operator_eq J hJ k f x u
      have hg' : -J (w u)+k•y u=g u := actual_viterbo_integrated_velocity_operator_eq J hJ k g y u
      change ⟪f u,y u⟫-⟪x u,g u⟫=_
      rw [←hf',←hg']
      simp only [inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,
        real_inner_smul_left,real_inner_smul_right,hskew]
      ring
    _ = 0 := by
      rw [intervalIntegral.integral_add hi₃ hi₄]
      exact actual_viterbo_cyclic_integral_pairing_boundary J k T hT f g x y hx hy

#print axioms actual_viterbo_memLp_inner_integrable
#print axioms actual_viterbo_cyclic_integral_pairing_boundary
#print axioms actual_viterbo_full_native_Lp_integral_symmetric
end CannasHarness.Smooth.Ch11ViterboActualFullLpIntegralSymmetry

