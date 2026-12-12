import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A triangle Fubini proof of the product rule for a differentiable
operator curve and the actual Bochner primitive of an integrable forcing.
Unlike pointwise FTC for the primitive, this needs no a.e. differentiation theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory

namespace CannasHarness.Smooth.Ch11ViterboActualIntegrableProductRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exact integration by parts on the triangle a ≤ s ≤ t ≤ b.
The primitive only assumes Bochner integrability of g. -/
theorem actual_viterbo_triangle_fubini
    {a b : ℝ} (hab : a≤b) (A A' : ℝ→E→L[ℝ]E)
    (hA' : Continuous A') (hDer : ∀t,HasDerivAt A (A' t) t)
    (g : ℝ→E) (hg : IntervalIntegrable g volume a b) :
    (∫ t in a..b,A' t (∫ s in a..t,g s)) =
      (∫ s in a..b,(A b-A s) (g s)) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let tri : Set (ℝ×ℝ) := {p|p.2≤p.1}
  let kernel : ℝ×ℝ→E := tri.indicator (fun p=>A' p.1 (g p.2))
  have htri : MeasurableSet tri := measurableSet_le measurable_snd measurable_fst
  have hAg : Integrable (fun p : ℝ×ℝ=>A' p.1 (g p.2)) (μ.prod μ) :=
    (hA'.intervalIntegrable a b).1.op_fst_snd
      (op := fun (B : E→L[ℝ]E) x=>B x) (continuous_fst.clm_apply continuous_snd)
      ⟨1,fun B x=>by simpa only [one_mul] using B.le_opNorm x⟩ hg.1
  have hkernel : Integrable kernel (μ.prod μ) := hAg.indicator htri
  have hfibL (t : ℝ) (ht : t∈Ioc a b) :
      (∫ s, kernel (t,s) ∂μ)= A' t (∫ s in a..t,g s) := by
    change (∫ s,(Iic t).indicator (fun s=>A' t (g s)) s ∂μ)=_
    rw [MeasureTheory.integral_indicator measurableSet_Iic]
    change (∫ s,A' t (g s) ∂(volume.restrict (Ioc a b)).restrict (Iic t))=_
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hset : Iic t ∩ Ioc a b = Ioc a t := by
      ext s
      constructor
      · intro h
        exact ⟨h.2.1,h.1⟩
      · intro h
        exact ⟨h.2,⟨h.1,h.2.trans ht.2⟩⟩
    rw [hset,intervalIntegral.integral_of_le ht.1.le]
    exact (A' t).integral_comp_comm (hg.1.mono_set (Ioc_subset_Ioc le_rfl ht.2))
  have hfibR (s : ℝ) (hs : s∈Ioc a b) :
      (∫ t,kernel (t,s) ∂μ)=(A b-A s) (g s) := by
    change (∫ t,(Ici s).indicator (fun t=>A' t (g s)) t ∂μ)=_
    rw [MeasureTheory.integral_indicator measurableSet_Ici]
    change (∫ t,A' t (g s) ∂(volume.restrict (Ioc a b)).restrict (Ici s))=_
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hset : Ici s ∩ Ioc a b=Icc s b := by
      ext t
      constructor
      · intro h
        exact ⟨h.1,h.2.2⟩
      · intro h
        exact ⟨h.1,⟨hs.1.trans_le h.1,h.2⟩⟩
    rw [hset,integral_Icc_eq_integral_Ioc,
      ←ContinuousLinearMap.integral_apply (hA'.intervalIntegrable s b).1 (g s)]
    have hFund := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _=>hDer t) (hA'.intervalIntegrable s b)
    rw [intervalIntegral.integral_of_le hs.2] at hFund
    rw [hFund]
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  change (∫ t,A' t (∫ s in a..t,g s) ∂μ)=(∫ s,(A b-A s) (g s) ∂μ)
  calc
    _ = ∫ t, ∫ s,kernel (t,s) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hfibL t ht).symm
    _ = ∫ s, ∫ t,kernel (t,s) ∂μ ∂μ :=
      integral_integral_swap (f := fun t s=>kernel (t,s)) hkernel
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hfibR s hs

omit [CompleteSpace E] in
theorem actual_viterbo_continuous_operator_apply_integrable
    {a b : ℝ} (hab : a≤b) (A : ℝ→E→L[ℝ]E) (hA : Continuous A)
    (g : ℝ→E) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t=>A t (g t)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hA.norm.continuousOn
  have hmeas : AEStronglyMeasurable (fun t=>A t (g t)) (volume.restrict (Ioc a b)) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
      hA.aestronglyMeasurable hg.1.aestronglyMeasurable
  refine (hg.1.norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ((A t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC (mem_image_of_mem _ (Ioc_subset_Icc_self ht))) (norm_nonneg _))

theorem actual_viterbo_integrable_product_rule
    {a b : ℝ} (hab : a≤b) (A A' : ℝ→E→L[ℝ]E)
    (hA : Continuous A) (hA' : Continuous A') (hDer : ∀t,HasDerivAt A (A' t) t)
    (g : ℝ→E) (hg : IntervalIntegrable g volume a b) (c : E) :
    A b (c+∫ s in a..b,g s)-A a c =
      ∫ t in a..b,A' t (c+∫ s in a..t,g s)+A t (g t) := by
  let P : ℝ→E := fun t=>∫ s in a..t,g s
  have hP : ContinuousOn P (uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  have hA'P : IntervalIntegrable (fun t=>A' t (P t)) volume a b :=
    (hA'.continuousOn.clm_apply hP).intervalIntegrable
  have hA'c : IntervalIntegrable (fun t=>A' t c) volume a b :=
    (hA'.clm_apply continuous_const).intervalIntegrable a b
  have hAg := actual_viterbo_continuous_operator_apply_integrable hab A hA g hg
  have hvar := actual_viterbo_triangle_fubini hab A A' hA' hDer g hg
  have hfund : (∫ t in a..b,A' t c)=(A b-A a) c := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _=>hDer t) (hA'.intervalIntegrable a b)
    calc
      _ = (ContinuousLinearMap.apply ℝ E c) (∫ t in a..b,A' t) :=
        (ContinuousLinearMap.apply ℝ E c).intervalIntegral_comp_comm (hA'.intervalIntegrable a b)
      _ = _ := by rw [h]; rfl
  have hin : IntervalIntegrable (fun t=>(A b-A t) (g t)) volume a b :=
    actual_viterbo_continuous_operator_apply_integrable hab
      (fun t=>A b-A t) (continuous_const.sub hA) g hg
  change A b (c+P b)-A a c=∫ t in a..b,A' t (c+P t)+A t (g t)
  calc
    _=(A b-A a) c + A b (P b) := by rw [map_add,sub_apply]; abel
    _=(A b-A a) c + ∫ t in a..b,A b (g t) := by
      rw [(A b).intervalIntegral_comp_comm hg]
    _=(A b-A a) c + ∫ t in a..b,(A b-A t) (g t)+A t (g t) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      change A b (g t)=(A b-A t) (g t)+A t (g t)
      rw [sub_apply,sub_add_cancel]
    _=(∫ t in a..b,A' t c)+(∫ t in a..b,A' t (P t))+
        (∫ t in a..b,A t (g t)) := by
      rw [intervalIntegral.integral_add hin hAg,hfund,hvar]
      abel
    _ = _ := by
      rw [←intervalIntegral.integral_add hA'c hA'P,
        ←intervalIntegral.integral_add (hA'c.add hA'P) hAg]
      apply intervalIntegral.integral_congr
      intro t _
      change A' t c+A' t (P t)+A t (g t)=A' t (c+P t)+A t (g t)
      rw [map_add]

#print axioms actual_viterbo_triangle_fubini
#print axioms actual_viterbo_integrable_product_rule
end CannasHarness.Smooth.Ch11ViterboActualIntegrableProductRule

