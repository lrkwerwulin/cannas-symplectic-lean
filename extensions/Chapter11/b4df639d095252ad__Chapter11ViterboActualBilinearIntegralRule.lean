import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact integration by parts for two Bochner-integrable primitives.
The product rectangle splits into the two complementary triangles. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory

namespace CannasHarness.Smooth.Ch11ViterboActualBilinearIntegralRule

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem actual_bochner_bilinear_cross {a b : ℝ} (hab : a≤b) (B : E→L[ℝ]F→L[ℝ]G)
    (g : ℝ→E) (h : ℝ→F) (hg : IntervalIntegrable g volume a b)
    (hh : IntervalIntegrable h volume a b) :
    IntervalIntegrable (fun t=>B (g t) (∫ s in a..t,h s)) volume a b ∧
    IntervalIntegrable (fun t=>B (∫ s in a..t,g s) (h t)) volume a b ∧
    ((∫ t in a..b,B (g t) (∫ s in a..t,h s))+
        (∫ t in a..b,B (∫ s in a..t,g s) (h t))=
      B (∫ t in a..b,g t) (∫ t in a..b,h t)) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let tri : Set (ℝ×ℝ) := {p|p.2≤p.1}
  let K : ℝ×ℝ→G := fun p=>B (g p.1) (h p.2)
  let KL := tri.indicator K
  let KR := triᶜ.indicator K
  have hm : MeasurableSet tri := measurableSet_le measurable_snd measurable_fst
  have hK : Integrable K (μ.prod μ) :=
    hg.1.op_fst_snd (by fun_prop) ⟨‖B‖,B.le_opNorm₂⟩ hh.1
  have hKL : Integrable KL (μ.prod μ) := hK.indicator hm
  have hKR : Integrable KR (μ.prod μ) := hK.indicator hm.compl
  have HL (t : ℝ) (ht : t∈Ioc a b) :
      (∫ s,KL (t,s) ∂μ)=B (g t) (∫ s in a..t,h s) := by
    change (∫ s,(Iic t).indicator (fun s=>B (g t) (h s)) s ∂μ)=_
    rw [integral_indicator measurableSet_Iic]
    change (∫ s,B (g t) (h s) ∂(volume.restrict (Ioc a b)).restrict (Iic t))=_
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hset : Iic t ∩ Ioc a b = Ioc a t := by
      ext s
      constructor
      · intro h'
        exact ⟨h'.2.1,h'.1⟩
      · intro h'
        exact ⟨h'.2,⟨h'.1,h'.2.trans ht.2⟩⟩
    rw [hset,intervalIntegral.integral_of_le ht.1.le]
    exact (B (g t)).integral_comp_comm (hh.1.mono_set (Ioc_subset_Ioc le_rfl ht.2))
  have HR (t : ℝ) (ht : t∈Ioc a b) :
      (∫ s,KR (s,t) ∂μ)=B (∫ s in a..t,g s) (h t) := by
    have hsec : (fun s=>KR (s,t))=(Iio t).indicator (fun s=>B (g s) (h t)) := by
      funext s
      by_cases hs : s<t
      · have hnot : (s,t)∉tri := not_le.mpr hs
        simp [KR,K,hnot,hs]
      · have hmem : (s,t)∈tri := le_of_not_gt hs
        simp [KR,K,hmem,hs]
    rw [hsec,integral_indicator measurableSet_Iio]
    change (∫ s,B (g s) (h t) ∂(volume.restrict (Ioc a b)).restrict (Iio t))=_
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio t ∩ Ioc a b=Ioo a t := by
      ext s
      constructor
      · intro h'
        exact ⟨h'.2.1,h'.1⟩
      · intro h'
        exact ⟨h'.2,⟨h'.1,h'.2.le.trans ht.2⟩⟩
    rw [hset,←integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le ht.1.le]
    exact (B.flip (h t)).integral_comp_comm (hg.1.mono_set (Ioc_subset_Ioc le_rfl ht.2))
  have aeL : (fun t=>∫ s,KL (t,s) ∂μ) =ᵐ[μ] (fun t=>B (g t) (∫ s in a..t,h s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact HL t ht
  have aeR : (fun t=>∫ s,KR (s,t) ∂μ) =ᵐ[μ] (fun t=>B (∫ s in a..t,g s) (h t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact HR t ht
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hKL.integral_prod_left.congr aeL),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hKR.integral_prod_right.congr aeR),?_⟩
  have hl := (integral_prod KL hKL).trans (integral_congr_ae aeL)
  have hr := (integral_prod_symm KR hKR).trans (integral_congr_ae aeR)
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  rw [←hl,←hr,←integral_add hKL hKR]
  have hS : (fun p=>KL p+KR p)=K := by
    funext p
    by_cases hp : p∈tri <;> simp [KL,KR,hp]
  rw [hS]
  exact integral_prod_bilin B hg.1 hh.1

theorem actual_bochner_bilinear_boundary {a b : ℝ} (hab : a≤b) (B : E→L[ℝ]F→L[ℝ]G)
    (g : ℝ→E) (h : ℝ→F) (hg : IntervalIntegrable g volume a b)
    (hh : IntervalIntegrable h volume a b) (c : E) (d : F) :
    (∫ t in a..b,B (g t) (d+∫ s in a..t,h s))+
      (∫ t in a..b,B (c+∫ s in a..t,g s) (h t)) =
        B (c+∫ t in a..b,g t) (d+∫ t in a..b,h t)-B c d := by
  obtain ⟨hgQ,hPh,hCross⟩ := actual_bochner_bilinear_cross hab B g h hg hh
  have hgd : IntervalIntegrable (fun t=>B (g t) d) volume a b :=
    ⟨(B.flip d).integrable_comp hg.1,(B.flip d).integrable_comp hg.2⟩
  have hch : IntervalIntegrable (fun t=>B c (h t)) volume a b :=
    ⟨(B c).integrable_comp hh.1,(B c).integrable_comp hh.2⟩
  have hL :
      (∫ t in a..b,B (g t) (d+∫ s in a..t,h s)) =
        B (∫ t in a..b,g t) d + ∫ t in a..b,B (g t) (∫ s in a..t,h s) := by
    calc
      _ = ∫ t in a..b,B (g t) d+B (g t) (∫ s in a..t,h s) := by simp only [map_add]
      _ = _ := by
        rw [intervalIntegral.integral_add hgd hgQ]
        congr 1
        exact (B.flip d).intervalIntegral_comp_comm hg
  have hR :
      (∫ t in a..b,B (c+∫ s in a..t,g s) (h t)) =
        B c (∫ t in a..b,h t)+∫ t in a..b,B (∫ s in a..t,g s) (h t) := by
    calc
      _ = ∫ t in a..b,B c (h t)+B (∫ s in a..t,g s) (h t) := by simp only [map_add,add_apply]
      _ = _ := by
        rw [intervalIntegral.integral_add hch hPh]
        congr 1
        exact (B c).intervalIntegral_comp_comm hh
  rw [hL,hR]
  simp only [map_add,add_apply]
  rw [←hCross]
  abel

#print axioms actual_bochner_bilinear_cross
#print axioms actual_bochner_bilinear_boundary
end CannasHarness.Smooth.Ch11ViterboActualBilinearIntegralRule

