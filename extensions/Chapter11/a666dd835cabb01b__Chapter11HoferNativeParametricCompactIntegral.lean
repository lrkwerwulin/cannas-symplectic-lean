import CannasHarness.Chapter11HoferNativeRadialJets
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Scalar differentiation of a compact interval integral over an
arbitrary open first-coordinate domain. Uniform local integrable
domination is constructed from the actual derivative on a rectangle. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
noncomputable section
open scoped ContDiff Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy

theorem native_open_compact_interval_integral_hasDerivAt
    (U : Set ℝ) (hU : IsOpen U) (f g : ℝ×ℝ→ℝ)
    (hf : ContinuousOn f (U×ˢ (univ:Set ℝ))) (hg : ContinuousOn g (U×ˢ (univ:Set ℝ)))
    (hD : ∀ x∈U,∀ t : ℝ,HasDerivAt (fun y : ℝ=>f (y,t)) (g (x,t)) x)
    (c d x : ℝ) (hcd : c≤d) (hx : x∈U) :
    HasDerivAt (fun y : ℝ=>∫ t in c..d,f (y,t)) (∫ t in c..d,g (x,t)) x := by
  let μ := (volume : Measure ℝ).restrict (Ioc c d)
  obtain ⟨ε,hε,hWide⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let V := Ioo (x-ε/2) (x+ε/2)
  let K := Icc (x-ε/2) (x+ε/2) ×ˢ Icc c d
  have hSub (y : ℝ) (hy : y∈Icc (x-ε/2) (x+ε/2)) : y∈U := by
    apply hWide
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKn : K.Nonempty := ⟨(x,c),⟨⟨by linarith,by linarith⟩,⟨le_rfl,hcd⟩⟩⟩
  have hKU : K⊆U×ˢ (univ:Set ℝ) := fun z hz=>⟨hSub z.1 hz.1,mem_univ z.2⟩
  obtain ⟨p,_,hP⟩ := hK.exists_isMaxOn hKn ((hg.mono hKU).norm)
  have hV : V∈𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hcF (y : ℝ) (hy : y∈U) : Continuous (fun t : ℝ=>f (y,t)) :=
    hf.comp_continuous (continuous_const.prodMk continuous_id) (fun t=>⟨hy,mem_univ t⟩)
  have hcG (y : ℝ) (hy : y∈U) : Continuous (fun t : ℝ=>g (y,t)) :=
    hg.comp_continuous (continuous_const.prodMk continuous_id) (fun t=>⟨hy,mem_univ t⟩)
  have hFM : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (fun t : ℝ=>f (y,t)) μ :=
    mem_of_superset (hU.mem_nhds hx) (fun y hy=>(hcF y hy).aestronglyMeasurable)
  have hIF : Integrable (fun t : ℝ=>f (x,t)) μ := ((hcF x hx).intervalIntegrable (μ:=volume) c d).1
  have hMG : AEStronglyMeasurable (fun t : ℝ=>g (x,t)) μ := (hcG x hx).aestronglyMeasurable
  have hDom : ∀ᵐ t ∂μ,∀ y∈V,‖g (y,t)‖≤‖g p‖ := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact Eventually.of_forall (fun t ht y hy=>hP (show (y,t)∈K from
      ⟨Ioo_subset_Icc_self hy,Ioc_subset_Icc_self ht⟩))
  have hID : Integrable (fun _ : ℝ=>‖g p‖) μ :=
    (intervalIntegrable_const (μ:=volume) (a:=c) (b:=d) (c:=‖g p‖)).1
  have hDG : ∀ᵐ t ∂μ,∀ y∈V,HasDerivAt (fun z : ℝ=>f (z,t)) (g (y,t)) y :=
    Eventually.of_forall (fun t y hy=>hD y (hSub y (Ioo_subset_Icc_self hy)) t)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    hV hFM hIF hMG hDom hID hDG
  simp_rw [intervalIntegral.integral_of_le hcd]
  exact h.2

#print axioms native_open_compact_interval_integral_hasDerivAt
end CannasHarness.Smooth.Ch11HoferEnergy
