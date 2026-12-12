import CannasHarness.Chapter11HoferNativePositiveActionSlabSpeed
import CannasHarness.Chapter11HoferNativeSelectedL1VelocitySlices

/-! Select actual late closed rows with vanishing signed speed error
and horizontal length control, without any upward escape premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel

theorem native_unit_interval_nonnegative_sqrt_vanishing
    (G : ℕ→ℝ→ℝ) (hC : ∀ n,Continuous (G n)) (hN : ∀ n t,0≤G n t)
    (hG : Tendsto (fun n=>∫ t in (0:ℝ)..1,G n t) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ t in (0:ℝ)..1,Real.sqrt (G n t)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · exact fun b hb=>Eventually.of_forall (fun n=>hb.trans_le
      (intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _=>Real.sqrt_nonneg _)))
  · intro ε hε
    filter_upwards [(tendsto_order.1 hG).2 (ε^2) (sq_pos_of_pos hε)] with n hn
    have hP (t : ℝ) : Real.sqrt (G n t)≤(G n t+ε^2)/(2*ε) := by
      apply (le_div_iff₀ (by positivity : 0<2*ε)).mpr
      nlinarith only [sq_nonneg (Real.sqrt (G n t)-ε),Real.sq_sqrt (hN n t)]
    have hI := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
      ((Real.continuous_sqrt.comp (hC n)).intervalIntegrable _ _)
      ((((hC n).add continuous_const).div_const _).intervalIntegrable _ _) (fun t _=>hP t)
    rw [intervalIntegral.integral_div] at hI
    simp only [Pi.add_apply,Function.comp_def] at hI
    rw [intervalIntegral.integral_add ((hC n).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,one_smul] at hI
    have hLt : (∫ t in (0:ℝ)..1,G n t)+ε^2<ε^2+ε^2 := by linarith
    have hD := div_lt_div_of_pos_right hLt (by positivity : 0<2*ε)
    have he : (ε^2+ε^2)/(2*ε)=ε := by field_simp; ring
    exact hI.trans_lt (hD.trans_eq he)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_finite_hofer_one_positive_action_row_selected_speed
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (r₀ : ℝ) (hr₀ : 0<r₀) (hPos : 0<nativeHalfSliceAction α F.u r₀) :
    let H := nativeHalfHorizontalDensity α R J F.u
    ∃ (L : ℝ) (s : ℕ→ℝ),nativeHalfSliceAction α F.u r₀≤L ∧
      Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧ (∀ n,0<s n) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun n=>∫ t in (0:ℝ)..1,|nativeCylinderPartial F.a domainS (s n,t)-L|) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ t in (0:ℝ)..1,Real.sqrt (H (s n,t))) atTop (𝓝 0) := by
  let H := nativeHalfHorizontalDensity α R J F.u
  obtain ⟨L,hL,hAct,hS⟩ :=
    actual_finite_hofer_one_positive_action_row_signed_speed_slab α hα R hR J F hJ hSeam hPer hE r₀ hr₀ hPos
  let B := nativeHalfSignedSpeedAndArea F.a H L
  let I := fun r : ℝ=>nativeCoordinateSlabIntegral B r (r+1)
  let r := fun n : ℕ=>(n:ℝ)+2
  let δ := fun n : ℕ=>1/((n:ℝ)+1)
  have hPo (z : P) (hz : z∈hoferOpenHalfPlane) : nativeCylinderLaplacian F.a z=H z :=
    actual_hofer_longitudinal_poisson_eq_horizontal_density α hα R hR J F z hz
  have hHC : ContinuousOn H hoferOpenHalfPlane :=
    (native_cylinder_laplacian_smoothOn F.a F.smooth_a).continuousOn.congr (fun z hz=>(hPo z hz).symm)
  have hHN (z : P) (hz : z∈hoferOpenHalfPlane) : 0≤H z :=
    (hPo z hz) ▸ actual_hofer_longitudinal_laplacian_nonnegative α hα R hR J F hJ z hz
  have hAC := ((nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainS).continuousOn.sub
    (continuousOn_const (c:=L))).abs
  have hBC : ContinuousOn B hoferOpenHalfPlane := hAC.add hHC
  have hr0 (n : ℕ) : 0<r n := by dsimp [r]; positivity
  have hX (n : ℕ) : ∃ x∈Icc (r n) (r n+1),(∫ t in (0:ℝ)..1,B (x,t))≤I (r n)+δ n :=
    native_unit_slab_exists_small_row B (r n) (δ n) (by dsimp [δ]; positivity)
      (hBC.mono (native_coordinate_slab_mem_halfPlane _ _ (hr0 n)))
  choose s hs hB using hX
  have hs0 (n : ℕ) : 0<s n := (hr0 n).trans_le (hs n).1
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.2
    intro c
    exact ((tendsto_atTop.1 tendsto_natCast_atTop_atTop) c).mono (fun n hn=>by dsimp [r]; linarith)
  have hLate : Tendsto s atTop atTop := tendsto_atTop_mono (fun n=>(hs n).1) hr
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hUp : Tendsto (fun n=>I (r n)+δ n) atTop (𝓝 0) := by
    have hI : Tendsto I atTop (𝓝 0) := hS
    simpa only [add_zero,Function.comp_def] using (hI.comp hr).add hδ
  let X := fun n t=>|nativeCylinderPartial F.a domainS (s n,t)-L|
  let G := fun n t=>H (s n,t)
  have hXC (n : ℕ) : Continuous (X n) :=
    hAC.comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨hs0 n,mem_univ _⟩)
  have hGC (n : ℕ) : Continuous (G n) :=
    hHC.comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨hs0 n,mem_univ _⟩)
  have hGN (n : ℕ) (t : ℝ) : 0≤G n t := hHN (s n,t) ⟨hs0 n,mem_univ _⟩
  have hN1 (n : ℕ) : 0≤∫ t in (0:ℝ)..1,X n t :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _=>abs_nonneg _)
  have hN2 (n : ℕ) : 0≤∫ t in (0:ℝ)..1,G n t :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one (hGN n)
  have hU (n : ℕ) : (∫ t in (0:ℝ)..1,X n t)+(∫ t in (0:ℝ)..1,G n t)≤I (r n)+δ n := by
    have h := hB n
    change (∫ t in (0:ℝ)..1,X n t+G n t)≤_ at h
    rwa [intervalIntegral.integral_add ((hXC n).intervalIntegrable _ _) ((hGC n).intervalIntegrable _ _)] at h
  have hX0 : Tendsto (fun n=>∫ t in (0:ℝ)..1,X n t) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp hN1
      (fun n=>by linarith [hU n,hN2 n])
  have hG0 : Tendsto (fun n=>∫ t in (0:ℝ)..1,G n t) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp hN2
      (fun n=>by linarith [hU n,hN1 n])
  exact ⟨L,s,hL,hAct,hs0,hLate,hX0,native_unit_interval_nonnegative_sqrt_vanishing G hGC hGN hG0⟩

#print axioms native_unit_interval_nonnegative_sqrt_vanishing
#print axioms actual_finite_hofer_one_positive_action_row_selected_speed
end CannasHarness.Smooth.Ch11HoferEnergy
