import CannasHarness.Chapter11HoferNativePeriodicEndSlabGradientDecay

/-! Select actual late rows with joint horizontal loss and genuine
signed Reeb-speed error tending to zero in literal L¹. No C¹
compactness or derivative bounds are assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel

theorem native_unit_slab_exists_small_row (g : P→ℝ) (r ε : ℝ) (hε : 0<ε)
    (hg : ContinuousOn g (nativeCoordinateSlab r (r+1))) :
    ∃ x∈Icc r (r+1),(∫ t in (0:ℝ)..1,g (x,t))≤nativeCoordinateSlabIntegral g r (r+1)+ε := by
  by_contra! h
  have hr : r≤r+1 := by linarith
  have hI := native_slab_row_integral_intervalIntegrable g r (r+1) hr hg
  have hT := intervalIntegral.integral_mono_on (μ:=volume) hr
    (intervalIntegrable_const (c:=nativeCoordinateSlabIntegral g r (r+1)+ε)) hI
    (fun x hx=>(h x hx).le)
  rw [intervalIntegral.integral_const,show (r+1)-r=1 by ring,one_smul,
    ←native_coordinate_slab_integral_iterated g r (r+1) hr hg] at hT
  linarith

private theorem native_interval_sqrt_L1_vanishes (G : ℕ→ℝ→ℝ)
    (hGC : ∀ n,Continuous (G n)) (hG0 : ∀ n,∀ t∈Icc (0:ℝ) 1,0≤G n t)
    (hG : Tendsto (fun n=>∫ t in (0:ℝ)..1,G n t) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ t in (0:ℝ)..1,Real.sqrt (G n t)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Eventually.of_forall (fun n=>hx.trans_le (intervalIntegral.integral_nonneg_of_forall zero_le_one
      (fun _=>Real.sqrt_nonneg _)))
  · intro ε hε
    let d := ε/2
    have hd : 0<d := half_pos hε
    filter_upwards [(tendsto_order.1 hG).2 (ε^2) (sq_pos_of_pos hε)] with n hn
    have hS (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : Real.sqrt (G n t)≤d+G n t/(4*d) := by
      have hh := sq_nonneg (Real.sqrt (G n t)-2*d)
      have he := Real.sq_sqrt (hG0 n t ht)
      have hq : Real.sqrt (G n t)-d≤G n t/(4*d) := by
        apply (le_div_iff₀ (show 0<4*d by positivity)).mpr
        nlinarith only [hh,he]
      linarith
    have hR : Continuous (fun t : ℝ=>d+G n t/(4*d)) :=
      continuous_const.add ((hGC n).div_const _)
    have hB := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
      ((Real.continuous_sqrt.comp (hGC n)).intervalIntegrable _ _) (hR.intervalIntegrable _ _) hS
    rw [intervalIntegral.integral_add intervalIntegrable_const (((hGC n).intervalIntegrable _ _).div_const (4*d)),
      intervalIntegral.integral_const,sub_zero,one_smul,intervalIntegral.integral_div] at hB
    have hD := div_lt_div_of_pos_right hn (show 0<4*d by positivity)
    have hE : d+ε^2/(4*d)=ε := by dsimp [d]; field_simp; norm_num
    exact hB.trans_lt (hE ▸ (add_lt_add_right hD d))

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_finite_hofer_periodic_end_selected_native_L1_velocity
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t)) :
    let H := nativeHalfHorizontalDensity α R J F.u
    ∃ (L : ℝ) (s : ℕ→ℝ),0<L ∧ (∀ n,0<s n) ∧ Tendsto s atTop atTop ∧
      Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      Tendsto (fun n=>∫ t in (0:ℝ)..1,|nativeCylinderPartial F.a domainS (s n,t)-L|) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ t in (0:ℝ)..1,|nativeCylinderPartial F.a domainT (s n,t)|) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ t in (0:ℝ)..1,H (s n,t)) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ t in (0:ℝ)..1,Real.sqrt (H (s n,t))) atTop (𝓝 0) := by
  let H := nativeHalfHorizontalDensity α R J F.u
  obtain ⟨L,hL,hAct,hE0⟩ :=
    actual_finite_hofer_periodic_positive_end_slab_gradient_L1 α hα R hR J F hJ hSeam hPer hE hEscape
  let B := nativeHalfPositiveEndSpeedError F.a H L
  let E0 := fun r : ℝ=>nativeCoordinateSlabIntegral B r (r+1)
  let δ := fun n : ℕ=>1/((n:ℝ)+1)
  let r := fun n : ℕ=>(n:ℝ)+2
  have hH (z : P) (hz : z∈hoferOpenHalfPlane) : nativeCylinderLaplacian F.a z=H z :=
    actual_hofer_longitudinal_poisson_eq_horizontal_density α hα R hR J F z hz
  have hHC : ContinuousOn H hoferOpenHalfPlane :=
    (native_cylinder_laplacian_smoothOn F.a F.smooth_a).continuousOn.congr (fun z hz=>(hH z hz).symm)
  have hHN (x t : ℝ) (hx : 0<x) : 0≤H (x,t) :=
    (hH (x,t) ⟨hx,mem_univ _⟩) ▸
      actual_hofer_longitudinal_laplacian_nonnegative α hα R hR J F hJ (x,t) ⟨hx,mem_univ _⟩
  have hAC : ContinuousOn (nativeCylinderPartial F.a domainS) hoferOpenHalfPlane :=
    (nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainS).continuousOn
  have hAC' : ContinuousOn (nativeCylinderPartial F.a domainT) hoferOpenHalfPlane :=
    (nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainT).continuousOn
  have hBC : ContinuousOn B hoferOpenHalfPlane :=
    (((hAC.sub continuousOn_const).abs).add hAC'.abs).add hHC
  have hX (n : ℕ) : ∃ x∈Icc (r n) (r n+1),(∫ t in (0:ℝ)..1,B (x,t))≤E0 (r n)+δ n :=
    native_unit_slab_exists_small_row B (r n) (δ n) (by dsimp [δ]; positivity)
      (hBC.mono (native_coordinate_slab_mem_halfPlane _ _ (by dsimp [r]; positivity)))
  choose s hs hB using hX
  have hs0 (n : ℕ) : 0<s n := (show 0<r n by dsimp [r]; positivity).trans_le (hs n).1
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.2
    intro A
    exact ((tendsto_atTop.1 tendsto_natCast_atTop_atTop) A).mono (fun n hn=>by dsimp [r]; linarith)
  have hLate : Tendsto s atTop atTop := tendsto_atTop_mono (fun n=>(hs n).1) hr
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n=>E0 (r n)+δ n) atTop (𝓝 0) := by
    have h0 : Tendsto E0 atTop (𝓝 0) := hE0
    have hh := (h0.comp hr).add hδ
    change Tendsto (fun n=>E0 (r n)+δ n) atTop (𝓝 ((0:ℝ)+0)) at hh
    rwa [add_zero] at hh
  let G1 := fun n t=>|nativeCylinderPartial F.a domainS (s n,t)-L|
  let G2 := fun n t=>|nativeCylinderPartial F.a domainT (s n,t)|
  let G3 := fun n t=>H (s n,t)
  have h1C (n : ℕ) : Continuous (G1 n) :=
    ((hAC.sub continuousOn_const).abs).comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨hs0 n,mem_univ _⟩)
  have h2C (n : ℕ) : Continuous (G2 n) :=
    hAC'.abs.comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨hs0 n,mem_univ _⟩)
  have h3C (n : ℕ) : Continuous (G3 n) :=
    hHC.comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨hs0 n,mem_univ _⟩)
  have hBN (n : ℕ) (t : ℝ) : 0≤G3 n t := hHN (s n) t (hs0 n)
  have hBS (n : ℕ) :
      (∫ t in (0:ℝ)..1,G1 n t)+(∫ t in (0:ℝ)..1,G2 n t)+(∫ t in (0:ℝ)..1,G3 n t)≤E0 (r n)+δ n := by
    have hi1 := (h1C n).intervalIntegrable (μ:=volume) (0:ℝ) 1
    have hi2 := (h2C n).intervalIntegrable (μ:=volume) (0:ℝ) 1
    have hi3 := (h3C n).intervalIntegrable (μ:=volume) (0:ℝ) 1
    have h := hB n
    change (∫ t in (0:ℝ)..1,G1 n t+G2 n t+G3 n t)≤_ at h
    rwa [intervalIntegral.integral_add (hi1.add hi2) hi3,intervalIntegral.integral_add hi1 hi2] at h
  have hn1 (n : ℕ) : 0≤∫ t in (0:ℝ)..1,G1 n t := intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _=>abs_nonneg _)
  have hn2 (n : ℕ) : 0≤∫ t in (0:ℝ)..1,G2 n t := intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _=>abs_nonneg _)
  have hn3 (n : ℕ) : 0≤∫ t in (0:ℝ)..1,G3 n t := intervalIntegral.integral_nonneg_of_forall zero_le_one (hBN n)
  have h1 : Tendsto (fun n=>∫ t in (0:ℝ)..1,G1 n t) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hn1
      (fun n=>by linarith [hBS n,hn2 n,hn3 n])
  have h2 : Tendsto (fun n=>∫ t in (0:ℝ)..1,G2 n t) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hn2
      (fun n=>by linarith [hBS n,hn1 n,hn3 n])
  have h3 : Tendsto (fun n=>∫ t in (0:ℝ)..1,G3 n t) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hn3
      (fun n=>by linarith [hBS n,hn1 n,hn2 n])
  exact ⟨L,s,hL,hs0,hLate,hAct,h1,h2,h3,native_interval_sqrt_L1_vanishes G3 h3C (fun n t _=>hBN n t) h3⟩

#print axioms native_unit_slab_exists_small_row
#print axioms actual_finite_hofer_periodic_end_selected_native_L1_velocity
end CannasHarness.Smooth.Ch11HoferEnergy
