import CannasHarness.Chapter11HoferNativeActualCayleyBoundaryWindowLimits
import CannasHarness.Chapter11HoferNativeCayleyBoundaryPhysicalLocalization

/-! The lost original contact action is obtained by two *actual*
limits: for each positive Cayley weight and physical localization
radius first take the original row limit, then the physical radius
to zero. Only after this may the Cayley parameter go to infinity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25500000
set_option synthInstance.maxHeartbeats 1550000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "χ" => nativeHoferPhysicalAtomTest

theorem native_hofer_fixed_physical_atom_test_integrals_tendsto
    (ν : Measure P) [IsFiniteMeasure ν] (p : P) :
    Tendsto (fun δ=>∫ x,χ p δ x ∂ν) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (ν.real {p})) := by
  let η := 𝓝[Ioi (0:ℝ)] 0
  let D : Set P := {p}
  let f := D.indicator (fun _=>(1:ℝ))
  have hPos : ∀ᶠ δ in η,0<δ := self_mem_nhdsWithin
  have hMeas : MeasurableSet D := measurableSet_singleton _
  have he : (∫ x,f x ∂ν)=ν.real {p} := by
    rw [show f=D.indicator (fun _=>(1:ℝ)) from rfl,integral_indicator hMeas,setIntegral_const,
      smul_eq_mul,mul_one]
  rw [←he]
  refine tendsto_integral_filter_of_dominated_convergence (μ:=ν) (l:=η)
    (fun _=>1) ?_ ?_ (integrable_const _) ?_
  · exact hPos.mono fun δ hδ=>(native_hofer_physical_atom_test_data p hδ).1.aestronglyMeasurable
  · filter_upwards [hPos] with δ hδ
    exact Eventually.of_forall fun x=>by
      have hh := (native_hofer_physical_atom_test_data p hδ).2 x
      rw [Real.norm_of_nonneg hh.1]
      exact hh.2.1
  · refine Eventually.of_forall fun x=>?_
    by_cases hx : x=p
    · subst x
      have hOne : Tendsto (fun _ : ℝ=>(1:ℝ)) η (𝓝 (f p)) := by
        have h : f p=1 := by simp [f,D]
        rw [h]
        exact tendsto_const_nhds
      exact hOne.congr (fun δ=>by simp [nativeHoferPhysicalAtomTest])
    · have hD : 0<dist x p := dist_pos.mpr hx
      have hSmall : ∀ᶠ δ in η,δ<dist x p := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hD)
      have hE : (fun _ : ℝ=>(0:ℝ))=ᶠ[η] fun δ=>χ p δ x := by
        filter_upwards [hPos,hSmall] with δ hδ hS
        change 0=max 0 (1-dist x p/δ)
        have hR : 1≤dist x p/δ := (le_div_iff₀ hδ).mpr (by simpa only [one_mul] using hS.le)
        rw [max_eq_left (by linarith)]
      simpa only [f,D,indicator_of_notMem (show x∉({p}:Set P) by simpa only [mem_singleton_iff] using hx)]
        using (tendsto_const_nhds (x:=(0:ℝ))).congr' hE

local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_moving_Cayley_original_boundary_loss_limits
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (hScale : Tendsto ρ atTop (𝓝 0))
    (p : P) (hCenter : Tendsto (fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) 0)
      atTop (𝓝 p))
    (ν : Measure P) [IsFiniteMeasure ν]
    (hWeak : nativeHoferCircleActionWeakLimit
      (fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection n)
        (nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n)))) ν)
    (m : ℝ→ℝ) (e : ℝ)
    (hM : ∀ R>0,Tendsto (fun n=>∫ x,nativeHoferOriginalCayleyHarmonicWindow r (ρ n)
      (nativeCayleyRadialDir (b n)) R x ∂(nativeHoferOriginalCircleContactMeasure α (F.projection n)
        (nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n))))) atTop (𝓝 (m R)))
    (hE : Tendsto m atTop (𝓝 e)) :
    let q := fun n=>nativeCayleyRadialDir (b n)
    let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection n) (nativeHoferOriginalCayleySeamArc r (ρ n) (q n))
    let f := fun R n=>nativeHoferOriginalCayleyHarmonicWindow r (ρ n) (q n) R
    let A := ν.real {p}
    (∀ R>0,∀ δ>0,
      Tendsto (fun n=>∫ x,χ p δ x*(1-f R n x) ∂(μ n)) atTop (𝓝 ((∫ x,χ p δ x ∂ν)-m R))) ∧
    (∀ R : ℝ,Tendsto (fun δ=>(∫ x,χ p δ x ∂ν)-m R) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (A-m R))) ∧
    Tendsto (fun R=>A-m R) atTop (𝓝 (A-e)) := by
  let q := fun n=>nativeCayleyRadialDir (b n)
  let T := fun n=>nativeCayleyDiskChart r (ρ n) (q n)
  let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection n) (nativeHoferOriginalCayleySeamArc r (ρ n) (q n))
  let f := fun R n=>nativeHoferOriginalCayleyHarmonicWindow r (ρ n) (q n) R
  let C := nativeFixedCharacteristicContactArea α ι K
  obtain ⟨hC,_hCfin,hBudget⟩ := actual_native_bishop_fixed_angle_and_circle_total_common_finite_budget
    F hr hα hX hJJ hPos hO hι hK hKO
  have hMCap (n : ℕ) : μ n univ≤ENNReal.ofReal C := (hBudget n (b n) (ρ n) (hρ n)).2.2.2.2.1
  have hRCap (n : ℕ) : (μ n).real univ≤C := by
    have hC₀ : 0≤C := hC
    rw [←ENNReal.toReal_ofReal hC₀]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMCap n)
  let A := ν.real {p}
  refine ⟨?_,fun R=>(native_hofer_fixed_physical_atom_test_integrals_tendsto ν p).sub_const (m R),
    (tendsto_const_nhds (x:=A)).sub hE⟩
  intro R hR δ hδ
  let d := fun n=>(2*ρ n*R+dist (T n 0) p)/δ
  have hErr : Tendsto (fun n=>d n*C) atTop (𝓝 0) := by
    have hD : Tendsto (fun n=>dist (T n 0) p) atTop (𝓝 0) := by
      simpa only [dist_self] using hCenter.dist (tendsto_const_nhds (x:=p))
    have hc : Tendsto (fun n=>2*ρ n*R) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using (hScale.const_mul 2).mul (tendsto_const_nhds (x:=R))
    simpa only [d,zero_add,zero_div,zero_mul] using ((hc.add hD).div_const δ).mul (tendsto_const_nhds (x:=C))
  have hData (n : ℕ) (hN : nativeCayleyScale r (ρ n)*R<1) :
      ∀ᵐ x ∂(μ n),0≤f R n x ∧ f R n x≤1 ∧ (1-χ p δ x)*f R n x≤d n :=
    actual_native_bishop_moving_Cayley_window_source_ae F hr hα hX hJJ hPos (b n) p (hρ n) hR hδ hN n
  obtain ⟨hχ,hχB⟩ := native_hofer_physical_atom_test_data p hδ
  have hValid := native_hofer_cayley_scale_window_eventually_valid (r:=r) hScale R
  let Efun := fun n=>∫ x,(1-χ p δ x)*f R n x ∂(μ n)
  have hEL : Tendsto Efun atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε=>?_
    filter_upwards [hValid,hErr.eventually (Iio_mem_nhds hε)] with n hn hεn
    letI : IsFiniteMeasure (μ n) := ⟨(hMCap n).trans_lt ENNReal.ofReal_lt_top⟩
    have hAE : ∀ᵐ x ∂(μ n),‖(1-χ p δ x)*f R n x‖≤d n := by
      filter_upwards [hData n hn] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (hχB x).2.1) hx.1)]
      exact hx.2.2
    have hd : 0≤d n := div_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hρ n).le) hR.le) dist_nonneg) hδ.le
    rw [dist_zero_right]
    exact ((norm_integral_le_of_norm_le_const hAE).trans (mul_le_mul_of_nonneg_left (hRCap n) hd)).trans_lt hεn
  have hχWeak := hWeak (χ p δ) hχ (fun x=>(hχB x).1) (fun x=>(hχB x).2.1)
  have hAll : Tendsto (fun n=>(∫ x,χ p δ x ∂(μ n))-(∫ x,f R n x ∂(μ n))+Efun n)
      atTop (𝓝 ((∫ x,χ p δ x ∂ν)-m R)) := by
    simpa only [add_zero] using (hχWeak.sub (hM R hR)).add hEL
  refine hAll.congr' ?_
  filter_upwards [hValid] with n hn
  letI : IsFiniteMeasure (μ n) := ⟨(hMCap n).trans_lt ENNReal.ofReal_lt_top⟩
  have hf : Continuous (f R n) :=
    (native_hofer_original_cayley_window_continuous_harmonic_data hr (hρ n) hR
      (native_cayley_radial_dir_unit (b n)) hn).1
  have hI : Integrable (χ p δ) (μ n) := (integrable_const (1:ℝ)).mono' hχ.aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (hχB x).1]; exact (hχB x).2.1)
  have hIf : Integrable (f R n) (μ n) := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    ((hData n hn).mono fun x hx=>by rw [Real.norm_of_nonneg hx.1]; exact hx.2.1)
  have hIE : Integrable (fun x=>(1-χ p δ x)*f R n x) (μ n) :=
    (integrable_const (d n)).mono' ((continuous_const.sub hχ).mul hf).aestronglyMeasurable
      ((hData n hn).mono fun x hx=>by
        rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (hχB x).2.1) hx.1)]
        exact hx.2.2)
  change (∫ x,χ p δ x ∂(μ n))-(∫ x,f R n x ∂(μ n))+(∫ x,(1-χ p δ x)*f R n x ∂(μ n))=
    ∫ x,χ p δ x*(1-f R n x) ∂(μ n)
  rw [←integral_sub hI hIf]
  change (∫ x,(χ p δ-f R n) x ∂(μ n))+(∫ x,(1-χ p δ x)*f R n x ∂(μ n))=
    ∫ x,χ p δ x*(1-f R n x) ∂(μ n)
  rw [←integral_add (hI.sub hIf) hIE]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by simp only [Pi.sub_apply]; ring

#print axioms native_hofer_fixed_physical_atom_test_integrals_tendsto
#print axioms actual_native_bishop_moving_Cayley_original_boundary_loss_limits
end CannasHarness.Smooth.Ch11HoferNativeBubble
