import CannasHarness.Chapter11HoferNativeExhaustedSameLimitAreaBelowAtom

/-! Ordered local defect limits for an actual nonnegative measure
family. At a fixed exhaustion window remove its actual image, then
take the row liminf and limsup, then shrink the physical ball.
Continuous tests see the same value times evaluation at that source
point. No ordinary row limit on a fixed ball is presumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 27000000
set_option synthInstance.maxHeartbeats 1350000
noncomputable section
open Set Filter Function MeasureTheory Metric Topology
open scoped Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel

private theorem native_hofer_local_defect_measure_test_error
    (μ : Measure P) [IsFiniteMeasure μ] {C : ℝ} (hCap : μ.real univ≤C)
    {V : Set P} (hV : MeasurableSet V) (f : P→ℝ) (hf : Continuous f)
    (a τ : ℝ) (hτ : 0≤τ) (hNear : ∀ x∈V,|f x-a|≤τ) :
    |(∫ x in V,f x ∂μ)-a*μ.real V|≤τ*C := by
  let d := fun x=>f x-a
  have hCont : Continuous d := hf.sub continuous_const
  have hConst : IntegrableOn (fun _ : P=>τ) V μ := integrableOn_const (measure_ne_top _ _)
  have hI : IntegrableOn d V μ := hConst.mono' hCont.aestronglyMeasurable
    ((ae_restrict_iff' hV).mpr (Eventually.of_forall (fun x hx=>by
      change ‖d x‖≤τ
      rw [Real.norm_eq_abs]
      exact hNear x hx)))
  have hIa : IntegrableOn (fun _ : P=>a) V μ := integrableOn_const (measure_ne_top _ _)
  have hBnd : (∫ x in V,‖d x‖ ∂μ)≤τ*μ.real V := by
    have h := setIntegral_mono_on hI.norm hConst hV (fun x hx=>by
      rw [Real.norm_eq_abs]
      exact hNear x hx)
    rwa [setIntegral_const,smul_eq_mul,mul_comm] at h
  have hValue : (∫ x in V,f x ∂μ)=(∫ x in V,d x ∂μ)+a*μ.real V := by
    rw [show f=(fun x=>d x+a) from funext (fun x=>(sub_add_cancel (f x) a).symm),
      integral_add hI hIa,setIntegral_const,smul_eq_mul,mul_comm (μ.real V) a]
  have hReal : μ.real V≤C := (measureReal_mono (subset_univ _)).trans hCap
  rw [hValue,add_sub_cancel_right,←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm d).trans (hBnd.trans (mul_le_mul_of_nonneg_left hReal hτ))

theorem native_hofer_circle_local_defect_tests_eventually_close_after_fixed_small_radius
    (μ : ℕ→Measure P) (hFin : ∀ n,IsFiniteMeasure (μ n)) {C : ℝ}
    (hC : 0≤C) (hCap : ∀ n,(μ n).real univ≤C)
    (D : Set P) (hD : MeasurableSet D) (p : P)
    (A e : ℝ) (V : ℕ→Set P) (hV : ∀ n,MeasurableSet (V n))
    (hIn : ∀ δ>0,∀ᶠ n in atTop,V n⊆ball p δ∩D)
    (hLim : Tendsto (fun n=>(μ n).real (V n)) atTop (𝓝 e))
    (hLower : ∀ δ>0,∀ a<A,∀ᶠ n in atTop,a<(μ n).real (ball p δ∩D))
    (hUpper : ∀ a>A,∃ δ>0,∀ᶠ n in atTop,(μ n).real (ball p δ∩D)<a)
    (f : P→ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0<ε) :
    ∃ δ₀>0,∀ δ>0,δ≤δ₀→∀ᶠ n in atTop,
      |(∫ x in (ball p δ∩D) \ V n,f x ∂(μ n))-f p*(A-e)|≤ε/2 := by
  let B := |f p|+C+1
  let τ := ε/(8*B)
  have hB : 0<B := by dsimp [B]; positivity
  have hτ : 0<τ := div_pos hε (by positivity)
  obtain ⟨d,hD₀,hDUp⟩ := hUpper (A+τ) (by linarith only [hτ])
  obtain ⟨d',hD'₀,hD'⟩ := Metric.mem_nhds_iff.mp
    (hf.continuousAt.preimage_mem_nhds (ball_mem_nhds (f p) hτ))
  let δ₀ := min d d'
  refine ⟨δ₀,lt_min hD₀ hD'₀,?_⟩
  intro δ hδ hδ₀
  have hδd : δ≤d := hδ₀.trans (min_le_left _ _)
  have hδd' : δ≤d' := hδ₀.trans (min_le_right _ _)
  let U := ball p δ∩D
  have hU : MeasurableSet U := measurableSet_ball.inter hD
  have hS (x : P) (hx : x∈U) : |f x-f p|≤τ := by
    have h := mem_ball.mp (show f x∈ball (f p) τ from hD' (ball_subset_ball hδd' hx.1))
    rw [Real.dist_eq] at h
    exact h.le
  filter_upwards [hIn δ hδ,hLower δ hδ (A-τ) (by linarith only [hτ]),hDUp,
    Metric.tendsto_nhds.mp hLim τ hτ] with n hn hLo hUp hEq
  letI : IsFiniteMeasure (μ n) := hFin n
  let Z := U \ V n
  let M := (μ n).real Z
  have hZ : MeasurableSet Z := hU.diff (hV n)
  have hUpperU : (μ n).real U<A+τ :=
    (measureReal_mono (inter_subset_inter_left _ (ball_subset_ball hδd))).trans_lt hUp
  have hDVal : M=(μ n).real U-(μ n).real (V n) :=
    measureReal_sdiff hn (hV n)
  have hVclose : |(μ n).real (V n)-e|<τ := by
    have he : dist ((μ n).real (V n)) e<τ := hEq
    rwa [Real.dist_eq] at he
  have hMass : |M-(A-e)|≤2*τ := by
    rw [hDVal,abs_le]
    rw [abs_lt] at hVclose
    have hLo' : A-τ<(μ n).real U := hLo
    exact ⟨by linarith only [hLo',hVclose.2],by linarith only [hUpperU,hVclose.1]⟩
  have hFun := native_hofer_local_defect_measure_test_error (μ n) (hCap n) hZ f hf
    (f p) τ hτ.le (fun x hx=>hS x hx.1)
  have hSum : |(∫ x in Z,f x ∂(μ n))-f p*(A-e)|≤τ*C+|f p| *(2*τ) := by
    calc
      _= |((∫ x in Z,f x ∂(μ n))-f p*M)+f p*(M-(A-e))| := by
        congr 1
        ring
      _≤ |(∫ x in Z,f x ∂(μ n))-f p*M|+|f p*(M-(A-e))| := abs_add_le _ _
      _≤ _ := by
        rw [abs_mul]
        exact add_le_add hFun (mul_le_mul_of_nonneg_left hMass (abs_nonneg _))
  have hBudget : τ*C+|f p| *(2*τ)≤ε/2 := by
    calc
      _=τ*(C+2*|f p|) := by ring
      _≤τ*(4*B) := mul_le_mul_of_nonneg_left
        (by dsimp [B]; linarith only [hC,abs_nonneg (f p)]) hτ.le
      _=ε/2 := by dsimp only [τ]; field_simp [hB.ne']; norm_num
  exact hSum.trans hBudget

private theorem native_hofer_eventual_real_error_clamps_both_row_extrema
    (u : ℕ→ℝ) (m τ : ℝ) (h : ∀ᶠ n in atTop,|u n-m|≤τ) :
    |liminf u atTop-m|≤τ ∧ |limsup u atTop-m|≤τ := by
  have hLo : ∀ᶠ n in atTop,m-τ≤u n := h.mono (fun _ hn=>by
    have hx := (abs_le.mp hn).1
    linarith)
  have hHi : ∀ᶠ n in atTop,u n≤m+τ := h.mono (fun _ hn=>by
    have hx := (abs_le.mp hn).2
    linarith)
  have hBelow : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) u := ⟨m-τ,hLo⟩
  have hAbove : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) u := ⟨m+τ,hHi⟩
  have l₁ := le_liminf_of_le hAbove.isCoboundedUnder_ge hLo
  have l₂ := liminf_le_limsup hAbove hBelow
  have l₃ := limsup_le_of_le hBelow.isCoboundedUnder_le hHi
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

theorem native_hofer_circle_local_defect_tests_liminf_limsup_shrink_to_same_value
    (μ : ℕ→Measure P) (hFin : ∀ n,IsFiniteMeasure (μ n)) {C : ℝ}
    (hC : 0≤C) (hCap : ∀ n,(μ n).real univ≤C)
    (D : Set P) (hD : MeasurableSet D) (p : P)
    (A e : ℝ) (V : ℕ→Set P) (hV : ∀ n,MeasurableSet (V n))
    (hIn : ∀ δ>0,∀ᶠ n in atTop,V n⊆ball p δ∩D)
    (hLim : Tendsto (fun n=>(μ n).real (V n)) atTop (𝓝 e))
    (hLower : ∀ δ>0,∀ a<A,∀ᶠ n in atTop,a<(μ n).real (ball p δ∩D))
    (hUpper : ∀ a>A,∃ δ>0,∀ᶠ n in atTop,(μ n).real (ball p δ∩D)<a)
    (f : P→ℝ) (hf : Continuous f) :
    let test := fun δ n=>∫ x in (ball p δ∩D) \ V n,f x ∂(μ n)
    Tendsto (fun δ=>liminf (test δ) atTop) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (f p*(A-e))) ∧
    Tendsto (fun δ=>limsup (test δ) atTop) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (f p*(A-e))) := by
  let test := fun δ n=>∫ x in (ball p δ∩D) \ V n,f x ∂(μ n)
  let m := f p*(A-e)
  have hNearAll (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,dist (liminf (test δ) atTop) m<ε ∧ dist (limsup (test δ) atTop) m<ε := by
    obtain ⟨δ₀,hδ₀,hNear⟩ := native_hofer_circle_local_defect_tests_eventually_close_after_fixed_small_radius
      μ hFin hC hCap D hD p A e V hV hIn hLim hLower hUpper f hf ε hε
    apply Metric.mem_nhdsWithin_iff.mpr
    refine ⟨δ₀,hδ₀,?_⟩
    intro δ hδ
    have hp : 0<δ := hδ.2
    have hδL : δ<δ₀ := by
      have hh := mem_ball.mp hδ.1
      rwa [Real.dist_eq,sub_zero,abs_of_pos hp] at hh
    obtain ⟨l₁,l₂⟩ := native_hofer_eventual_real_error_clamps_both_row_extrema (test δ) m (ε/2)
      (hNear δ hp hδL.le)
    change dist (liminf (test δ) atTop) m<ε ∧ dist (limsup (test δ) atTop) m<ε
    rw [Real.dist_eq,Real.dist_eq]
    exact ⟨l₁.trans_lt (half_lt_self hε),l₂.trans_lt (half_lt_self hε)⟩
  exact ⟨Metric.tendsto_nhds.mpr (fun ε hε=>(hNearAll ε hε).mono (fun _ h=>h.1)),
    Metric.tendsto_nhds.mpr (fun ε hε=>(hNearAll ε hε).mono (fun _ h=>h.2))⟩

#print axioms native_hofer_circle_local_defect_tests_eventually_close_after_fixed_small_radius
#print axioms native_hofer_circle_local_defect_tests_liminf_limsup_shrink_to_same_value
end CannasHarness.Smooth.Ch11HoferNativeBubble

