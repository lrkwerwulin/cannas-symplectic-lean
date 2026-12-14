import CannasHarness.Chapter11HoferNativeMovingExteriorPeakBounds

/-! A real source-area estimate in the original round disk. In a
moving square of half width w≤r/4 centered at any original circle
point, the radial strip of inward depth <δ has true product Lebesgue
measure at most 16 w δ. This is proved by one genuine Fubini section
at a time, with no chart of the target and no model for the area. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
noncomputable section
open Set Function Filter MeasureTheory Metric Topology
open scoped Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "cx" => Complex.equivRealProdCLM.symm

def nativeHoferOriginalInwardDepth (r : ℝ) (x : P) : ℝ := r-‖cx x‖

def nativeHoferOriginalNearShallow (r w δ : ℝ) (p : P) : Set P :=
  (ball p w∩nativeHoferRoundDisk r)∩{x | nativeHoferOriginalInwardDepth r x<δ}

theorem native_hofer_original_inward_depth_continuous (r : ℝ) :
    Continuous (nativeHoferOriginalInwardDepth r) :=
  continuous_const.sub Complex.equivRealProdCLM.symm.continuous.norm

theorem native_hofer_original_near_shallow_measurable (r w δ : ℝ) (p : P) :
    MeasurableSet (nativeHoferOriginalNearShallow r w δ p) :=
  measurableSet_ball.inter (native_hofer_round_disk_isOpen r).measurableSet |>.inter
    (isOpen_lt (native_hofer_original_inward_depth_continuous r) continuous_const).measurableSet

private theorem native_hofer_original_shallow_real_section_volume_le
    {r δ : ℝ} (hr : 0<r) (hδ : 0≤δ) (t : ℝ) (S : Set ℝ)
    (hS : ∀ x∈S,r/4≤|x| ∧ x^2+t^2<r^2 ∧ r-Real.sqrt (x^2+t^2)<δ) :
    (volume : Measure ℝ) S≤ENNReal.ofReal (8*δ) := by
  let b := Real.sqrt (r^2-t^2)
  let Eplus := Icc (b-4*δ) b
  let Eminus := Icc (-b) (-b+4*δ)
  have hSub : S⊆Eplus∪Eminus := by
    intro x hx
    obtain ⟨hLo,hDisk,hDep⟩ := hS x hx
    let N := Real.sqrt (x^2+t^2)
    have hN₀ : 0≤N := Real.sqrt_nonneg _
    have hN2 : N^2=x^2+t^2 := Real.sq_sqrt (by positivity)
    have hN : N≤r := (sq_le_sq₀ hN₀ hr.le).mp (by rw [hN2]; exact hDisk.le)
    have hb₀ : 0≤b := Real.sqrt_nonneg _
    have hbSq : b^2=r^2-t^2 := Real.sq_sqrt (by nlinarith only [hDisk,sq_nonneg x])
    have hxB : |x|≤b := by
      apply (sq_le_sq₀ (abs_nonneg x) hb₀).mp
      rw [sq_abs,hbSq]
      linarith only [hDisk]
    have hBsum : r/2≤b+|x| := by linarith only [hLo,hxB]
    have ha : r-N≤δ := hDep.le
    have hUpper : r^2-N^2≤2*r*δ := by
      calc
        _=(r-N)*(r+N) := by ring
        _≤δ*(2*r) := mul_le_mul ha (by linarith only [hN]) (by positivity) hδ
        _=2*r*δ := by ring
    have hShort : b-|x|≤4*δ := le_of_mul_le_mul_right (calc
      _≤(b-|x|)*(b+|x|) := mul_le_mul_of_nonneg_left hBsum (sub_nonneg.mpr hxB)
      _=r^2-N^2 := by rw [←sq_abs x] at hN2; nlinarith only [hbSq,hN2]
      _≤2*r*δ := hUpper
      _=4*δ*(r/2) := by ring) (half_pos hr)
    by_cases hx₀ : 0≤x
    · apply Or.inl
      rw [abs_of_nonneg hx₀] at hxB hShort
      exact ⟨by linarith only [hShort],hxB⟩
    · apply Or.inr
      rw [abs_of_nonpos (le_of_not_ge hx₀)] at hxB hShort
      exact ⟨by linarith only [hxB],by linarith only [hShort]⟩
  have hPlus : (volume : Measure ℝ) Eplus=ENNReal.ofReal (4*δ) := by
    dsimp only [Eplus]; rw [Real.volume_Icc]; congr 1; ring
  have hMinus : (volume : Measure ℝ) Eminus=ENNReal.ofReal (4*δ) := by
    dsimp only [Eminus]; rw [Real.volume_Icc]; congr 1; ring
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans_eq ?_)
  rw [hPlus,hMinus,←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem native_hofer_integral_original_section_width
    {w δ : ℝ} (hδ : 0≤δ) (c : ℝ)
    (f : ℝ→ℝ≥0∞)
    (hSupp : ∀ t∉Icc (c-w) (c+w),f t=0)
    (hWidth : ∀ t∈Icc (c-w) (c+w),f t≤ENNReal.ofReal (8*δ)) :
    (∫⁻ t,f t ∂volume)≤ENNReal.ofReal (16*w*δ) := by
  have hMajor : ∀ t,f t≤(Icc (c-w) (c+w)).indicator (fun _=>ENNReal.ofReal (8*δ)) t := by
    intro t
    by_cases ht : t∈Icc (c-w) (c+w)
    · rw [indicator_of_mem ht]; exact hWidth t ht
    · rw [indicator_of_notMem ht,hSupp t ht]
  refine (lintegral_mono hMajor).trans_eq ?_
  rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc]
  have hLen : (c+w)-(c-w)=2*w := by ring
  rw [hLen,←ENNReal.ofReal_mul (by positivity : 0≤8*δ)]
  congr 1
  ring

theorem native_hofer_original_near_shallow_volume_le
    {r w δ : ℝ} (hr : 0<r) (hwR : w≤r/4) (hδ : 0≤δ)
    {p : P} (hp : p∈nativeRoundBoundary r) :
    (volume : Measure P) (nativeHoferOriginalNearShallow r w δ p)≤ENNReal.ofReal (16*w*δ) := by
  let S := nativeHoferOriginalNearShallow r w δ p
  have hM : MeasurableSet S := native_hofer_original_near_shallow_measurable r w δ p
  have hP : p.1^2+p.2^2=r^2 := hp
  have hNear (y : P) (hy : y∈S) :
      |y.1-p.1|≤w ∧ |y.2-p.2|≤w ∧ y.1^2+y.2^2<r^2 ∧
      r-Real.sqrt (y.1^2+y.2^2)<δ := by
    obtain ⟨⟨hBall,hDisk⟩,hDepth⟩ := hy
    have hDist := (mem_ball.mp hBall).le
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hDist
    have hN : Real.sqrt (y.1^2+y.2^2)=‖cx y‖ := by
      change Real.sqrt (nativeHoferRadiusSq y)=‖cx y‖
      rw [native_round_radius_sq_of_prod,Real.sqrt_sq (norm_nonneg _)]
    refine ⟨(le_max_left _ _).trans hDist,(le_max_right _ _).trans hDist,hDisk,?_⟩
    rw [hN]; exact hDepth
  have hBig : r/2≤|p.1| ∨ r/2≤|p.2| := by
    by_cases hp₁ : r/2≤|p.1|
    · exact Or.inl hp₁
    · right
      apply le_of_not_gt
      intro hp₂
      have h₁ := (sq_lt_sq₀ (abs_nonneg p.1) (half_pos hr).le).mpr (lt_of_not_ge hp₁)
      have h₂ := (sq_lt_sq₀ (abs_nonneg p.2) (half_pos hr).le).mpr hp₂
      rw [sq_abs] at h₁ h₂
      nlinarith only [hP,h₁,h₂,sq_pos_of_pos hr]
  have hHigh (a x : ℝ) (h : r/2≤|a|) (hx : |x-a|≤w) : r/4≤|x| := by
    have hN := norm_sub_norm_le a x
    rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm a x] at hN
    linarith only [h,hwR,hN,hx]
  have hWindow (x c : ℝ) (hx : |x-c|≤w) : x∈Icc (c-w) (c+w) := by
    rw [abs_le] at hx
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  change (volume : Measure P) S≤_
  rcases hBig with hFirst|hSecond
  · rw [show (volume : Measure P)=(volume : Measure ℝ).prod volume from rfl,Measure.prod_apply_symm hM]
    apply native_hofer_integral_original_section_width hδ p.2
    · intro t ht
      have hEmpty : (fun x : ℝ=>((x,t):P)) ⁻¹' S=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact ht (hWindow t p.2 (hNear (x,t) hx).2.1)
      rw [hEmpty,measure_empty]
    · intro t _
      apply native_hofer_original_shallow_real_section_volume_le hr hδ t
      intro x hx
      obtain ⟨hX,_,hD,hDep⟩ := hNear (x,t) hx
      exact ⟨hHigh p.1 x hFirst hX,hD,hDep⟩
  · rw [show (volume : Measure P)=(volume : Measure ℝ).prod volume from rfl,Measure.prod_apply hM]
    apply native_hofer_integral_original_section_width hδ p.1
    · intro t ht
      have hEmpty : Prod.mk t ⁻¹' S=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact ht (hWindow t p.1 (hNear (t,x) hx).1)
      rw [hEmpty,measure_empty]
    · intro t _
      apply native_hofer_original_shallow_real_section_volume_le hr hδ t
      intro x hx
      obtain ⟨_,hX,hD,hDep⟩ := hNear (t,x) hx
      change t^2+x^2<r^2 at hD
      change r-Real.sqrt (t^2+x^2)<δ at hDep
      rw [add_comm] at hD hDep
      exact ⟨hHigh p.2 x hSecond hX,hD,hDep⟩

#print axioms native_hofer_original_inward_depth_continuous
#print axioms native_hofer_original_near_shallow_measurable
#print axioms native_hofer_original_near_shallow_volume_le
end CannasHarness.Smooth.Ch11HoferNativeBoundary

