import CannasHarness.Chapter11HoferNativeCRStrongL2CutoffCalculus

/-! The actual four-coordinate squared energy is continuous under
strong L² on the restricted product measure. Use the stock Lp
norm and its true projection maps, not a pointwise limit claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18200000
set_option synthInstance.maxHeartbeats 940000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
local instance : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩

theorem native_hofer_CR_local_L2_approx_memLp
    (S : Set P) (g : ℕ→P→W) (q : P→W) (h : NativeHoferCRLocalStrongL2 S g q)
    (hq : MemLp q 2 (Measure.restrict ν S)) (n : ℕ) :
    MemLp (g n) 2 (Measure.restrict ν S) := by
  simpa only [sub_add_cancel] using (h.1 n).add hq

theorem native_hofer_CR_local_L2_limit_memLp
    (S : Set P) (g : ℕ→P→W) (q : P→W) (h : NativeHoferCRLocalStrongL2 S g q)
    (n : ℕ) (hg : MemLp (g n) 2 (Measure.restrict ν S)) :
    MemLp q 2 (Measure.restrict ν S) := by
  have he : g n-(g n-q)=q := by abel
  rw [←he]
  exact hg.sub (h.1 n)

theorem native_hofer_CR_local_strong_to_stock_L2
    (S : Set P) (g : ℕ→P→W) (q : P→W)
    (h : NativeHoferCRLocalStrongL2 S g q) (hq : MemLp q 2 (Measure.restrict ν S)) :
    Tendsto (fun n=>(native_hofer_CR_local_L2_approx_memLp S g q h hq n).toLp (g n))
      atTop (𝓝 (hq.toLp q)) := by
  let μ := Measure.restrict ν S
  have hDist (n : ℕ) : dist ((native_hofer_CR_local_L2_approx_memLp S g q h hq n).toLp (g n)) (hq.toLp q)=
      Real.sqrt (∫ x,‖g n x-q x‖^2 ∂μ) := by
    rw [dist_eq_norm,←MemLp.toLp_sub,native_hofer_CR_vector_Lp_two_norm_toLp]
    rfl
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hT := (Real.continuous_sqrt.tendsto 0).comp h.2
  simp only [Function.comp_def,Real.sqrt_zero] at hT
  exact hT.congr (fun n=>(hDist n).symm)

private theorem native_hofer_CR_stock_project_norm_sq
    (μ : Measure P) (ℓ : W→L[ℝ]ℝ) (q : P→W) (hq : MemLp q 2 μ) :
    ‖ℓ.compLpL 2 μ (hq.toLp q)‖^2=∫ x,(ℓ (q x))^2 ∂μ := by
  let y : Lp ℝ 2 μ := ℓ.compLpL 2 μ (hq.toLp q)
  have hN := native_hofer_real_Lp_two_norm_toLp μ y (Lp.memLp y)
  rw [Lp.toLp_coeFn] at hN
  change ‖y‖^2=_
  rw [hN,Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))]
  apply integral_congr_ae
  filter_upwards [ℓ.coeFn_compLp' (hq.toLp q),hq.coeFn_toLp] with x hx hy
  exact congrArg (fun t : ℝ=>t^2) (hx.trans (congrArg ℓ hy))

theorem native_hofer_CR_coordSquare_integrable_of_memLp
    (μ : Measure P) (q : P→W) (hq : MemLp q 2 μ) :
    Integrable (fun x=>nativeHoferCRCoordSquare (q x)) μ := by
  have hi := (MemLp.integrable_norm_pow (p:=2) hq (by decide)).const_mul (4:ℝ)
  apply hi.mono' (native_hofer_CR_coord_square_continuous.comp_aestronglyMeasurable hq.aestronglyMeasurable)
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (native_hofer_CR_coord_square_nonneg _)]
  exact (native_hofer_CR_four_coordinate_square_bounds (q x)).2

private theorem native_hofer_CR_integral_coordSquare_four
    (μ : Measure P) (q : P→W) (hq : MemLp q 2 μ) :
    let ℓ := nativeHoferCRWeakTargetCoordinate
    (∫ x,nativeHoferCRCoordSquare (q x) ∂μ)=
      (∫ x,(ℓ 0 (q x))^2 ∂μ)+(∫ x,(ℓ 1 (q x))^2 ∂μ)+
      (∫ x,(ℓ 2 (q x))^2 ∂μ)+(∫ x,(ℓ 3 (q x))^2 ∂μ) := by
  dsimp only
  let ℓ := nativeHoferCRWeakTargetCoordinate
  have hI (i : Fin 4) : Integrable (fun x=>(ℓ i (q x))^2) μ := by
    have h := MemLp.integrable_norm_pow (p:=2) ((ℓ i).comp_memLp' hq) (by decide)
    simpa only [Function.comp_def,Real.norm_eq_abs,sq_abs] using h
  change (∫ x,(ℓ 0 (q x))^2+(ℓ 1 (q x))^2+(ℓ 2 (q x))^2+(ℓ 3 (q x))^2 ∂μ)=_
  have h01 : Integrable (fun x=>(ℓ 0 (q x))^2+(ℓ 1 (q x))^2) μ := (hI 0).add (hI 1)
  have h012 : Integrable (fun x=>(ℓ 0 (q x))^2+(ℓ 1 (q x))^2+(ℓ 2 (q x))^2) μ := h01.add (hI 2)
  rw [integral_add h012 (hI 3),integral_add h01 (hI 2),integral_add (hI 0) (hI 1)]

theorem native_hofer_CR_strong_L2_coordSquare_integral_tendsto
    (S : Set P) (g : ℕ→P→W) (q : P→W)
    (h : NativeHoferCRLocalStrongL2 S g q) (hq : MemLp q 2 (Measure.restrict ν S)) :
    Tendsto (fun n=>∫ x in S,nativeHoferCRCoordSquare (g n x) ∂ν) atTop
      (𝓝 (∫ x in S,nativeHoferCRCoordSquare (q x) ∂ν)) := by
  let μ := Measure.restrict ν S
  let hg := native_hofer_CR_local_L2_approx_memLp S g q h hq
  let ℓ := nativeHoferCRWeakTargetCoordinate
  have hLp := native_hofer_CR_local_strong_to_stock_L2 S g q h hq
  have hOne (i : Fin 4) : Tendsto (fun n=>∫ x,(ℓ i (g n x))^2 ∂μ) atTop
      (𝓝 (∫ x,(ℓ i (q x))^2 ∂μ)) := by
    let L : Lp W 2 μ→L[ℝ]Lp ℝ 2 μ := (ℓ i).compLpL 2 μ
    have hP := ((L.continuous.tendsto (hq.toLp q)).comp hLp).norm.pow 2
    have he : ‖L (hq.toLp q)‖^2=(∫ x,(ℓ i (q x))^2 ∂μ) :=
      native_hofer_CR_stock_project_norm_sq μ (ℓ i) q hq
    rw [he] at hP
    exact hP.congr (fun n=>native_hofer_CR_stock_project_norm_sq μ (ℓ i) (g n) (hg n))
  have ht := (((hOne 0).add (hOne 1)).add (hOne 2)).add (hOne 3)
  rw [←native_hofer_CR_integral_coordSquare_four μ q hq] at ht
  exact ht.congr (fun n=>(native_hofer_CR_integral_coordSquare_four μ (g n) (hg n)).symm)

#print axioms native_hofer_CR_local_strong_to_stock_L2
#print axioms native_hofer_CR_strong_L2_coordSquare_integral_tendsto
end CannasHarness.Smooth.Ch11HoferNativeBoundary
