import CannasHarness.CodexAIGCChapter17NativeFiniteCoverHodgeEstimate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Quantitative averaging on short actual Euclidean cells, starting with
the real one-dimensional FTC and a proved square-integral inequality. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 6
noncomputable section

open Set MeasureTheory Filter Function
open scoped BigOperators ContDiff Interval
namespace CannasHarness.Smooth.Ch17NativeCubePoincare

/-- Cauchy--Schwarz against the constant function, from the nonnegative
integral of a centered square. This form keeps the actual finite measure mass. -/
theorem sq_integral_le_mass_mul_integral_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hm : 0 < μ.real univ)
    {g : X → ℝ} (hg : Integrable g μ) (hgg : Integrable (fun x ↦ (g x)^2) μ) :
    (∫ x, g x ∂μ)^2 ≤ μ.real univ * (∫ x, (g x)^2 ∂μ) := by
  let m : ℝ := μ.real univ
  let v : ℝ := ∫ x, g x ∂μ
  let c := v/m
  have hEq : (fun x ↦ (g x-c)^2) = fun x ↦ ((g x)^2-(2*c)*g x)+c^2 := by
    funext x
    ring
  have hAi : Integrable (fun x ↦ (g x)^2-(2*c)*g x) μ :=
    hgg.sub (hg.const_mul (2*c))
  have hnon : 0 ≤ ∫ x, (g x-c)^2 ∂μ := integral_nonneg (fun _ ↦ sq_nonneg _)
  rw [hEq,integral_add hAi (integrable_const (c^2)),
    integral_sub hgg (hg.const_mul (2*c)),integral_const_mul,integral_const,smul_eq_mul] at hnon
  change 0 ≤ (∫ x, (g x)^2 ∂μ) - (2*c)*v + m*c^2 at hnon
  have hmc : v = m*c := by
    dsimp [c]
    field_simp [show m ≠ 0 from hm.ne']
  have hm' : 0 ≤ m := hm.le
  change v^2 ≤ m * (∫ x, (g x)^2 ∂μ)
  rw [hmc] at hnon ⊢
  have h := mul_nonneg hm' hnon
  nlinarith

/-- On a real interval the integral Cauchy--Schwarz constant is exactly its length. -/
theorem sq_setIntegral_Icc_le_length_mul (a b : ℝ) (hab : a < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    (∫ x in Icc a b, g x)^2 ≤ (b-a) * (∫ x in Icc a b, (g x)^2) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  haveI : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hm : μ.real univ = b-a := by
    exact (measureReal_restrict_apply_univ _).trans (Real.volume_real_Icc_of_le hab.le)
  have hp : 0 < μ.real univ := hm.symm ▸ sub_pos.mpr hab
  have h := sq_integral_le_mass_mul_integral_sq μ hp
    (hg.integrableOn_compact isCompact_Icc) ((hg.pow 2).integrableOn_compact isCompact_Icc)
  simpa only [hm] using h

/-- The true one-dimensional two-point oscillation inequality on a closed
cell. Only differentiability and a continuous derivative on this cell
are used, so a chart function need not be smooth outside the cell. -/
theorem interval_oscillation_sq_le (a b : ℝ) (hab : a < b)
    (f : ℝ → ℝ) (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hD : ContinuousOn (deriv f) (Icc a b))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (f x-f y)^2 ≤ (b-a) * (∫ z in Icc a b, (deriv f z)^2) := by
  let L : ℝ := ∫ z in Icc a b, ‖deriv f z‖
  have hL0 : 0 ≤ L := setIntegral_nonneg measurableSet_Icc (fun _ _ ↦ norm_nonneg _)
  have hL (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      ‖f v-f u‖ ≤ L := by
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    have hsub' : uIcc u v ⊆ Icc a b := (uIcc_of_le huv).symm ▸ hsub
    rw [← intervalIntegral.integral_deriv_eq_sub
      (fun z hz ↦ hd z (hsub' hz)) (hD.mono hsub').intervalIntegrable]
    calc
      _ ≤ ∫ z in u..v, ‖deriv f z‖ := intervalIntegral.norm_integral_le_integral_norm huv
      _ = ∫ z in Icc u v, ‖deriv f z‖ := by
        rw [intervalIntegral.integral_of_le huv,integral_Icc_eq_integral_Ioc]
      _ ≤ L := setIntegral_mono_set (hD.norm.integrableOn_compact isCompact_Icc)
        (ae_of_all _ (fun _ ↦ norm_nonneg _)) (ae_of_all _ hsub)
  have hxL : ‖f x-f y‖ ≤ L := by
    rcases le_total y x with h | h
    · exact hL y x hy hx h
    · rw [norm_sub_rev]
      exact hL x y hx hy h
  have hLn : (f x-f y)^2 ≤ L^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (sq_le_sq₀ (norm_nonneg (f x-f y)) hL0).mpr hxL
  have hCS := sq_setIntegral_Icc_le_length_mul a b hab hD.norm
  have hCSeq : (fun z ↦ ‖deriv f z‖^2) = fun z ↦ (deriv f z)^2 := by
    funext z
    rw [Real.norm_eq_abs,sq_abs]
  rw [hCSeq] at hCS
  exact hLn.trans hCS

/-- The literal Lebesgue mean of a scalar function on a cell. -/
def intervalCellMean (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ y in Icc a b, f y)/(b-a)

/-- Pointwise quantitative approximation by the actual interval-cell
mean. Cauchy--Schwarz is used a second time to average the two-point bound. -/
theorem interval_error_mean_sq_le (a b : ℝ) (hab : a < b)
    (f : ℝ → ℝ) (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hD : ContinuousOn (deriv f) (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    (f x-intervalCellMean a b f)^2 ≤ (b-a)*(∫ y in Icc a b, (deriv f y)^2) := by
  let d := b-a
  let E := ∫ y in Icc a b, (deriv f y)^2
  let g (y : ℝ) : ℝ := f x-f y
  have hd0 : 0 < d := sub_pos.mpr hab
  have hf : ContinuousOn f (Icc a b) :=
    fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt
  have hg : ContinuousOn g (Icc a b) := continuousOn_const.sub hf
  have he : (∫ y in Icc a b, g y) = d*(f x-intervalCellMean a b f) := by
    unfold g intervalCellMean
    rw [integral_sub (continuousOn_const.integrableOn_compact isCompact_Icc)
      (hf.integrableOn_compact isCompact_Icc),setIntegral_const,
      Real.volume_real_Icc_of_le hab.le,smul_eq_mul]
    change d*f x - (∫ y in Icc a b, f y) = d*(f x-(∫ y in Icc a b, f y)/d)
    field_simp
  have hCS := sq_setIntegral_Icc_le_length_mul a b hab hg
  change (∫ y in Icc a b, g y)^2 ≤ d*(∫ y in Icc a b, (g y)^2) at hCS
  rw [he,mul_pow] at hCS
  have hMono : (∫ y in Icc a b, (g y)^2) ≤ d*(d*E) := by
    calc
      _ ≤ ∫ _ in Icc a b, d*E :=
        setIntegral_mono_on ((hg.pow 2).integrableOn_compact isCompact_Icc)
          (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc
          (fun y hy ↦ interval_oscillation_sq_le a b hab f hd hD hx hy)
      _ = _ := by rw [setIntegral_const,Real.volume_real_Icc_of_le hab.le,smul_eq_mul]
  have h := hCS.trans (mul_le_mul_of_nonneg_left hMono hd0.le)
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hd0)).mp
  calc
    d^2*(f x-intervalCellMean a b f)^2 ≤ d*(d*(d*E)) := h
    _ = d^2*(d*E) := by ring

/-- Actual one-dimensional Poincaré inequality with cell mean and explicit
length squared. This statement makes no Poincaré or compactness assumption. -/
theorem interval_cell_poincare (a b : ℝ) (hab : a < b)
    (f : ℝ → ℝ) (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hD : ContinuousOn (deriv f) (Icc a b)) :
    (∫ x in Icc a b, (f x-intervalCellMean a b f)^2) ≤
      (b-a)^2 * (∫ x in Icc a b, (deriv f x)^2) := by
  let d := b-a
  let E := ∫ x in Icc a b, (deriv f x)^2
  have hf : ContinuousOn f (Icc a b) :=
    fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  calc
    _ ≤ ∫ _ in Icc a b, d*E :=
      setIntegral_mono_on (((hf.sub continuousOn_const).pow 2).integrableOn_compact isCompact_Icc)
        (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc
        (fun _ hx ↦ interval_error_mean_sq_le a b hab f hd hD hx)
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le hab.le,smul_eq_mul]
      change d*(d*E) = d^2*E
      ring

theorem interval_cell_poincare_of_integral_zero (a b : ℝ) (hab : a < b)
    (f : ℝ → ℝ) (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hD : ContinuousOn (deriv f) (Icc a b)) (h0 : ∫ x in Icc a b, f x = 0) :
    (∫ x in Icc a b, (f x)^2) ≤ (b-a)^2 * (∫ x in Icc a b, (deriv f x)^2) := by
  simpa only [intervalCellMean,h0,zero_div,sub_zero] using interval_cell_poincare a b hab f hd hD


/-- A scalar probability-cell average. -/
def probabilityCellMean {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  ∫ x, f x ∂μ

/-- Square error from the actual probability-cell mean. -/
def probabilityCellVariance {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  ∫ x, (f x-probabilityCellMean μ f)^2 ∂μ

/-- Independent two-point oscillation, in squared norm. -/
def probabilityCellOscillation {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  ∫ x, ∫ y, (f x-f y)^2 ∂μ ∂μ

private theorem probIntegral_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (c : ℝ) :
    (∫ _ : X, c ∂μ) = c := by rw [integral_const,probReal_univ,one_smul]

private theorem compactContinuous_integrable {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

section Tensor
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- Probability-cell Jensen gives approximation by the actual mean from
the independent two-point oscillation; no functional-analytic completion. -/
theorem probabilityCellVariance_le_oscillation (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Continuous f) :
    probabilityCellVariance μ f ≤ probabilityCellOscillation μ f := by
  dsimp only [probabilityCellVariance,probabilityCellOscillation,probabilityCellMean]
  have hI : Integrable f μ := compactContinuous_integrable μ hf
  have hR : Integrable (fun x ↦ ∫ y, (f x-f y)^2 ∂μ) μ :=
    (compactContinuous_integrable (μ.prod μ) (f := fun z : X × X ↦ (f z.1-f z.2)^2)
      (((hf.comp continuous_fst).sub (hf.comp continuous_snd)).pow 2)).integral_prod_left
  apply integral_mono (compactContinuous_integrable μ ((hf.sub continuous_const).pow 2)) hR
  intro x
  have hc : Continuous (fun y ↦ f x-f y) := continuous_const.sub hf
  have h := sq_integral_le_mass_mul_integral_sq μ (by rw [probReal_univ]; exact zero_lt_one)
    (compactContinuous_integrable μ hc) (compactContinuous_integrable μ (hc.pow 2))
  rw [probReal_univ,one_mul,integral_sub (integrable_const _) hI,probIntegral_const] at h
  exact h

/-- Tensor step for real cell oscillation. It is an actual Fubini-Jensen
inequality: replace one coordinate block at a time and integrate the
two square errors against independent probability cells. -/
theorem probabilityProductCellOscillation_le
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : X × Y → ℝ) (hf : Continuous f) :
    probabilityCellOscillation (μ.prod ν) f ≤ 2 *
      ((∫ y, probabilityCellOscillation μ (fun x ↦ f (x,y)) ∂ν) +
       (∫ x, probabilityCellOscillation ν (fun y ↦ f (x,y)) ∂μ)) := by
  let ρ := μ.prod ν
  let Δ (z : (X × Y) × (X × Y)) := (f z.1-f z.2)^2
  let F (z : (X × Y) × (X × Y)) := (f z.1-f (z.2.1,z.1.2))^2
  let G (z : (X × Y) × (X × Y)) := (f (z.2.1,z.1.2)-f z.2)^2
  have hx : Continuous (fun z : (X × Y) × (X × Y) ↦ f (z.2.1,z.1.2)) :=
    hf.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))
  have hΔ : Continuous Δ := ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).pow 2
  have hF : Continuous F := ((hf.comp continuous_fst).sub hx).pow 2
  have hG : Continuous G := (hx.sub (hf.comp continuous_snd)).pow 2
  have iΔ := compactContinuous_integrable (ρ.prod ρ) hΔ
  have iF := compactContinuous_integrable (ρ.prod ρ) hF
  have iG := compactContinuous_integrable (ρ.prod ρ) hG
  have hpt (z : (X × Y) × (X × Y)) : Δ z ≤ 2*(F z+G z) := by
    dsimp only [Δ,F,G]
    nlinarith [sq_nonneg (f z.1-2*f (z.2.1,z.1.2)+f z.2)]
  have hfull : (∫ z, Δ z ∂ρ.prod ρ) ≤ 2*((∫ z, F z ∂ρ.prod ρ)+(∫ z, G z ∂ρ.prod ρ)) := by
    have h := integral_mono iΔ ((iF.add iG).const_mul 2) hpt
    rw [integral_const_mul,integral_add' iF iG] at h
    exact h
  have hFi (p : X × Y) :
      (∫ q, F (p,q) ∂ρ) = ∫ x, (f p-f (x,p.2))^2 ∂μ := by
    have hii : Integrable (fun q : X × Y ↦ F (p,q)) ρ :=
      compactContinuous_integrable ρ (hF.comp (continuous_const.prodMk continuous_id))
    rw [integral_prod _ hii]
    simp only [F,probIntegral_const]
  have hFint : (∫ z, F z ∂ρ.prod ρ) =
      ∫ y, probabilityCellOscillation μ (fun x ↦ f (x,y)) ∂ν := by
    rw [integral_prod _ iF,integral_prod_symm _ iF.integral_prod_left]
    simp only [hFi,probabilityCellOscillation]
  have hGi (p : X × Y) :
      (∫ q, G (p,q) ∂ρ) = ∫ y, ∫ x, (f (x,p.2)-f (x,y))^2 ∂μ ∂ν := by
    have hii : Integrable (fun q : X × Y ↦ G (p,q)) ρ :=
      compactContinuous_integrable ρ (hG.comp (continuous_const.prodMk continuous_id))
    exact integral_prod_symm _ hii
  let H (z : X × (Y × Y)) := (f (z.1,z.2.1)-f (z.1,z.2.2))^2
  have hH : Continuous H :=
    ((hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
      (hf.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).pow 2
  let L (z : (Y × Y) × X) := H (z.2,z.1)
  have hL : Continuous L := hH.comp (continuous_snd.prodMk continuous_fst)
  have hGint : (∫ z, G z ∂ρ.prod ρ) =
      ∫ x, probabilityCellOscillation ν (fun y ↦ f (x,y)) ∂μ := by
    rw [integral_prod _ iG,integral_prod_symm _ iG.integral_prod_left]
    simp only [hGi,probIntegral_const]
    calc
      _ = ∫ v, ∫ x, H (x,v) ∂μ ∂ν.prod ν := by
        symm
        exact integral_prod _ ((compactContinuous_integrable ((ν.prod ν).prod μ) hL).integral_prod_left)
      _ = ∫ x, ∫ v, H (x,v) ∂ν.prod ν ∂μ := by
        rw [← integral_prod_symm _ (compactContinuous_integrable (μ.prod (ν.prod ν)) hH),
          integral_prod _ (compactContinuous_integrable (μ.prod (ν.prod ν)) hH)]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        have hii : Integrable (fun v : Y × Y ↦ H (x,v)) (ν.prod ν) :=
          compactContinuous_integrable (ν.prod ν) (hH.comp (continuous_const.prodMk continuous_id))
        exact integral_prod _ hii
  rw [hFint,hGint] at hfull
  rw [integral_prod _ iΔ] at hfull
  exact hfull

end Tensor


theorem probabilityCellOscillation_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) : 0 ≤ probabilityCellOscillation μ f :=
  integral_nonneg (fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _))

theorem probabilityCellOscillation_le_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (B : ℝ)
    (h : ∀ x y, (f x-f y)^2 ≤ B) : probabilityCellOscillation μ f ≤ B := by
  have hinner (x : X) : (∫ y, (f x-f y)^2 ∂μ) ≤ B := by
    rw [← probIntegral_const μ B]
    exact integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ sq_nonneg _))
      (integrable_const B) (ae_of_all _ (h x))
  unfold probabilityCellOscillation
  conv_rhs => rw [← probIntegral_const μ B]
  exact integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)))
    (integrable_const B) (ae_of_all _ hinner)

section FiniteTensor
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The product probability measure for an actual finite collection of one-dimensional cells. -/
def finiteCellMeasure (μ : Measure X) (n : ℕ) : Measure (Fin n → X) :=
  Measure.pi (fun _ : Fin n ↦ μ)

instance finiteCellMeasure_prob (n : ℕ) : IsProbabilityMeasure (finiteCellMeasure μ n) := by
  unfold finiteCellMeasure
  infer_instance

omit [CompactSpace X] [BorelSpace X] in
/-- Peel off a first coordinate in an actual finite product Lebesgue-type measure. -/
theorem finiteCellMeasure_integral_cons (n : ℕ) (g : (Fin (n+1) → X) → ℝ) :
    (∫ v, g v ∂finiteCellMeasure μ (n+1)) =
      ∫ z : X × (Fin n → X), g (Fin.cons z.1 z.2) ∂μ.prod (finiteCellMeasure μ n) := by
  unfold finiteCellMeasure
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) 0).symm).integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]

/-- A finite product's two-point square oscillation is controlled by the
sum of integrated one-coordinate energies. The only input is an explicit
two-point bound on a single-coordinate line, not any multidimensional
Poincaré or compactness theorem. -/
theorem finiteProbabilityCellOscillation_le (n : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (f : (Fin n → X) → ℝ) (hf : Continuous f)
    (E : Fin n → (Fin n → X) → ℝ) (hEc : ∀ i, Continuous (E i))
    (hE0 : ∀ i v, 0 ≤ E i v)
    (hline : ∀ (i : Fin n) (u : Fin n → X) (s t : X),
      (f (Function.update u i s)-f (Function.update u i t))^2 ≤
        K * (∫ r, E i (Function.update u i r) ∂μ)) :
    probabilityCellOscillation (finiteCellMeasure μ n) f ≤
      (2:ℝ)^n * K * (∑ i, ∫ u, E i u ∂finiteCellMeasure μ n) := by
  induction n with
  | zero =>
    have h : probabilityCellOscillation (finiteCellMeasure μ 0) f = 0 := by
      unfold probabilityCellOscillation
      have hzero (x y : Fin 0 → X) : f x-f y = 0 := by rw [Subsingleton.elim x y,sub_self]
      simp only [hzero,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]
    simp only [h,Fin.sum_univ_zero,mul_zero,le_refl]
  | succ n ih =>
    let ν := finiteCellMeasure μ n
    let τ := finiteCellMeasure μ (n+1)
    let ρ := μ.prod ν
    let car (p : X × (Fin n → X)) : Fin (n+1) → X := Fin.cons p.1 p.2
    have hc : Continuous car := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact (continuous_fst : Continuous (Prod.fst : X × (Fin n → X) → X))
      · exact (continuous_apply j).comp continuous_snd
    let F (p : X × (Fin n → X)) := f (car p)
    have hF : Continuous F := hf.comp hc
    have hsplit (g : (Fin (n+1) → X) → ℝ) :
        (∫ u, g u ∂τ) = ∫ p, g (car p) ∂ρ :=
      finiteCellMeasure_integral_cons μ n g
    have hOsc : probabilityCellOscillation τ f = probabilityCellOscillation ρ F := by
      unfold probabilityCellOscillation
      rw [hsplit]
      apply integral_congr_ae
      filter_upwards with p
      exact hsplit (fun w ↦ (f (car p)-f w)^2)
    have hFub (i : Fin (n+1)) : Integrable (fun p ↦ E i (car p)) ρ :=
      compactContinuous_integrable ρ ((hEc i).comp hc)
    have hhead (y : Fin n → X) :
        probabilityCellOscillation μ (fun x ↦ F (x,y)) ≤
          K * (∫ r, E 0 (car (r,y)) ∂μ) := by
      apply probabilityCellOscillation_le_const
      intro x z
      simpa only [F,car,Fin.update_cons_zero] using hline 0 (Fin.cons x y) x z
    have htail (x : X) :
        probabilityCellOscillation ν (fun y ↦ F (x,y)) ≤
          (2:ℝ)^n * K * (∑ j : Fin n, ∫ y, E j.succ (car (x,y)) ∂ν) := by
      have hc' : Continuous (fun y ↦ car (x,y)) :=
        hc.comp (continuous_const.prodMk continuous_id)
      apply ih (fun y ↦ F (x,y)) (hF.comp (continuous_const.prodMk continuous_id))
        (fun j y ↦ E j.succ (car (x,y))) (fun j ↦ (hEc j.succ).comp hc')
        (fun j y ↦ hE0 j.succ (car (x,y)))
      intro j u r s
      simpa only [F,car,← Fin.cons_update] using hline j.succ (Fin.cons x u) r s
    have hHeadInt :
        (∫ y, probabilityCellOscillation μ (fun x ↦ F (x,y)) ∂ν) ≤
          K * (∫ v, E 0 v ∂τ) := by
      rw [hsplit,integral_prod_symm _ (hFub 0),← integral_const_mul]
      exact integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ probabilityCellOscillation_nonneg _ _))
        ((hFub 0).integral_prod_right.const_mul K) (ae_of_all _ hhead)
    have hTailInt :
        (∫ x, probabilityCellOscillation ν (fun y ↦ F (x,y)) ∂μ) ≤
          (2:ℝ)^n * K * (∑ j : Fin n, ∫ v, E j.succ v ∂τ) := by
      have hSwap (j : Fin n) : (∫ v, E j.succ v ∂τ) =
          ∫ x, ∫ y, E j.succ (car (x,y)) ∂ν ∂μ :=
        (hsplit (E j.succ)).trans (integral_prod _ (hFub j.succ))
      simp_rw [hSwap]
      rw [← integral_finsetSum Finset.univ (fun j _ ↦ (hFub j.succ).integral_prod_left),
        ← integral_const_mul]
      exact integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ probabilityCellOscillation_nonneg _ _))
        ((integrable_finsetSum _ (fun j _ ↦ (hFub j.succ).integral_prod_left)).const_mul _)
        (ae_of_all _ htail)
    rw [hOsc]
    let H : ℝ := ∫ v, E 0 v ∂τ
    let T : ℝ := ∑ j : Fin n, ∫ v, E j.succ v ∂τ
    have hn : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have hKH : 0 ≤ K*H := mul_nonneg hK (integral_nonneg (hE0 0))
    calc
      _ ≤ 2*((∫ y, probabilityCellOscillation μ (fun x ↦ F (x,y)) ∂ν) +
             (∫ x, probabilityCellOscillation ν (fun y ↦ F (x,y)) ∂μ)) :=
        probabilityProductCellOscillation_le μ ν F hF
      _ ≤ 2*(K*H + (2:ℝ)^n*K*T) :=
        mul_le_mul_of_nonneg_left (add_le_add hHeadInt hTailInt) (by norm_num)
      _ ≤ 2*((2:ℝ)^n*K*H + (2:ℝ)^n*K*T) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply add_le_add _ le_rfl
        rw [mul_assoc]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hn hKH
      _ = _ := by rw [Fin.sum_univ_succ,pow_succ]; change _ = (2^n*2)*K*(H+T); ring

end FiniteTensor


open scoped ENNReal

/-- Normalized genuine Lebesgue measure on the closed interval subtype. -/
def intervalCellProbability (a b : ℝ) : Measure (Icc a b) :=
  (ENNReal.ofReal (b-a))⁻¹ • Measure.comap (Subtype.val : Icc a b → ℝ) volume

theorem intervalCellProbability_isProbability (a b : ℝ) (hab : a < b) :
    IsProbabilityMeasure (intervalCellProbability a b) := by
  constructor
  unfold intervalCellProbability
  rw [Measure.smul_apply,comap_subtype_coe_apply measurableSet_Icc,
    Set.image_univ,Subtype.range_coe,Real.volume_Icc,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [hab]) ENNReal.ofReal_ne_top

theorem integral_intervalCellProbability (a b : ℝ) (g : ℝ → ℝ) :
    (∫ x : Icc a b, g x.val ∂intervalCellProbability a b) =
      (max (b-a) 0)⁻¹ * (∫ x in Icc a b, g x) := by
  rw [intervalCellProbability,integral_smul_measure,
    integral_subtype_comap measurableSet_Icc,ENNReal.toReal_inv,ENNReal.toReal_ofReal',
    smul_eq_mul]

private theorem integral_intervalCellProbability_pos (a b : ℝ) (hab : a < b) (g : ℝ → ℝ) :
    (∫ x : Icc a b, g x.val ∂intervalCellProbability a b) =
      (b-a)⁻¹ * (∫ x in Icc a b, g x) := by
  rw [integral_intervalCellProbability,max_eq_left (sub_nonneg.mpr hab.le)]

/-- Coordinate point of the compact actual cube, represented by a product
of intervals. -/
def ordinaryCubeCoordinates (n : ℕ) (a b : ℝ) (u : Fin n → Icc a b) : Fin n → ℝ :=
  fun i ↦ (u i).val

theorem ordinaryCubeCoordinates_continuous (n : ℕ) (a b : ℝ) :
    Continuous (ordinaryCubeCoordinates n a b) :=
  continuous_pi (fun i ↦ continuous_subtype_val.comp (continuous_apply i))

theorem ordinaryCubeCoordinates_update (n : ℕ) (a b : ℝ) (u : Fin n → Icc a b)
    (i : Fin n) (x : Icc a b) :
    ordinaryCubeCoordinates n a b (Function.update u i x) =
      Function.update (ordinaryCubeCoordinates n a b u) i x.val := by
  funext j
  by_cases h : j = i
  · subst j
    simp [ordinaryCubeCoordinates]
  · simp [ordinaryCubeCoordinates,Function.update_of_ne h]

/-- Actual continuous-linear directional insertion, evaluated at the unit
scalar, i.e. the i-th standard coordinate direction. -/
def ordinaryCubeDirection (n : ℕ) (i : Fin n) : Fin n → ℝ :=
  ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i 1

theorem hasDerivAt_ordinaryCubeLine (n : ℕ) (i : Fin n) (u : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Function.update u i r) (ordinaryCubeDirection n i) t := by
  let L : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i
  have hF : (fun r : ℝ ↦ Function.update u i r) =
      fun r : ℝ ↦ u + L (r-u i) := by
    funext r j
    by_cases h : j = i
    · subst j
      have hL : L (r-u i) i = r-u i := by simp [L]
      rw [Function.update_self,Pi.add_apply,hL]
      ring
    · have hL : L (r-u i) j = 0 := by
        simp [L, Pi.single_eq_of_ne h]
      rw [Function.update_of_ne h,Pi.add_apply,hL,add_zero]
  rw [hF]
  exact (L.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).sub_const (u i))).const_add u

/-- A coordinate slice differentiates to the literal partial derivative
obtained from the multivariate Fréchet derivative. -/
theorem deriv_ordinaryCubeLine (n : ℕ) (i : Fin n) (u : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) (t : ℝ) (hf : DifferentiableAt ℝ f (Function.update u i t)) :
    deriv (fun r : ℝ ↦ f (Function.update u i r)) t =
      fderiv ℝ f (Function.update u i t) (ordinaryCubeDirection n i) :=
  (hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ordinaryCubeLine n i u t)).deriv

/-- The actual product cube probability Poincaré estimate for a real C¹
function. The energies are its genuine multivariate directional derivatives. -/
theorem ordinaryCube_probabilityPoincare (n : ℕ) (a b : ℝ) (hab : a < b)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f) :
    let μ := intervalCellProbability a b
    let φ := ordinaryCubeCoordinates n a b
    probabilityCellVariance (finiteCellMeasure μ n) (fun u ↦ f (φ u)) ≤
      (2:ℝ)^n * (b-a)^2 *
        ∑ i : Fin n, ∫ u, (fderiv ℝ f (φ u) (ordinaryCubeDirection n i))^2
          ∂finiteCellMeasure μ n := by
  dsimp only
  let μ := intervalCellProbability a b
  letI : IsProbabilityMeasure μ := intervalCellProbability_isProbability a b hab
  letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let φ := ordinaryCubeCoordinates n a b
  let F := f ∘ φ
  have hφ : Continuous φ := ordinaryCubeCoordinates_continuous n a b
  let Q (i : Fin n) (z : Fin n → ℝ) := fderiv ℝ f z (ordinaryCubeDirection n i)
  let E (i : Fin n) (u : Fin n → Icc a b) := (Q i (φ u))^2
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hQ (i : Fin n) : Continuous (Q i) :=
    (ContinuousLinearMap.apply ℝ ℝ (ordinaryCubeDirection n i)).continuous.comp hD
  have hF : Continuous F := hf.continuous.comp hφ
  refine (probabilityCellVariance_le_oscillation (finiteCellMeasure μ n) F hF).trans
    (finiteProbabilityCellOscillation_le μ n ((b-a)^2) (sq_nonneg _) F hF E
      (fun i ↦ ((hQ i).comp hφ).pow 2) (fun _ _ ↦ sq_nonneg _) ?_)
  intro i u x y
  let v := φ u
  let g : ℝ → ℝ := fun t ↦ f (Function.update v i t)
  have hder (t : ℝ) :
      HasDerivAt g (Q i (Function.update v i t)) t :=
    (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_ordinaryCubeLine n i v t)
  have hline : Continuous (fun t : ℝ ↦ Function.update v i t) :=
    continuous_iff_continuousAt.mpr (fun t ↦ (hasDerivAt_ordinaryCubeLine n i v t).continuousAt)
  have he : deriv g = fun t ↦ Q i (Function.update v i t) := funext (fun t ↦ (hder t).deriv)
  have hgc : ContinuousOn (deriv g) (Icc a b) := by
    rw [he]
    exact ((hQ i).comp hline).continuousOn
  have hi := interval_oscillation_sq_le a b hab g
    (fun t _ ↦ (hder t).differentiableAt) hgc x.property y.property
  have hc : (∫ t : Icc a b, E i (Function.update u i t) ∂μ) =
      (b-a)⁻¹ * (∫ t in Icc a b, (deriv g t)^2) := by
    calc
      _ = ∫ t : Icc a b, (deriv g t.val)^2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with t
        change (Q i (ordinaryCubeCoordinates n a b (Function.update u i t)))^2 = _
        rw [ordinaryCubeCoordinates_update,he]
      _ = _ := integral_intervalCellProbability_pos a b hab (fun t ↦ (deriv g t)^2)
  change (f (ordinaryCubeCoordinates n a b (Function.update u i x)) -
    f (ordinaryCubeCoordinates n a b (Function.update u i y)))^2 ≤ _
  rw [ordinaryCubeCoordinates_update,ordinaryCubeCoordinates_update,hc]
  have hne : b-a ≠ 0 := (sub_pos.mpr hab).ne'
  have hcancel : (b-a)^2*(b-a)⁻¹ = b-a := by
    rw [pow_two,mul_assoc,mul_inv_cancel₀ hne,mul_one]
  rw [← mul_assoc,hcancel]
  exact hi


/-- The usual closed coordinate cube in the model real vector space. -/
def ordinaryClosedCube (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  univ.pi (fun _ ↦ Icc a b)

private theorem intervalCellProbability_map_val (a b : ℝ) :
    Measure.map (Subtype.val : Icc a b → ℝ) (intervalCellProbability a b) =
      (ENNReal.ofReal (b-a))⁻¹ • volume.restrict (Icc a b) := by
  rw [intervalCellProbability,Measure.map_smul,map_comap_subtype_coe measurableSet_Icc]

/-- The packed product of normalized closed interval measures is precisely
the normalized true Lebesgue measure of the ordinary closed cube. -/
theorem ordinaryCubeProbability_map (n : ℕ) (a b : ℝ) (hab : a < b) :
    Measure.map (ordinaryCubeCoordinates n a b) (finiteCellMeasure (intervalCellProbability a b) n) =
      ((ENNReal.ofReal (b-a))⁻¹)^n • volume.restrict (ordinaryClosedCube n a b) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let c := (ENNReal.ofReal (b-a))⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.2
    (ne_of_gt (ENNReal.ofReal_pos.2 (sub_pos.mpr hab)))
  haveI : IsFiniteMeasure (c • ν) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top ((measure_lt_top ν _))⟩
  have hm : MeasurePreserving (ordinaryCubeCoordinates n a b)
      (finiteCellMeasure (intervalCellProbability a b) n)
      (Measure.pi (fun _ : Fin n ↦ c • ν)) := by
    apply measurePreserving_pi (fun _ : Fin n ↦ intervalCellProbability a b) (fun _ : Fin n ↦ c • ν)
    intro i
    exact ⟨measurable_subtype_coe,intervalCellProbability_map_val a b⟩
  rw [hm.map_eq]
  have hν : (volume : Measure (Fin n → ℝ)).restrict (ordinaryClosedCube n a b) =
      Measure.pi (fun _ : Fin n ↦ ν) := Measure.restrict_pi_pi _ _
  rw [hν]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin]
  rfl

theorem ordinaryCubeProbability_integral (n : ℕ) (a b : ℝ) (hab : a < b)
    (g : (Fin n → ℝ) → ℝ) (hg : Continuous g) :
    (∫ u, g (ordinaryCubeCoordinates n a b u) ∂finiteCellMeasure (intervalCellProbability a b) n) =
      ((b-a)⁻¹)^n * ∫ z in ordinaryClosedCube n a b, g z := by
  have hh := integral_map (μ := finiteCellMeasure (intervalCellProbability a b) n)
    (ordinaryCubeCoordinates_continuous n a b).measurable.aemeasurable
    hg.aestronglyMeasurable
  rw [ordinaryCubeProbability_map n a b hab,integral_smul_measure,ENNReal.toReal_pow,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),smul_eq_mul] at hh
  exact hh.symm

/-- The actual mean against fixed ordinary Lebesgue measure; the
normalizing factor is the inverse n-th power of the side length. -/
def ordinaryClosedCubeMean (n : ℕ) (a b : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ((b-a)⁻¹)^n * ∫ z in ordinaryClosedCube n a b, f z

/-- The quantitative cube Poincaré inequality on actual fixed Lebesgue
measure and actual partial derivatives of the multivariate function. -/
theorem ordinaryClosedCube_poincare (n : ℕ) (a b : ℝ) (hab : a < b)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ z in ordinaryClosedCube n a b, (f z-ordinaryClosedCubeMean n a b f)^2) ≤
      (2:ℝ)^n * (b-a)^2 *
        ∑ i : Fin n, ∫ z in ordinaryClosedCube n a b,
          (fderiv ℝ f z (ordinaryCubeDirection n i))^2 := by
  let Q (i : Fin n) (z : Fin n → ℝ) := fderiv ℝ f z (ordinaryCubeDirection n i)
  let μ := finiteCellMeasure (intervalCellProbability a b) n
  let φ := ordinaryCubeCoordinates n a b
  let F := f ∘ φ
  let c : ℝ := ((b-a)⁻¹)^n
  have hc : 0 < c := pow_pos (inv_pos.mpr (sub_pos.mpr hab)) _
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hQ (i : Fin n) : Continuous (Q i) :=
    (ContinuousLinearMap.apply ℝ ℝ (ordinaryCubeDirection n i)).continuous.comp hD
  have hMean : probabilityCellMean μ F = ordinaryClosedCubeMean n a b f :=
    ordinaryCubeProbability_integral n a b hab f hf.continuous
  have hVar : probabilityCellVariance μ F =
      c*(∫ z in ordinaryClosedCube n a b, (f z-ordinaryClosedCubeMean n a b f)^2) := by
    unfold probabilityCellVariance
    rw [hMean]
    exact ordinaryCubeProbability_integral n a b hab _
      ((hf.continuous.sub continuous_const).pow 2)
  have hDir (i : Fin n) : (∫ u, (Q i (φ u))^2 ∂μ) =
      c*(∫ z in ordinaryClosedCube n a b, (Q i z)^2) :=
    ordinaryCubeProbability_integral n a b hab _ ((hQ i).pow 2)
  have h := ordinaryCube_probabilityPoincare n a b hab f hf
  change probabilityCellVariance μ F ≤ (2:ℝ)^n*(b-a)^2*
    (∑ i : Fin n, ∫ u, (Q i (φ u))^2 ∂μ) at h
  simp_rw [hVar,hDir,← Finset.mul_sum] at h
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    _ ≤ (2:ℝ)^n*(b-a)^2*(c*(∑ i, ∫ z in ordinaryClosedCube n a b, (Q i z)^2)) := h
    _ = _ := by change _ = c*((2:ℝ)^n*(b-a)^2*(∑ i, ∫ z in ordinaryClosedCube n a b, (Q i z)^2)); ring

/-- The fixed Lebesgue cube estimate usable when the cell average is zero. -/
theorem ordinaryClosedCube_poincare_of_integral_zero (n : ℕ) (a b : ℝ) (hab : a < b)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f)
    (h0 : ∫ z in ordinaryClosedCube n a b, f z = 0) :
    (∫ z in ordinaryClosedCube n a b, (f z)^2) ≤
      (2:ℝ)^n * (b-a)^2 *
        ∑ i : Fin n, ∫ z in ordinaryClosedCube n a b,
          (fderiv ℝ f z (ordinaryCubeDirection n i))^2 := by
  simpa only [ordinaryClosedCubeMean,h0,mul_zero,sub_zero] using
    ordinaryClosedCube_poincare n a b hab f hf


/-- Literal translated axis-parallel closed coordinate cube. -/
def ordinaryShiftedClosedCube (n : ℕ) (v : Fin n → ℝ) (h : ℝ) : Set (Fin n → ℝ) :=
  Icc v (v + fun _ ↦ h)

/-- Half-open coordinate cube; in contrast to closed cubes these can be
used to give exactly disjoint grid cells. -/
def ordinaryHalfOpenCube (n : ℕ) (v : Fin n → ℝ) (h : ℝ) : Set (Fin n → ℝ) :=
  univ.pi (fun i ↦ Ioc (v i) (v i + h))

theorem ordinaryShiftedClosedCube_eq_image (n : ℕ) (v : Fin n → ℝ) (h : ℝ) :
    (fun x ↦ v+x) '' ordinaryClosedCube n 0 h = ordinaryShiftedClosedCube n v h := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hz' (i : Fin n) : z i ∈ Icc (0:ℝ) h := (mem_univ_pi.1 hz) i
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · exact le_add_of_nonneg_right (hz' i).1
    · exact add_le_add le_rfl (hz' i).2
  · intro hx
    refine ⟨x-v,?_,?_⟩
    · refine mem_univ_pi.2 (fun i ↦ ⟨?_,?_⟩)
      · exact sub_nonneg.mpr (hx.1 i)
      · have hb : x i ≤ v i+h := hx.2 i
        exact sub_le_iff_le_add.mpr (by linarith)
    · change v+(x-v)=x
      rw [add_comm v (x-v),sub_add_cancel]

/-- Genuine Lebesgue integral under translation of a coordinate cube. -/
theorem ordinaryShiftedClosedCube_integral (n : ℕ) (v : Fin n → ℝ) (h : ℝ)
    (g : (Fin n → ℝ) → ℝ) :
    (∫ x in ordinaryShiftedClosedCube n v h, g x) =
      ∫ z in ordinaryClosedCube n 0 h, g (v+z) := by
  rw [← ordinaryShiftedClosedCube_eq_image]
  exact (measurePreserving_add_left volume v).setIntegral_image_emb
    (MeasurableEquiv.addLeft v).measurableEmbedding g (ordinaryClosedCube n 0 h)

/-- A translated half-open cube has exactly the same restricted Lebesgue
integral as its closure: the faces carry zero measure. -/
theorem ordinaryHalfOpenCube_integral_eq_closed (n : ℕ) (v : Fin n → ℝ)
    (h : ℝ) (g : (Fin n → ℝ) → ℝ) :
    (∫ x in ordinaryHalfOpenCube n v h, g x) =
      ∫ x in ordinaryShiftedClosedCube n v h, g x :=
  setIntegral_congr_set (μ := volume) Measure.univ_pi_Ioc_ae_eq_Icc

theorem ordinaryShiftedCube_poincare_zero (n : ℕ) (v : Fin n → ℝ) (h : ℝ) (hh : 0 < h)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f)
    (h0 : ∫ x in ordinaryShiftedClosedCube n v h, f x = 0) :
    (∫ x in ordinaryShiftedClosedCube n v h, (f x)^2) ≤
      (2:ℝ)^n * h^2 *
        ∑ i : Fin n, ∫ x in ordinaryShiftedClosedCube n v h,
          (fderiv ℝ f x (ordinaryCubeDirection n i))^2 := by
  let g (z : Fin n → ℝ) := f (v+z)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_const.add contDiff_id)
  have hD (z : Fin n → ℝ) : fderiv ℝ g z = fderiv ℝ f (v+z) := by
    have hlin : HasFDerivAt (fun u : Fin n → ℝ ↦ v+u)
        (ContinuousLinearMap.id ℝ (Fin n → ℝ)) z := (hasFDerivAt_id z).const_add v
    have ht := ((hf.differentiable one_ne_zero (v+z)).hasFDerivAt.comp z hlin).fderiv
    simpa only [g,Function.comp_def,ContinuousLinearMap.comp_id] using ht
  have hgz : ∫ z in ordinaryClosedCube n 0 h, g z = 0 :=
    (ordinaryShiftedClosedCube_integral n v h f).symm.trans h0
  have hest := ordinaryClosedCube_poincare_of_integral_zero n 0 h hh g hg hgz
  simp only [sub_zero,hD] at hest
  simp only [ordinaryShiftedClosedCube_integral]
  exact hest

/-- The half-open form of cube Poincaré used in a finite disjoint tiling. -/
theorem ordinaryHalfOpenCube_poincare_zero (n : ℕ) (v : Fin n → ℝ) (h : ℝ) (hh : 0 < h)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f)
    (h0 : ∫ x in ordinaryHalfOpenCube n v h, f x = 0) :
    (∫ x in ordinaryHalfOpenCube n v h, (f x)^2) ≤
      (2:ℝ)^n * h^2 *
        ∑ i : Fin n, ∫ x in ordinaryHalfOpenCube n v h,
          (fderiv ℝ f x (ordinaryCubeDirection n i))^2 := by
  simp_rw [ordinaryHalfOpenCube_integral_eq_closed] at h0 ⊢
  exact ordinaryShiftedCube_poincare_zero n v h hh f hf h0


private theorem gridInterval_index (a h : ℝ) (N : ℕ)
    (x : ℝ) (hx : x ∈ Ioc a (a+(N:ℝ)*h)) :
    ∃ k : Fin N, x ∈ Ioc (a+((k.val:ℝ)*h)) (a+((k.val:ℝ)+1)*h) := by
  induction N with
  | zero => simp at hx
  | succ N ih =>
    by_cases hL : x ≤ a+(N:ℝ)*h
    · obtain ⟨k,hk⟩ := ih ⟨hx.1,hL⟩
      exact ⟨k.castSucc,hk⟩
    · refine ⟨Fin.last N,lt_of_not_ge hL,?_⟩
      exact (by simpa only [Fin.val_last,Nat.cast_succ] using hx.2)

def ordinaryGridCell (n N : ℕ) (v : Fin n → ℝ) (h : ℝ)
    (k : Fin n → Fin N) : Set (Fin n → ℝ) :=
  ordinaryHalfOpenCube n (fun i ↦ v i+(k i).val*h) h

theorem ordinaryGridCell_measurable (n N : ℕ) (v : Fin n → ℝ) (h : ℝ)
    (k : Fin n → Fin N) : MeasurableSet (ordinaryGridCell n N v h k) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc)

theorem ordinaryGridCell_subset_box (n N : ℕ) (v : Fin n → ℝ) {h : ℝ} (hh : 0 < h)
    (k : Fin n → Fin N) :
    ordinaryGridCell n N v h k ⊆ ordinaryHalfOpenCube n v (N*h) := by
  intro x hx
  refine mem_univ_pi.2 (fun i ↦ ?_)
  have hk := (mem_univ_pi.1 hx) i
  have ha : (0:ℝ) ≤ (k i).val := Nat.cast_nonneg _
  have hb : ((k i).val:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (k i).isLt
  change v i + (k i).val*h < x i ∧ x i ≤ (v i + (k i).val*h)+h at hk
  refine ⟨?_,?_⟩
  · exact (le_add_of_nonneg_right (mul_nonneg ha hh.le)).trans_lt hk.1
  · have hhm := mul_le_mul_of_nonneg_right hb hh.le
    exact hk.2.trans (by linarith)

theorem ordinaryGridCell_pairwiseDisjoint (n N : ℕ) (v : Fin n → ℝ) {h : ℝ} (hh : 0 < h) :
    Pairwise (Disjoint on (ordinaryGridCell n N v h)) := by
  intro k l hkl
  apply disjoint_left.2
  intro x hx hy
  apply hkl
  funext i
  by_contra hi
  have hx' := (mem_univ_pi.1 hx) i
  have hy' := (mem_univ_pi.1 hy) i
  change v i+(k i).val*h < x i ∧ x i ≤ (v i+(k i).val*h)+h at hx'
  change v i+(l i).val*h < x i ∧ x i ≤ (v i+(l i).val*h)+h at hy'
  rcases lt_or_gt_of_ne hi with hz | hz
  · have hkl' : ((k i).val:ℝ)+1 ≤ (l i).val := by
      exact_mod_cast Nat.succ_le_of_lt (show (k i).val < (l i).val from hz)
    have H := mul_le_mul_of_nonneg_right hkl' hh.le
    linarith [hx'.2,hy'.1]
  · have hlk' : ((l i).val:ℝ)+1 ≤ (k i).val := by
      exact_mod_cast Nat.succ_le_of_lt (show (l i).val < (k i).val from hz)
    have H := mul_le_mul_of_nonneg_right hlk' hh.le
    linarith [hy'.2,hx'.1]

/-- Exact finite tiling of a model cube by smaller half-open cubes. -/
theorem ordinaryGridCell_iUnion_eq (n N : ℕ) (v : Fin n → ℝ) {h : ℝ} (hh : 0 < h) :
    (⋃ k : Fin n → Fin N, ordinaryGridCell n N v h k) = ordinaryHalfOpenCube n v (N*h) := by
  apply eq_of_subset_of_subset
  · exact iUnion_subset (fun k ↦ ordinaryGridCell_subset_box n N v hh k)
  · intro x hx
    have hp (i : Fin n) : ∃ j : Fin N,
        x i ∈ Ioc (v i+(j.val:ℝ)*h) (v i+((j.val:ℝ)+1)*h) :=
      gridInterval_index (v i) h N (x i) ((mem_univ_pi.1 hx) i)
    choose k hk using hp
    refine mem_iUnion.2 ⟨k,mem_univ_pi.2 (fun i ↦ ?_)⟩
    change v i+(k i).val*h < x i ∧ x i ≤ v i+(k i).val*h+h
    exact ⟨(hk i).1, by linarith [(hk i).2]⟩

theorem ordinaryHalfOpenCube_integrable (n : ℕ) (v : Fin n → ℝ) (h : ℝ)
    (g : (Fin n → ℝ) → ℝ) (hg : Continuous g) :
    IntegrableOn g (ordinaryHalfOpenCube n v h) volume := by
  have hi : IntegrableOn g (ordinaryShiftedClosedCube n v h) volume :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  apply hi.mono_set
  intro x hx
  have hq := mem_univ_pi.1 hx
  exact ⟨fun i ↦ (hq i).1.le, fun i ↦ (hq i).2⟩

/-- Genuine finite additivity for the disjoint cube tiling and continuous integrands. -/
theorem ordinaryGrid_integral_eq_sum (n N : ℕ) (v : Fin n → ℝ) {h : ℝ} (hh : 0 < h)
    (g : (Fin n → ℝ) → ℝ) (hg : Continuous g) :
    (∫ x in ordinaryHalfOpenCube n v (N*h), g x) =
      ∑ k : Fin n → Fin N, ∫ x in ordinaryGridCell n N v h k, g x := by
  rw [← ordinaryGridCell_iUnion_eq n N v hh]
  exact integral_iUnion_fintype (ordinaryGridCell_measurable n N v h)
    (ordinaryGridCell_pairwiseDisjoint n N v hh)
    (fun k ↦ ordinaryHalfOpenCube_integrable n (fun i ↦ v i+(k i).val*h) h g hg)

/-- Finite measurements at mesh h: if all true integral cell averages
vanish, the cube L² norm is bounded by h² times the genuine derivative
energy, independently of the number of grid cells. -/
theorem ordinaryGrid_poincare_of_cellAverages_zero (n N : ℕ) (v : Fin n → ℝ)
    {h : ℝ} (hh : 0 < h) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f)
    (h0 : ∀ k : Fin n → Fin N, ∫ x in ordinaryGridCell n N v h k, f x = 0) :
    (∫ x in ordinaryHalfOpenCube n v (N*h), (f x)^2) ≤
      (2:ℝ)^n*h^2 * ∑ i : Fin n, ∫ x in ordinaryHalfOpenCube n v (N*h),
        (fderiv ℝ f x (ordinaryCubeDirection n i))^2 := by
  let Q (i : Fin n) (z : Fin n → ℝ) := (fderiv ℝ f z (ordinaryCubeDirection n i))^2
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hQ (i : Fin n) : Continuous (Q i) :=
    ((ContinuousLinearMap.apply ℝ ℝ (ordinaryCubeDirection n i)).continuous.comp hD).pow 2
  rw [ordinaryGrid_integral_eq_sum n N v hh _ (hf.continuous.pow 2)]
  calc
    _ ≤ ∑ k : Fin n → Fin N, ((2:ℝ)^n*h^2) * (∑ i : Fin n, ∫ x in ordinaryGridCell n N v h k, Q i x) :=
      Finset.sum_le_sum (fun k _ ↦ ordinaryHalfOpenCube_poincare_zero n
        (fun i ↦ v i+(k i).val*h) h hh f hf (h0 k))
    _ = ((2:ℝ)^n*h^2) * (∑ i : Fin n, ∑ k : Fin n → Fin N, ∫ x in ordinaryGridCell n N v h k, Q i x) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl
        (fun i _ ↦ (ordinaryGrid_integral_eq_sum n N v hh (Q i) (hQ i)).symm)


open WithLp
local notation "Eucl" => fun n : ℕ ↦ EuclideanSpace ℝ (Fin n)

def euclideanGridBox (n N : ℕ) (v : Fin n → ℝ) (h : ℝ) : Set (Eucl n) :=
  (toLp 2) '' ordinaryHalfOpenCube n v (N*h)

def euclideanGridCell (n N : ℕ) (v : Fin n → ℝ) (h : ℝ)
    (k : Fin n → Fin N) : Set (Eucl n) :=
  (toLp 2) '' ordinaryGridCell n N v h k

theorem euclidean_toLp_setIntegral (n : ℕ) (S : Set (Fin n → ℝ)) (g : Eucl n → ℝ) :
    (∫ x in (toLp 2) '' S, g x) = ∫ z in S, g (toLp 2 z) :=
  (PiLp.volume_preserving_toLp (Fin n)).setIntegral_image_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding g S

theorem euclideanGridBox_measurable (n N : ℕ) (v : Fin n → ℝ) (h : ℝ) :
    MeasurableSet (euclideanGridBox n N v h) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding.measurableSet_image.mpr
    (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc))

theorem euclideanGridBox_integrable (n N : ℕ) (v : Fin n → ℝ) (h : ℝ)
    (g : Eucl n → ℝ) (hg : Continuous g) : IntegrableOn g (euclideanGridBox n N v h) volume := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have hc : IsCompact (e '' ordinaryShiftedClosedCube n v (N*h)) :=
    (isCompact_Icc : IsCompact (ordinaryShiftedClosedCube n v (N*h))).image e.continuous
  have hs : ordinaryHalfOpenCube n v (N*h) ⊆ ordinaryShiftedClosedCube n v (N*h) := by
    intro x hx
    have hq := mem_univ_pi.1 hx
    exact ⟨fun i ↦ (hq i).1.le, fun i ↦ (hq i).2⟩
  exact (hg.continuousOn.integrableOn_compact hc).mono_set (Set.image_mono hs)

private theorem ordinaryCubeDirection_toLp_norm (n : ℕ) (i : Fin n) :
    ‖(toLp 2 (ordinaryCubeDirection n i) : Eucl n)‖ = 1 := by
  change ‖(PiLp.single 2 i (1:ℝ) : Eucl n)‖ = 1
  rw [PiLp.norm_single,norm_one]

/-- Finite grid estimate in the actual Euclidean metric and volume,
using the full Fréchet derivative operator norm, not a coordinate seminorm. -/
theorem euclideanGrid_scalar_poincare_zero (n N : ℕ) (v : Fin n → ℝ)
    {h : ℝ} (hh : 0 < h) (f : Eucl n → ℝ) (hf : ContDiff ℝ 1 f)
    (h0 : ∀ k : Fin n → Fin N, ∫ x in euclideanGridCell n N v h k, f x = 0) :
    (∫ x in euclideanGridBox n N v h, (f x)^2) ≤
      ((2:ℝ)^n*n)*h^2 * ∫ x in euclideanGridBox n N v h, ‖fderiv ℝ f x‖^2 := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  let F : (Fin n → ℝ) → ℝ := f ∘ L
  have hF : ContDiff ℝ 1 F := hf.comp L.contDiff
  have hF0 (k : Fin n → Fin N) : ∫ x in ordinaryGridCell n N v h k, F x = 0 := by
    have eq := euclidean_toLp_setIntegral n (ordinaryGridCell n N v h k) f
    exact eq.symm.trans (h0 k)
  have hD (z : Fin n → ℝ) :
      fderiv ℝ F z = (fderiv ℝ f (L z)).comp L :=
    ((hf.differentiable one_ne_zero (L z)).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  have hJF : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hJf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  let S := ordinaryHalfOpenCube n v (N*h)
  let P (x : Eucl n) := ‖fderiv ℝ f x‖^2
  have hNorm : Continuous (fun q : Eucl n →L[ℝ] ℝ ↦ ‖q‖) := continuous_norm
  have hPc : Continuous P := (hNorm.pow 2).comp hJf
  have hDir (i : Fin n) :
      (∫ z in S, (fderiv ℝ F z (ordinaryCubeDirection n i))^2) ≤ ∫ z in S, P (L z) := by
    have Hc : Continuous (fun z ↦ (fderiv ℝ F z (ordinaryCubeDirection n i))^2) :=
      ((ContinuousLinearMap.apply ℝ ℝ (ordinaryCubeDirection n i)).continuous.comp hJF).pow 2
    apply setIntegral_mono_on (ordinaryHalfOpenCube_integrable n v (N*h) _ Hc)
      (ordinaryHalfOpenCube_integrable n v (N*h) _ (hPc.comp L.continuous))
      (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc))
    intro z _
    rw [hD]
    change (fderiv ℝ f (L z) (L (ordinaryCubeDirection n i)))^2 ≤ ‖fderiv ℝ f (L z)‖^2
    have h := (fderiv ℝ f (L z)).le_opNorm (L (ordinaryCubeDirection n i))
    have hN : ‖L (ordinaryCubeDirection n i)‖ = 1 := ordinaryCubeDirection_toLp_norm n i
    rw [hN,mul_one] at h
    simpa only [Real.norm_eq_abs,sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  have hsum :
      (∑ i : Fin n, ∫ z in S, (fderiv ℝ F z (ordinaryCubeDirection n i))^2) ≤
        (n:ℝ) * (∫ z in S, P (L z)) := by
    calc
      _ ≤ ∑ _ : Fin n, ∫ z in S, P (L z) := Finset.sum_le_sum (fun i _ ↦ hDir i)
      _ = _ := by simp [nsmul_eq_mul]
  change (∫ x in (toLp 2) '' S, (f x)^2) ≤ _ * (∫ x in (toLp 2) '' S, P x)
  rw [euclidean_toLp_setIntegral,euclidean_toLp_setIntegral]
  calc
    _ ≤ (2:ℝ)^n*h^2 * (∑ i : Fin n, ∫ z in S, (fderiv ℝ F z (ordinaryCubeDirection n i))^2) :=
      ordinaryGrid_poincare_of_cellAverages_zero n N v hh F hF hF0
    _ ≤ (2:ℝ)^n*h^2 * ((n:ℝ) * (∫ z in S, P (L z))) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _))
    _ = _ := by
      change _ = (2^n*n)*h^2 * (∫ z in S, P (L z))
      ring


section VectorGrid
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Actual linear coordinate functional of a real finite-dimensional basis. -/
def gridBasisCoordinate {m : ℕ} (b : Module.Basis (Fin m) ℝ V) (i : Fin m) : V →L[ℝ] ℝ :=
  (b.coord i).toContinuousLinearMap

theorem norm_sq_le_gridBasis_coordinates {m : ℕ} (b : Module.Basis (Fin m) ℝ V) (x : V) :
    ‖x‖^2 ≤ (∑ i : Fin m, ‖b i‖)^2 * (∑ i : Fin m, (gridBasisCoordinate b i x)^2) := by
  let B : ℝ := ∑ i : Fin m, ‖b i‖
  let Q : ℝ := ∑ i : Fin m, (gridBasisCoordinate b i x)^2
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hh (i : Fin m) : ‖gridBasisCoordinate b i x‖ ≤ Real.sqrt Q := by
    apply (sq_le_sq₀ (norm_nonneg (gridBasisCoordinate b i x)) (Real.sqrt_nonneg Q)).mp
    rw [Real.sq_sqrt hQ,Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (gridBasisCoordinate b j x))
      (Finset.mem_univ i)
  have hxs : ‖x‖ ≤ B*Real.sqrt Q := by
    have hr : x = ∑ i : Fin m, gridBasisCoordinate b i x • b i := (b.sum_repr x).symm
    rw [hr,mul_comm B,Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hh i) (norm_nonneg _)))
  calc
    ‖x‖^2 ≤ (B*Real.sqrt Q)^2 :=
      (sq_le_sq₀ (norm_nonneg x) (mul_nonneg hB (Real.sqrt_nonneg Q))).mpr hxs
    _ = B^2*Q := by rw [mul_pow,Real.sq_sqrt hQ]

/-- The finite grid detects the native (L^2) mass of a genuine
finite-dimensional vector-valued function from finitely many linear
component averages. Its absorption constant is independent of the grid
resolution and of the function. -/
theorem euclideanGrid_vector_poincare_zero (n : ℕ) {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) :
    ∃ C ≥ 0, ∀ (N : ℕ) (v : Fin n → ℝ) (h : ℝ), 0 < h →
      ∀ F : Eucl n → V, ContDiff ℝ 1 F →
      (∀ (i : Fin m) (k : Fin n → Fin N),
        (∫ x in euclideanGridCell n N v h k, gridBasisCoordinate b i (F x)) = 0) →
      (∫ x in euclideanGridBox n N v h, ‖F x‖^2) ≤
        C*h^2*(∫ x in euclideanGridBox n N v h, ‖fderiv ℝ F x‖^2) := by
  let L := gridBasisCoordinate b
  let B : ℝ := ∑ i : Fin m, ‖b i‖
  let W : ℝ := (2:ℝ)^n*n
  let C : ℝ := B^2*W*(∑ i : Fin m, ‖L i‖^2)
  have hW : 0 ≤ W := mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
  refine ⟨C,mul_nonneg (mul_nonneg (sq_nonneg _) hW)
    (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)),?_⟩
  intro N v h hh F hF hz
  let S := euclideanGridBox n N v h
  let g (i : Fin m) : Eucl n → ℝ := fun x ↦ L i (F x)
  let J (x : Eucl n) : ℝ := ‖fderiv ℝ F x‖^2
  have hg (i : Fin m) : ContDiff ℝ 1 (g i) := (L i).contDiff.comp hF
  have hJ0 : Continuous (fun x : Eucl n →L[ℝ] V ↦ ‖x‖) := continuous_norm
  have hJ : Continuous J := (hJ0.pow 2).comp (hF.continuous_fderiv one_ne_zero)
  have hgn : Continuous (fun x : Eucl n →L[ℝ] ℝ ↦ ‖x‖) := continuous_norm
  have hSq : Continuous (fun x : V ↦ ‖x‖^2) :=
    (show Continuous (fun x : V ↦ ‖x‖) from continuous_norm).pow 2
  have hIn (i : Fin m) : IntegrableOn (fun x ↦ (g i x)^2) S volume :=
    euclideanGridBox_integrable n N v h _ ((hg i).continuous.pow 2)
  have hP (i : Fin m) :
      (∫ x in S, ‖fderiv ℝ (g i) x‖^2) ≤ ‖L i‖^2 * (∫ x in S, J x) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (euclideanGridBox_integrable n N v h _
      ((hgn.pow 2).comp ((hg i).continuous_fderiv one_ne_zero)))
      ((euclideanGridBox_integrable n N v h _ hJ).const_mul (‖L i‖^2))
      (euclideanGridBox_measurable n N v h)
    intro x _
    have hD : fderiv ℝ (g i) x = (L i).comp (fderiv ℝ F x) :=
      ((L i).hasFDerivAt.comp x ((hF.differentiable one_ne_zero x).hasFDerivAt)).fderiv
    change ‖fderiv ℝ (g i) x‖^2 ≤ ‖L i‖^2 * J x
    rw [hD]
    have hh := (L i).opNorm_comp_le (fderiv ℝ F x)
    calc
      ‖(L i).comp (fderiv ℝ F x)‖^2 ≤ (‖L i‖*‖fderiv ℝ F x‖)^2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hh
      _ = ‖L i‖^2 * J x := by rw [mul_pow]
  have hcoord (i : Fin m) :
      (∫ x in S, (g i x)^2) ≤ (W*h^2)*(‖L i‖^2 * (∫ x in S, J x)) :=
    (euclideanGrid_scalar_poincare_zero n N v hh (g i) (hg i) (hz i)).trans
      (mul_le_mul_of_nonneg_left (hP i) (mul_nonneg hW (sq_nonneg _)))
  calc
    (∫ x in S, ‖F x‖^2) ≤ ∫ x in S, B^2*(∑ i : Fin m, (g i x)^2) :=
      setIntegral_mono_on (euclideanGridBox_integrable n N v h _ (hSq.comp hF.continuous))
        ((integrable_finsetSum Finset.univ (fun i _ ↦ hIn i)).const_mul (B^2))
        (euclideanGridBox_measurable n N v h)
        (fun x _ ↦ norm_sq_le_gridBasis_coordinates b (F x))
    _ = B^2*(∑ i : Fin m, ∫ x in S, (g i x)^2) := by
      rw [integral_const_mul,integral_finsetSum Finset.univ (fun i _ ↦ hIn i)]
    _ ≤ B^2*(∑ i : Fin m, (W*h^2)*(‖L i‖^2 * (∫ x in S, J x))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hcoord i)) (sq_nonneg _)
    _ = _ := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
      change B^2*((W*h^2)*((∑ i, ‖L i‖^2)*(∫ x in S, J x))) =
        (B^2*W*(∑ i, ‖L i‖^2))*h^2*(∫ x in S, J x)
      ring

end VectorGrid


open scoped Manifold
open Module Ch17HodgeStar Ch17HodgeCovector Ch17HodgeOverlap Ch17VariableHodgeStar
  Ch17HodgePositivity Ch17NativeChartDensity Ch17NativeFiniteCover Ch17FlatTwoGaffney
  Ch30CartanPrincipal Ch15ChartNaturality Ch17ManifoldHodgeLaplacian

local notation "AltTwo" => NativeAlt K 2
local notation "HFrame" => Basis (Fin 4) ℝ K
local notation "λ₄" => (volume : Measure K)

def nativeGridOrigin (q : K) (r : ℝ) : Fin 4 → ℝ := fun i ↦ q i-r/2

def nativeInnerOpenGridCube (q : K) (r : ℝ) : Set K :=
  (toLp 2) '' (univ.pi fun i ↦ Ioo (nativeGridOrigin q r i) (nativeGridOrigin q r i+r))

theorem nativeFourBallCore_subset_grid (q : K) {r h : ℝ} {N : ℕ} (hmesh : (N:ℝ)*h = r) :
    Metric.ball q (r/2) ⊆ euclideanGridBox 4 N (nativeGridOrigin q r) h := by
  intro x hx
  have hn : ‖x-q‖ < r/2 := by simpa only [Metric.mem_ball,dist_eq_norm] using hx
  refine ⟨ofLp x, mem_univ_pi.2 (fun i ↦ ?_), by simp⟩
  have hi : ‖(x-q) i‖ ≤ ‖x-q‖ := PiLp.norm_apply_le _ _
  change |x i-q i| ≤ ‖x-q‖ at hi
  have H := abs_lt.mp (hi.trans_lt hn)
  change x i ∈ Ioc (q i-r/2) ((q i-r/2)+(N:ℝ)*h)
  rw [hmesh]
  exact ⟨by linarith [H.1],by linarith [H.2]⟩

theorem nativeFourGrid_subset_closed_inner (q : K) {r h : ℝ} {N : ℕ}
    (hr : 0 < r) (hmesh : (N:ℝ)*h = r) :
    euclideanGridBox 4 N (nativeGridOrigin q r) h ⊆ Metric.closedBall q r := by
  rintro _ ⟨y,hy,rfl⟩
  let x : K := toLp 2 y
  have H (i : Fin 4) : |(x-q) i| ≤ r/2 := by
    have hi := (mem_univ_pi.1 hy) i
    change y i ∈ Ioc (q i-r/2) ((q i-r/2)+(N:ℝ)*h) at hi
    rw [hmesh] at hi
    change |y i-q i| ≤ r/2
    exact abs_le.2 ⟨by linarith [hi.1],by linarith [hi.2]⟩
  change dist x q ≤ r
  rw [dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) hr.le,EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin 4, (r/2)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hh := (sq_le_sq₀ (abs_nonneg ((x-q) i)) (by positivity : 0 ≤ r/2)).2 (H i)
      simpa only [sq_abs] using hh
    _ = _ := by simp; ring

theorem nativeInnerOpenGridCube_subset_inner (q : K) {r : ℝ} (hr : 0 < r) :
    nativeInnerOpenGridCube q r ⊆ Metric.ball q r := by
  rintro _ ⟨y,hy,rfl⟩
  let x : K := toLp 2 y
  have H (i : Fin 4) : |(x-q) i| < r/2 := by
    have hi := (mem_univ_pi.1 hy) i
    change y i ∈ Ioo (q i-r/2) ((q i-r/2)+r) at hi
    change |y i-q i| < r/2
    exact abs_lt.2 ⟨by linarith [hi.1],by linarith [hi.2]⟩
  change dist x q < r
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) hr.le,EuclideanSpace.real_norm_sq_eq]
  calc
    _ < ∑ _ : Fin 4, (r/2)^2 := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      have hh := (sq_lt_sq₀ (abs_nonneg ((x-q) i)) (by positivity : 0 ≤ r/2)).2 (H i)
      simpa only [sq_abs] using hh
    _ = _ := by simp; ring

/-- Replacing the half-open grid box by its open interior changes no
Euclidean Bochner integral; this removes the touching boundary corners. -/
theorem nativeFourGrid_integral_eq_open (q : K) {r h : ℝ} {N : ℕ}
    (hmesh : (N:ℝ)*h = r) (g : K → ℝ) :
    (∫ x in euclideanGridBox 4 N (nativeGridOrigin q r) h, g x ∂λ₄) =
      ∫ x in nativeInnerOpenGridCube q r, g x ∂λ₄ := by
  unfold euclideanGridBox nativeInnerOpenGridCube ordinaryHalfOpenCube
  rw [hmesh,euclidean_toLp_setIntegral,euclidean_toLp_setIntegral]
  exact setIntegral_congr_set
    (Measure.univ_pi_Ioc_ae_eq_Icc.trans Measure.univ_pi_Ioo_ae_eq_Icc.symm)

theorem euclideanGridCell_subset_box (n N : ℕ) (v : Fin n → ℝ) {h : ℝ}
    (hh : 0 < h) (k : Fin n → Fin N) :
    euclideanGridCell n N v h k ⊆ euclideanGridBox n N v h :=
  Set.image_mono (ordinaryGridCell_subset_box n N v hh k)

theorem euclideanGridCell_measurable (n N : ℕ) (v : Fin n → ℝ) (h : ℝ)
    (k : Fin n → Fin N) :
    MeasurableSet (euclideanGridCell n N v h k) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding.measurableSet_image.mpr
    (ordinaryGridCell_measurable n N v h k)


/-- Six genuine alternating covectors, indexed by the six increasing
pairs of a real four-dimensional basis. -/
def nativeHodgeGridBasis (b : HFrame) : Basis (Fin 6) ℝ AltTwo :=
  ((b.exteriorPower 2).map (exteriorEquivCAM b 2)).reindex Ch17HodgeFrameFour.pairEnum.symm

local instance nativeFourTwoCovector_finite : FiniteDimensional ℝ AltTwo :=
  Module.Finite.of_basis (nativeHodgeGridBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)

theorem nativeInnerOpenGridCube_measurable (q : K) (r : ℝ) :
    MeasurableSet (nativeInnerOpenGridCube q r) :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding.measurableSet_image.mpr
    (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioo))

section HodgeGrid
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M]

/-- The measurement is the true cell integral of a linear native
two-form coordinate, not a chosen sampled value or a presumed norm. -/
def nativeHodgeGridMoment (b : HFrame) (p : M) (r : ℝ) (N : ℕ) (h : ℝ)
    (i : Fin 6) (k : Fin 4 → Fin N) (A : Form K M 2) : ℝ :=
  ∫ x in euclideanGridCell 4 N (nativeGridOrigin (chartAt K p p) r) h k,
    gridBasisCoordinate (nativeHodgeGridBasis b) i (Form.inChart A p x) ∂λ₄

/-- Transfer the finite grid estimate to an actual native smooth chart
two-form. The smaller coordinate ball is covered by the grid; the open
grid box stays inside the derivative estimate ball up to null faces.
The chosen cutoff changes neither the measured form nor its derivative
where the estimate uses it. -/
theorem nativeHodgeGridKernel_local (b : HFrame) :
    ∃ C ≥ 0, ∀ (g : RiemannianMetric K M) (p : M) (P : NativeHodgePatch b g p)
      (N : ℕ) (h : ℝ), 0 < h → (N:ℝ)*h = P.r →
      ∀ A : Form K M 2, A.IsSmooth →
      (∀ (i : Fin 6) (k : Fin 4 → Fin N), nativeHodgeGridMoment b p P.r N h i k A = 0) →
      nativeChartTwoL2Mass A p P.core ≤ C*h^2 *
        (∫ x in P.inner, ‖fderiv ℝ (Form.inChart A p) x‖^2 ∂λ₄) := by
  obtain ⟨C,hC,hGrid⟩ := euclideanGrid_vector_poincare_zero 4 (nativeHodgeGridBasis b)
  refine ⟨C,hC,?_⟩
  intro g p P N h hh hmesh A hA h0
  let q := chartAt K p p
  let S := euclideanGridBox 4 N (nativeGridOrigin q P.r) h
  let T := nativeInnerOpenGridCube q P.r
  have hS : S ⊆ Metric.closedBall q P.r := nativeFourGrid_subset_closed_inner q P.rpos hmesh
  have hT : T ⊆ P.inner := nativeInnerOpenGridCube_subset_inner q P.rpos
  have hcore : P.core ⊆ S := nativeFourBallCore_subset_grid q hmesh
  let φ : ContDiffBump q :=
    { rIn := (P.r+P.R)/2
      rOut := (P.r+3*P.R)/4
      rIn_pos := by linarith [P.rpos,P.rltR]
      rIn_lt_rOut := by linarith [P.rltR] }
  let χ : K → ℝ := φ
  have hcut : tsupport χ ⊆ P.outer := by
    change tsupport (φ : K → ℝ) ⊆ P.outer
    rw [φ.tsupport_eq]
    intro x hx
    have hhx : dist x q ≤ (P.r+3*P.R)/4 := hx
    exact Metric.mem_closedBall.2 (hhx.trans (by linarith [P.rltR]))
  let F := flatCoefficients (nativeChartCutoffExtension p χ A)
  have hFInf : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) F :=
    (isSmooth_flatForm_iff _).mp
      (nativeChartCutoffExtension_isSmooth p χ φ.contDiff (hcut.trans P.outer_subset) A hA)
  have h1 : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 (show (1 : ℕ∞) ≤ ⊤ from le_top)
  have hF : ContDiff ℝ 1 F := hFInf.of_le h1
  have hE (x : K) (hx : x ∈ Metric.closedBall q P.r) :
      F =ᶠ[nhds x] Form.inChart A p := by
    have hxr : dist x q ≤ P.r := hx
    have hx' : x ∈ Metric.ball q φ.rIn :=
      Metric.mem_ball.2 (hxr.trans_lt (by change P.r < (P.r+P.R)/2; linarith [P.rltR]))
    filter_upwards [φ.eventuallyEq_one_of_mem_ball hx'] with y hy
    change χ y • Form.inChart A p y = Form.inChart A p y
    change χ y = 1 at hy
    rw [hy,one_smul]
  have hF0 (i : Fin 6) (k : Fin 4 → Fin N) :
      (∫ x in euclideanGridCell 4 N (nativeGridOrigin q P.r) h k,
        gridBasisCoordinate (nativeHodgeGridBasis b) i (F x) ∂λ₄) = 0 := by
    rw [← h0 i k]
    exact setIntegral_congr_fun (euclideanGridCell_measurable 4 N _ _ k) (fun x hx ↦ by
      rw [(hE x (hS (euclideanGridCell_subset_box 4 N _ hh k hx))).eq_of_nhds])
  have hFNorm : Continuous (fun x ↦ ‖F x‖^2) :=
    ((show Continuous (fun c : AltTwo ↦ ‖c‖) from continuous_norm).pow 2).comp hF.continuous
  have hiF : IntegrableOn (fun x ↦ ‖F x‖^2) S λ₄ :=
    euclideanGridBox_integrable 4 N _ h _ hFNorm
  have hL : nativeChartTwoL2Mass A p P.core ≤ ∫ x in S, ‖F x‖^2 ∂λ₄ := by
    unfold nativeChartTwoL2Mass
    have heq : (∫ x in P.core, ‖Form.inChart A p x‖^2 ∂λ₄) =
        ∫ x in P.core, ‖F x‖^2 ∂λ₄ :=
      setIntegral_congr_fun (show MeasurableSet P.core from Metric.isOpen_ball.measurableSet)
        (fun x hx ↦ congrArg (fun z : AltTwo ↦ ‖z‖^2) ((hE x (hS (hcore hx))).eq_of_nhds).symm)
    rw [heq]
    exact setIntegral_mono_set hiF (ae_of_all _ (fun _ ↦ sq_nonneg _)) (ae_of_all _ hcore)
  have hD (x : K) (hx : x ∈ T) : fderiv ℝ F x = fderiv ℝ (Form.inChart A p) x := by
    exact (hE x (Metric.mem_closedBall.2 (Metric.mem_ball.1 (hT hx)).le)).fderiv_eq
  have hDi : IntegrableOn (fun x ↦ ‖fderiv ℝ (Form.inChart A p) x‖^2) P.inner λ₄ :=
    ((nativeChartDerivative_compactIntegrable P.frame A hA p P.outer_compact P.outer_subset).1).mono_set
      P.inner_subset_outer
  have hDle :
      (∫ x in S, ‖fderiv ℝ F x‖^2 ∂λ₄) ≤
      ∫ x in P.inner, ‖fderiv ℝ (Form.inChart A p) x‖^2 ∂λ₄ := by
    rw [nativeFourGrid_integral_eq_open q hmesh]
    rw [setIntegral_congr_fun (nativeInnerOpenGridCube_measurable q P.r)
      (g := fun x ↦ ‖fderiv ℝ (Form.inChart A p) x‖^2) (fun x hx ↦ by rw [hD x hx])]
    exact setIntegral_mono_set hDi (ae_of_all _ (fun _ ↦ sq_nonneg _)) (ae_of_all _ hT)
  exact hL.trans ((hGrid N (nativeGridOrigin q P.r) h hh F hF hF0).trans
    (mul_le_mul_of_nonneg_left hDle (mul_nonneg hC (sq_nonneg _))))

end HodgeGrid


private theorem exists_gridMesh_sq_small (C r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ (N : ℕ) (h : ℝ), 0 < h ∧ (N:ℝ)*h = r ∧ C*h^2 ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (C*r^2/ε))
  have hn1 : (1:ℝ) < N := (le_max_left _ _).trans_lt hN
  have hn : (0:ℝ) < N := zero_lt_one.trans hn1
  have hq := (le_max_right (1:ℝ) (C*r^2/ε)).trans_lt hN
  have hCR : C*r^2 < (N:ℝ)*ε := (div_lt_iff₀ hε).1 hq
  have hnN : (N:ℝ) ≤ (N:ℝ)^2 := by
    have H := mul_le_mul_of_nonneg_right hn1.le hn.le
    rwa [one_mul,← pow_two] at H
  let h := r/(N:ℝ)
  refine ⟨N,h,div_pos hr hn,?_,?_⟩
  · dsimp [h]
    field_simp [hn.ne']
  · apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hn)).mp
    calc
      C*h^2*(N:ℝ)^2 = C*r^2 := by dsimp [h]; field_simp [hn.ne']
      _ ≤ (N:ℝ)*ε := hCR.le
      _ ≤ ε*(N:ℝ)^2 := by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_right hnN hε.le

section HarmonicSeparation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M] [T2Space M] [CompactSpace M]

/-- A genuine finite list of native chart cell moments has trivial
kernel on the harmonic two-forms of an actual compact oriented
four-manifold. The grid mesh is chosen from the proven bounds. -/
theorem nativeHarmonicTwo_exists_separating_grid (b : HFrame) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) :
    ∃ t : Finset M, ∃ P : (i : ↥t) → NativeHodgePatch b g i.val,
      ∃ N : ↥t → ℕ, ∃ h : ↥t → ℝ,
      (∀ i, 0 < h i ∧ (N i:ℝ)*h i = (P i).r) ∧
      ∀ A : Form K M 2, A.IsSmooth → A.exteriorDerivative = 0 →
        manifoldMetricCodifferential b (k := 1) (by decide) g A = 0 →
        (∀ (i : ↥t) (j : Fin 6) (k : Fin 4 → Fin (N i)),
          nativeHodgeGridMoment b i.val (P i).r (N i) (h i) j k A = 0) → A = 0 := by
  classical
  obtain ⟨t,P,B,hB,C,hC,_,hLow,hHigh⟩ :=
    nativeHarmonicTwo_finiteCover_operatorEstimate b ho g hg
  obtain ⟨W,hW,hLocal⟩ := nativeHodgeGridKernel_local (M := M) b
  let ε : ℝ := 1/(1+B*C)
  have hBC : 0 ≤ B*C := mul_nonneg hB.le hC
  have hd : 0 < 1+B*C := by linarith
  have hε : 0 < ε := div_pos zero_lt_one hd
  have hex (i : ↥t) := exists_gridMesh_sq_small W (P i).r ε (P i).rpos hε
  choose N h hh hin hsmall using hex
  refine ⟨t,P,N,h,fun i ↦ ⟨hh i,hin i⟩,?_⟩
  intro A hA hD hδ hz
  by_contra hA0
  let H := nativeCompactTwoHodgeMass b g A
  have hH : 0 < H := nativeCompactTwoHodgeMass_pos b ho g hg A hA hA0
  let L (i : ↥t) := nativeChartTwoL2Mass A i.val (P i).core
  let Q (i : ↥t) := ∫ x in (P i).inner, ‖fderiv ℝ (Form.inChart A i.val) x‖^2 ∂λ₄
  have hQ0 (i : ↥t) : 0 ≤ Q i :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun _ _ ↦ sq_nonneg _)
  have hsumQ : (∑ i, Q i) ≤ C*H := by
    apply le_trans _ (hHigh A hA hD hδ)
    apply Finset.sum_le_sum
    intro i _
    exact le_add_of_nonneg_left
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun _ _ ↦ sq_nonneg _))
  have hL (i : ↥t) : L i ≤ ε*Q i :=
    (hLocal g i.val (P i) (N i) (h i) (hh i) (hin i) A hA (hz i)).trans
      (mul_le_mul_of_nonneg_right (hsmall i) (hQ0 i))
  have hfactor : B*ε*C < 1 := by
    have eq : B*ε*C = (B*C)/(1+B*C) := by dsimp [ε]; ring
    rw [eq]
    exact (div_lt_one hd).2 (by linarith)
  have hcontra : H < H := calc
    H ≤ B*(∑ i, L i) := hLow A hA
    _ ≤ B*(∑ i, ε*Q i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ hL i)) hB.le
    _ = B*(ε*(∑ i, Q i)) := congrArg (fun z : ℝ ↦ B*z) (Finset.mul_sum _ _ _).symm
    _ ≤ B*(ε*(C*H)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumQ hε.le) hB.le
    _ = (B*ε*C)*H := by ring
    _ < H := by simpa only [one_mul] using mul_lt_mul_of_pos_right hfactor hH
  exact (lt_irrefl H) hcontra

end HarmonicSeparation


section NativeHarmonicLinear
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M]

omit [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M] in
private theorem nativeGrid_chart_add {k : ℕ} (A B : Form K M k) (p : M) :
    Form.inChart (A+B) p = Form.inChart A p + Form.inChart B p := by
  funext y
  ext v
  rfl

omit [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M] in
private theorem nativeGrid_chart_smul {k : ℕ} (r : ℝ) (A : Form K M k) (p : M) :
    Form.inChart (r • A) p = r • Form.inChart A p := by
  funext y
  ext v
  rfl

omit [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M] in
private theorem nativeGrid_smooth_add {k : ℕ} (A B : Form K M k) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (A+B).IsSmooth := by
  intro p
  rw [nativeGrid_chart_add]
  exact (hA p).add (hB p)

omit [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M] in
private theorem nativeGrid_smooth_smul {k : ℕ} (r : ℝ) (A : Form K M k) (hA : A.IsSmooth) :
    (r • A).IsSmooth := by
  intro p
  rw [nativeGrid_chart_smul]
  exact (hA p).const_smul r

omit [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M] in
private theorem nativeGrid_smooth_zero {k : ℕ} : (0 : Form K M k).IsSmooth := by
  intro p
  have h : Form.inChart (0 : Form K M k) p = fun _ ↦ 0 := by
    funext y
    ext v
    rfl
  rw [h]
  exact contDiffOn_const

omit [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M] in
private theorem nativeGrid_d_add {k : ℕ} (A B : Form K M k) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (A+B).exteriorDerivative = A.exteriorDerivative+B.exteriorDerivative := by
  funext p
  let s := (chartAt K p).target
  let y := chartAt K p p
  have hy : y ∈ s := (chartAt K p).map_source (mem_chart_source K p)
  have hs : UniqueDiffWithinAt ℝ s y := (chartAt K p).open_target.uniqueDiffOn y hy
  have hne : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by decide
  have hda := (hA p y hy).differentiableWithinAt hne
  have hdb := (hB p y hy).differentiableWithinAt hne
  let T : K →L[ℝ] K := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) (chartAt K p) p
  change (extDerivWithin (Form.inChart (A+B) p) s y).compContinuousLinearMap T =
    (extDerivWithin (Form.inChart A p) s y).compContinuousLinearMap T +
    (extDerivWithin (Form.inChart B p) s y).compContinuousLinearMap T
  rw [nativeGrid_chart_add,extDerivWithin_add hs hda hdb]
  rfl

omit [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M] in
private theorem nativeGrid_d_smul {k : ℕ} (r : ℝ) (A : Form K M k) :
    (r • A).exteriorDerivative = r • A.exteriorDerivative := by
  funext p
  let s := (chartAt K p).target
  let y := chartAt K p p
  have hy : y ∈ s := (chartAt K p).map_source (mem_chart_source K p)
  have hs : UniqueDiffWithinAt ℝ s y := (chartAt K p).open_target.uniqueDiffOn y hy
  let T : K →L[ℝ] K := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) (chartAt K p) p
  change (extDerivWithin (Form.inChart (r • A) p) s y).compContinuousLinearMap T =
    r • (extDerivWithin (Form.inChart A p) s y).compContinuousLinearMap T
  rw [nativeGrid_chart_smul,extDerivWithin_smul r _ hs]
  rfl

omit [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M] in
private theorem nativeGrid_d_zero {k : ℕ} : (0 : Form K M k).exteriorDerivative = 0 := by
  simpa only [zero_smul] using nativeGrid_d_smul (0:ℝ) (0 : Form K M k)

private theorem nativeGrid_star_add {k l : ℕ} (b : HFrame) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (h : k+l=4) (A B : Form K M k) :
    manifoldHodgeStar b h g (A+B) = manifoldHodgeStar b h g A + manifoldHodgeStar b h g B := by
  apply form_eq_of_inChart
  intro p y hy
  rw [manifoldHodgeStar_inChart b ho h g _ p hy,nativeGrid_chart_add]
  change starInChart b h g (A+B) p y =
    Form.inChart (manifoldHodgeStar b h g A) p y + Form.inChart (manifoldHodgeStar b h g B) p y
  rw [manifoldHodgeStar_inChart b ho h g A p hy,manifoldHodgeStar_inChart b ho h g B p hy]
  unfold starInChart
  rw [nativeGrid_chart_add]
  change coordinateHodgeStar b h _ (Form.inChart A p y + Form.inChart B p y) =
    coordinateHodgeStar b h _ _ + coordinateHodgeStar b h _ _
  obtain ⟨c,hg,hc⟩ := metric_exists_oriented_orthonormal_basis b (metricInChart g p y)
  rw [coordinateHodgeStar_eq_of_orthonormal_reference b c h _ hg hc,
    coordinateHodgeStar_eq_of_orthonormal_reference b c h _ hg hc,
    coordinateHodgeStar_eq_of_orthonormal_reference b c h _ hg hc,map_add]

private theorem nativeGrid_star_smul {k l : ℕ} (b : HFrame) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (h : k+l=4) (r : ℝ) (A : Form K M k) :
    manifoldHodgeStar b h g (r • A) = r • manifoldHodgeStar b h g A := by
  apply form_eq_of_inChart
  intro p y hy
  rw [manifoldHodgeStar_inChart b ho h g _ p hy,nativeGrid_chart_smul]
  change starInChart b h g (r • A) p y = r • Form.inChart (manifoldHodgeStar b h g A) p y
  rw [manifoldHodgeStar_inChart b ho h g A p hy]
  unfold starInChart
  rw [nativeGrid_chart_smul]
  change coordinateHodgeStar b h _ (r • Form.inChart A p y) = r • coordinateHodgeStar b h _ _
  obtain ⟨c,hg,hc⟩ := metric_exists_oriented_orthonormal_basis b (metricInChart g p y)
  rw [coordinateHodgeStar_eq_of_orthonormal_reference b c h _ hg hc,
    coordinateHodgeStar_eq_of_orthonormal_reference b c h _ hg hc,map_smul]

private theorem nativeGrid_two_le_four : 1+1 ≤ 4 := by decide

private theorem nativeGrid_delta_formula (b : HFrame) (g : RiemannianMetric K M) (A : Form K M 2) :
    manifoldMetricCodifferential b (k := 1) nativeGrid_two_le_four g A =
      ((-1 : ℝ)^13) • manifoldHodgeStar b (rfl : 3+1=4) g
        (manifoldHodgeStar b (rfl : 2+2=4) g A).exteriorDerivative := rfl

private theorem nativeGrid_delta_add (b : HFrame) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)
    (A B : Form K M 2) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    manifoldMetricCodifferential b (k := 1) nativeGrid_two_le_four g (A+B) =
      manifoldMetricCodifferential b (k := 1) nativeGrid_two_le_four g A +
      manifoldMetricCodifferential b (k := 1) nativeGrid_two_le_four g B := by
  have hsA := manifoldHodgeStar_isSmooth b ho (rfl : 2+2=4) g hg A hA
  have hsB := manifoldHodgeStar_isSmooth b ho (rfl : 2+2=4) g hg B hB
  simp only [nativeGrid_delta_formula]
  rw [nativeGrid_star_add b g ho,nativeGrid_d_add _ _ hsA hsB,nativeGrid_star_add b g ho,smul_add]

private theorem nativeGrid_delta_smul (b : HFrame) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) (r : ℝ) (A : Form K M 2) :
    manifoldMetricCodifferential b (k := 1) nativeGrid_two_le_four g (r • A) =
      r • manifoldMetricCodifferential b (k := 1) nativeGrid_two_le_four g A := by
  simp only [nativeGrid_delta_formula]
  rw [nativeGrid_star_smul b g ho,nativeGrid_d_smul,nativeGrid_star_smul b g ho,
    smul_smul,smul_smul,mul_comm]

private theorem nativeGrid_delta_zero (b : HFrame) (g : RiemannianMetric K M)
    (ho : PositiveAtlas b M) :
    manifoldMetricCodifferential b (k := 1) nativeGrid_two_le_four g (0 : Form K M 2) = 0 := by
  simpa only [zero_smul] using nativeGrid_delta_smul b g ho (0:ℝ) (0 : Form K M 2)

/-- The actual smooth, closed and coclosed native two-forms are a real
linear subspace. Additivity is proved on smooth forms, not postulated as
global linearity of a derivative on arbitrary (possibly nonsmooth) sections. -/
def nativeHarmonicTwoSubmodule (b : HFrame) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) :
    Submodule ℝ (Form K M 2) where
  carrier := {A | A.IsSmooth ∧ A.exteriorDerivative = 0 ∧
    manifoldMetricCodifferential b (k := 1) nativeGrid_two_le_four g A = 0}
  zero_mem' := ⟨nativeGrid_smooth_zero,nativeGrid_d_zero,nativeGrid_delta_zero b g ho⟩
  add_mem' := by
    rintro A B ⟨hA,hdA,hδA⟩ ⟨hB,hdB,hδB⟩
    exact ⟨nativeGrid_smooth_add A B hA hB,
      by rw [nativeGrid_d_add A B hA hB,hdA,hdB,add_zero],
      by rw [nativeGrid_delta_add b g ho hg A B hA hB,hδA,hδB,add_zero]⟩
  smul_mem' := by
    rintro r A ⟨hA,hdA,hδA⟩
    exact ⟨nativeGrid_smooth_smul r A hA,
      by rw [nativeGrid_d_smul,hdA,smul_zero],
      by rw [nativeGrid_delta_smul b g ho,hδA,smul_zero]⟩

theorem mem_nativeHarmonicTwoSubmodule (b : HFrame) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) (A : Form K M 2) :
    A ∈ nativeHarmonicTwoSubmodule b ho g hg ↔
      A.IsSmooth ∧ A.exteriorDerivative = 0 ∧
        manifoldMetricCodifferential b (k := 1) nativeGrid_two_le_four g A = 0 := Iff.rfl

end NativeHarmonicLinear

section MomentLinear
variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M]

private theorem nativeHodgeGridMoment_integrable (b : HFrame) (g : RiemannianMetric K M)
    (p : M) (P : NativeHodgePatch b g p) (N : ℕ) (h : ℝ) (hh : 0 < h)
    (hm : (N:ℝ)*h = P.r) (i : Fin 6) (k : Fin 4 → Fin N)
    (A : Form K M 2) (hA : A.IsSmooth) :
    IntegrableOn (fun x ↦ gridBasisCoordinate (nativeHodgeGridBasis b) i (Form.inChart A p x))
      (euclideanGridCell 4 N (nativeGridOrigin (chartAt K p p) P.r) h k) λ₄ := by
  let q := chartAt K p p
  let L := gridBasisCoordinate (nativeHodgeGridBasis b) i
  have hc : ContinuousOn (fun x ↦ L (Form.inChart A p x)) P.outer :=
    L.continuous.comp_continuousOn ((hA p).continuousOn.mono P.outer_subset)
  have hcell := (euclideanGridCell_subset_box 4 N (nativeGridOrigin q P.r) hh k).trans
    (nativeFourGrid_subset_closed_inner q P.rpos hm)
  have hOut : Metric.closedBall q P.r ⊆ P.outer := by
    intro x hx
    exact Metric.mem_closedBall.2 ((Metric.mem_closedBall.1 hx).trans P.rltR.le)
  exact (hc.integrableOn_compact P.outer_compact).mono_set (hcell.trans hOut)

private theorem nativeHodgeGridMoment_add (b : HFrame) (g : RiemannianMetric K M)
    (p : M) (P : NativeHodgePatch b g p) (N : ℕ) (h : ℝ) (hh : 0 < h)
    (hm : (N:ℝ)*h = P.r) (i : Fin 6) (k : Fin 4 → Fin N)
    (A B : Form K M 2) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    nativeHodgeGridMoment b p P.r N h i k (A+B) =
      nativeHodgeGridMoment b p P.r N h i k A + nativeHodgeGridMoment b p P.r N h i k B := by
  unfold nativeHodgeGridMoment
  rw [nativeGrid_chart_add]
  simp only [Pi.add_apply,map_add]
  exact integral_add (nativeHodgeGridMoment_integrable b g p P N h hh hm i k A hA)
    (nativeHodgeGridMoment_integrable b g p P N h hh hm i k B hB)

omit [IsManifold 𝓘(ℝ,K) ((⊤ : ℕ∞) : ℕ∞ω) M] in
private theorem nativeHodgeGridMoment_smul (b : HFrame)
    (p : M) (R : ℝ) (N : ℕ) (h : ℝ) (i : Fin 6) (k : Fin 4 → Fin N)
    (r : ℝ) (A : Form K M 2) :
    nativeHodgeGridMoment b p R N h i k (r • A) =
      r * nativeHodgeGridMoment b p R N h i k A := by
  unfold nativeHodgeGridMoment
  rw [nativeGrid_chart_smul]
  simp only [Pi.smul_apply,map_smul,smul_eq_mul,integral_const_mul]

variable [T2Space M] [CompactSpace M]

/-- Actual finite dimensionality in degree two on a compact oriented
smooth four-manifold for the original native operators. The proof uses
only the concrete finite grid moments as its separating linear map;
it does not assume analytic compactness or elliptic spectral theory. -/
theorem nativeHarmonicTwo_finiteDimensional (b : HFrame) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) :
    FiniteDimensional ℝ (nativeHarmonicTwoSubmodule b ho g hg) := by
  classical
  obtain ⟨t,P,N,h,hmesh,hkill⟩ := nativeHarmonicTwo_exists_separating_grid b ho g hg
  let J := Σ i : ↥t, Fin 6 × (Fin 4 → Fin (N i))
  letI : Fintype J := inferInstanceAs (Fintype (Σ i : ↥t, Fin 6 × (Fin 4 → Fin (N i))))
  let S := nativeHarmonicTwoSubmodule b ho g hg
  let L : S →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun A j ↦ nativeHodgeGridMoment b j.1.val (P j.1).r (N j.1) (h j.1)
        j.2.1 j.2.2 A.val
      map_add' := by
        intro A B
        funext j
        change nativeHodgeGridMoment b j.1.val (P j.1).r (N j.1) (h j.1)
          j.2.1 j.2.2 (A.val+B.val) = _
        exact nativeHodgeGridMoment_add b g j.1.val (P j.1) (N j.1) (h j.1)
          (hmesh j.1).1 (hmesh j.1).2 j.2.1 j.2.2 A.val B.val A.property.1 B.property.1
      map_smul' := by
        intro r A
        funext j
        change nativeHodgeGridMoment b j.1.val (P j.1).r (N j.1) (h j.1)
          j.2.1 j.2.2 (r • A.val) = _
        exact nativeHodgeGridMoment_smul b j.1.val (P j.1).r (N j.1) (h j.1) j.2.1 j.2.2 r A.val }
  have hK : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.2 (by
    intro A hA
    apply Subtype.ext
    exact hkill A.val A.property.1 A.property.2.1 A.property.2.2
      (fun i j k ↦ congrFun hA ⟨i,j,k⟩))
  exact FiniteDimensional.of_injective L (LinearMap.ker_eq_bot.1 hK)

end MomentLinear

end CannasHarness.Smooth.Ch17NativeCubePoincare
