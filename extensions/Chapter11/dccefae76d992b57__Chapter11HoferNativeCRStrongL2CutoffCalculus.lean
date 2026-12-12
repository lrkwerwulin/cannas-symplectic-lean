import CannasHarness.Chapter11HoferNativeReflectedCRSameMapQuantitativeDefects

/-! Operations preserving true squared-integral strong L² convergence
on the restricted physical product plane. No new Sobolev imports. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15700000
set_option synthInstance.maxHeartbeats 910000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_strong_L2_restrict
    {S T : Set P} (hST : S⊆T) (g : ℕ→P→W) (q : P→W)
    (h : NativeHoferCRLocalStrongL2 T g q) : NativeHoferCRLocalStrongL2 S g q := by
  have hm := Measure.restrict_mono_set ν hST
  refine ⟨fun n=>(h.1 n).mono_measure hm,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2
    (fun _=>integral_nonneg (fun _=>sq_nonneg _)) (fun n=>?_ )
  exact integral_mono_measure hm (ae_of_all _ (fun _=>sq_nonneg _))
    (MemLp.integrable_norm_pow (p:=2) (h.1 n) (by decide))

theorem native_hofer_CR_strong_L2_add
    (S : Set P) (f g : ℕ→P→W) (u v : P→W)
    (hf : NativeHoferCRLocalStrongL2 S f u) (hg : NativeHoferCRLocalStrongL2 S g v) :
    NativeHoferCRLocalStrongL2 S (fun n=>f n+g n) (u+v) := by
  let μ := Measure.restrict ν S
  have hId (n : ℕ) : (f n+g n)-(u+v)=(f n-u)+(g n-v) := by abel
  have hP (n : ℕ) : MemLp ((f n+g n)-(u+v)) 2 μ := by
    rw [hId]
    exact (hf.1 n).add (hg.1 n)
  refine ⟨hP,?_⟩
  have hT : Tendsto (fun n=>2*((∫ x in S,‖f n x-u x‖^2 ∂ν)+
      (∫ x in S,‖g n x-v x‖^2 ∂ν))) atTop (𝓝 0) := by
    have ht₁ := hf.2
    have ht₂ := hg.2
    simpa only [add_zero,mul_zero] using (ht₁.add ht₂).const_mul (2:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
    (fun _=>integral_nonneg (fun _=>sq_nonneg _)) (fun n=>?_ )
  let e := fun x=>‖f n x-u x‖^2
  let d := fun x=>‖g n x-v x‖^2
  have he : Integrable e μ := MemLp.integrable_norm_pow (p:=2) (hf.1 n) (by decide)
  have hd : Integrable d μ := MemLp.integrable_norm_pow (p:=2) (hg.1 n) (by decide)
  calc
    _≤∫ x,(2:ℝ)*(e x+d x) ∂μ := by
      apply integral_mono (MemLp.integrable_norm_pow (p:=2) (hP n) (by decide)) ((he.add hd).const_mul 2)
      intro x
      have heq := congrFun (hId n) x
      change ‖((f n+g n)-(u+v)) x‖^2≤_
      rw [heq]
      change ‖(f n x-u x)+(g n x-v x)‖^2≤2*(e x+d x)
      have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f n x-u x) (g n x-v x)) 2
      dsimp only [e,d]
      nlinarith [sq_nonneg (‖f n x-u x‖-‖g n x-v x‖)]
    _=_ := by rw [integral_const_mul,integral_add he hd]

theorem native_hofer_CR_strong_L2_apply_bounded
    (S : Set P) (B : P→O) (L : ℝ)
    (hB : AEStronglyMeasurable B (Measure.restrict ν S))
    (hBd : ∀ᵐ x ∂(Measure.restrict ν S),‖B x‖≤L)
    (g : ℕ→P→W) (q : P→W) (h : NativeHoferCRLocalStrongL2 S g q) :
    NativeHoferCRLocalStrongL2 S (fun n x=>B x (g n x)) (fun x=>B x (q x)) := by
  let μ := Measure.restrict ν S
  let e := fun n x=>B x (g n x)-B x (q x)
  have hErr (n : ℕ) : MemLp (e n) 2 μ := by
    have xx := native_hofer_CR_bounded_operator_memLp_two μ B (g n-q) (h.1 n) hB L hBd
    simpa only [e,map_sub,Pi.sub_apply] using xx
  refine ⟨hErr,?_⟩
  have ht : Tendsto (fun n=>L^2*(∫ x in S,‖g n x-q x‖^2 ∂ν)) atTop (𝓝 0) := by
    have hh := h.2
    simpa only [mul_zero] using hh.const_mul (L^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _=>integral_nonneg (fun _=>sq_nonneg _)) (fun n=>?_ )
  let ε := fun x=>‖g n x-q x‖^2
  have hI : Integrable ε μ := MemLp.integrable_norm_pow (p:=2) (h.1 n) (by decide)
  calc
    _≤∫ x,L^2*ε x ∂μ := by
      apply integral_mono_ae (MemLp.integrable_norm_pow (p:=2) (hErr n) (by decide)) (hI.const_mul _)
      filter_upwards [hBd] with x hx
      have he : ‖B x (g n x-q x)‖≤L*‖g n x-q x‖ :=
        ((B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      change ‖B x (g n x)-B x (q x)‖^2≤_
      rw [←map_sub]
      exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (mul_pow _ _ _)
    _=_ := integral_const_mul _ _

theorem native_hofer_CR_rect_strong_L2_apply_continuousOn
    (a b c d : ℝ) (B : P→O) (hB : ContinuousOn B (nativeHoferCRClosedRectangle a b c d))
    (g : ℕ→P→W) (q : P→W)
    (h : NativeHoferCRLocalStrongL2 (nativeHoferCRTestRectangle a b c d) g q) :
    NativeHoferCRLocalStrongL2 (nativeHoferCRTestRectangle a b c d)
      (fun n x=>B x (g n x)) (fun x=>B x (q x)) := by
  let S := nativeHoferCRTestRectangle a b c d
  have hS : MeasurableSet S := native_hofer_CR_rectangle_measurable a b c d
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hB
  apply native_hofer_CR_strong_L2_apply_bounded S B (max 0 L)
    ((hB.mono (native_hofer_CR_rectangle_subset_closed a b c d)).aestronglyMeasurable hS) _ g q h
  filter_upwards [ae_restrict_mem (μ:=ν) hS] with z hz
  exact (hL z (native_hofer_CR_rectangle_subset_closed a b c d hz)).trans (le_max_right _ _)

theorem native_hofer_CR_rect_strong_L2_real_multiplier
    (a b c d : ℝ) (b₀ : P→ℝ) (hB : ContinuousOn b₀ (nativeHoferCRClosedRectangle a b c d))
    (g : ℕ→P→W) (q : P→W)
    (h : NativeHoferCRLocalStrongL2 (nativeHoferCRTestRectangle a b c d) g q) :
    NativeHoferCRLocalStrongL2 (nativeHoferCRTestRectangle a b c d)
      (fun n x=>b₀ x • g n x) (fun x=>b₀ x • q x) := by
  exact native_hofer_CR_rect_strong_L2_apply_continuousOn a b c d
    (fun z=>b₀ z • ContinuousLinearMap.id ℝ W) (hB.smul continuousOn_const) g q h

def nativeHoferCRCutoffErrorOperator (A : P→O) (χ : P→ℝ) (z : P) : O :=
  fderiv ℝ χ z domainT • ContinuousLinearMap.id ℝ W-fderiv ℝ χ z domainS • A z

theorem native_hofer_CR_cutoff_error_operator_continuousOn (A : P→O) (χ : P→ℝ)
    (hχ : ContDiff ℝ 1 χ) {S : Set P} (hA : ContinuousOn A S) :
    ContinuousOn (nativeHoferCRCutoffErrorOperator A χ) S :=
  ((native_hofer_CR_C1_partial_continuous χ hχ domainT).continuousOn.smul continuousOn_const).sub
    ((native_hofer_CR_C1_partial_continuous χ hχ domainS).continuousOn.smul hA)

#print axioms native_hofer_CR_strong_L2_add
#print axioms native_hofer_CR_rect_strong_L2_real_multiplier
#print axioms native_hofer_CR_cutoff_error_operator_continuousOn
end CannasHarness.Smooth.Ch11HoferNativeBoundary
