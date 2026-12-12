import CannasHarness.Chapter28ActualComplexAxisArea
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Interval Topology
namespace CannasHarness.Chapter28ActualAxisMomentFactor
open CannasHarness.Chapter28ActualClosedConvexIntervalAverage
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualComplexAxisArea

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)
local notation "I" => Icc (0:ℝ) 1

/-- Honest one-axis contraction in the original spatial model: all
other free and collapsed coordinates remain fixed. -/
def actualMomentAxisLine (e:ℂ→L[ℝ]E) (d:E→L[ℝ]ℂ) (p:E×ℝ) : E :=
  p.1-e (d p.1)+p.2•e (d p.1)

theorem actualMomentAxisLine_smooth (e:ℂ→L[ℝ]E) (d:E→L[ℝ]ℂ) :
    ContDiff ℝ ∞ (actualMomentAxisLine e d) :=
  let h := (e.comp d).contDiff.comp contDiff_fst
  (contDiff_fst.sub h).add (contDiff_snd.smul h)

@[simp] theorem actualMomentAxisLine_zero_space (e:ℂ→L[ℝ]E) (d:E→L[ℝ]ℂ) (t:ℝ) :
    actualMomentAxisLine e d (0,t)=0 := by simp [actualMomentAxisLine]

theorem actualMomentAxisLine_project (e:ℂ→L[ℝ]E) (d:E→L[ℝ]ℂ) (hde:∀z:ℂ,d (e z)=z)
    (x:E) (t:ℝ) : d (actualMomentAxisLine e d (x,t))=t•d x := by
  simp [actualMomentAxisLine,hde]

/-- The actual smooth radial coefficient for one moment component.
The coefficient is defined also on the collapsed complex axis and is
not a choice of extension of a punctured quotient. -/
def actualAxisMomentCoefficient (e:ℂ→L[ℝ]E) (d:E→L[ℝ]ℂ) (k:ℝ)
    (A:E→A₂) (x:E) : ℝ :=
  ∫ t : ℝ in 0..1, k*t*(A (actualMomentAxisLine e d (x,t))) ![e 1,e Complex.I]

theorem actualAxisMomentCoefficient_smooth
    (e:ℂ→L[ℝ]E) (d:E→L[ℝ]ℂ) (k:ℝ) (A:E→A₂)
    (D:Set E) (hCl:IsClosed D) (hCv:Convex ℝ D) (hD:(interior D).Nonempty)
    (hA:ContDiffOn ℝ ∞ A D) (hAxis:∀x∈D,∀t∈I,actualMomentAxisLine e d (x,t)∈D) :
    ContDiffOn ℝ ∞ (actualAxisMomentCoefficient e d k A) D := by
  let ev : A₂→L[ℝ]ℝ := actualRadialAltEval ![e 1,e Complex.I]
  let F : E×ℝ→ℝ := fun p↦k*p.2*ev (A (actualMomentAxisLine e d p))
  have hS : ContDiffOn ℝ ∞ F (D×ˢI) :=
    (contDiff_const.mul contDiff_snd).contDiffOn.mul
      (ev.contDiff.comp_contDiffOn
        (hA.comp (actualMomentAxisLine_smooth e d).contDiffOn
          (fun p hp↦hAxis p.1 hp.1 p.2 hp.2)))
  exact actualClosedConvexAverage_contDiffOn D hCl hCv hD F hS

theorem actualAxisMomentCoefficient_center (e:ℂ→L[ℝ]E) (d:E→L[ℝ]ℂ) (k:ℝ) (A:E→A₂) :
    actualAxisMomentCoefficient e d k A 0=(k/2)*(A 0) ![e 1,e Complex.I] := by
  unfold actualAxisMomentCoefficient
  simp only [actualMomentAxisLine_zero_space]
  have he : (fun t:ℝ↦k*t*(A 0) ![e 1,e Complex.I])=
      fun t:ℝ↦(k*(A 0) ![e 1,e Complex.I])*t := by funext t; ring
  rw [he,intervalIntegral.integral_const_mul]
  have hj (x:ℝ) (_hx:x∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun t:ℝ↦t^2/2) x x := by
    convert (((hasDerivAt_id x).fun_pow 2).div_const (2:ℝ)) using 1 <;> first | rfl | norm_num
  have hi : IntervalIntegrable (fun t:ℝ↦t) volume 0 1 := continuous_id.intervalIntegrable 0 1
  have he : (∫ t:ℝ in 0..1,t)=1/2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hj hi
    norm_num at h ⊢
    exact h
  rw [he]
  ring

/-- The actual zero-axis value is the original center value:
the original generator vanishes on the whole zero axis, so the native
Hamiltonian identity makes its derivative zero along the real path. -/
theorem actualMomentConstant_onAxis
    (e:ℂ→L[ℝ]E) (d:E→L[ℝ]ℂ) (k:ℝ) (A:E→A₂) (μ:E→ℝ)
    (U D:Set E) (hU:IsOpen U) (hDU:D⊆U) (hCv:Convex ℝ D) (h0:(0:E)∈D)
    (hμ:ContDiffOn ℝ ∞ μ U)
    (hHam:∀x∈D,∀v:E,fderiv ℝ μ x v=(A x) ![k•e (Complex.I*d x),v])
    {y:E} (hy:y∈D) (hd:d y=0) : μ y=μ 0 := by
  have hder (t:ℝ) (ht:t∈uIcc (0:ℝ) 1) :
      HasDerivAt (fun s:ℝ↦μ (s•y)) 0 t := by
    have ht' : t∈I := by rwa [uIcc_of_le zero_le_one] at ht
    have hty : t•y∈D := by
      simpa using (hCv.add_smul_sub_mem h0 hy ht')
    have hj : HasDerivAt (fun s:ℝ↦s•y) y t := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id t).smul_const y
    have hf := (((hμ (t•y) (hDU hty)).contDiffAt (hU.mem_nhds (hDU hty))).differentiableAt (by simp)).hasFDerivAt
    have h := hf.comp_hasDerivAt t hj
    have hzero : fderiv ℝ μ (t•y) y=0 := by
      rw [hHam _ hty]
      simp only [map_smul,hd,smul_zero,mul_zero,_root_.map_zero]
      change (curryLeft (A (t•y)) (0:E)) ![y]=0
      simp
    rwa [hzero] at h
  have hint : IntervalIntegrable (fun _ : ℝ↦(0:ℝ)) volume 0 1 := intervalIntegrable_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  simp only [intervalIntegral.integral_zero,one_smul,zero_smul] at hi
  exact sub_eq_zero.mp hi.symm

/-- The literal native Hamiltonian differential forces the exact signed
quadratic factor on the entire original domain, including the zero
axis. This uses an actual FTC along the independent complex radius and
a distinct normalization path inside its fixed locus. -/
theorem actualMoment_eq_signed_axis_factor
    (e:ℂ→L[ℝ]E) (d:E→L[ℝ]ℂ) (hde:∀z:ℂ,d (e z)=z)
    (k:ℝ) (A:E→A₂) (μ:E→ℝ)
    (U D:Set E) (hU:IsOpen U) (hDU:D⊆U) (hCv:Convex ℝ D) (h0:(0:E)∈D)
    (hA:ContinuousOn A D) (hμ:ContDiffOn ℝ ∞ μ U)
    (hAxis:∀x∈D,∀t∈I,actualMomentAxisLine e d (x,t)∈D)
    (hHam:∀x∈D,∀v:E,fderiv ℝ μ x v=(A x) ![k•e (Complex.I*d x),v])
    {x:E} (hx:x∈D) :
    μ x=μ 0-actualAxisMomentCoefficient e d k A x*Complex.normSq (d x) := by
  let z := d x
  let y := x-e z
  let P : ℝ→E := fun t↦actualMomentAxisLine e d (x,t)
  let f : ℝ→ℝ := fun t↦k*t*(A (P t)) ![e 1,e Complex.I]
  have hP0 : P 0=y := by simp [P,y,z,actualMomentAxisLine]
  have hP1 : P 1=x := by simp [P,actualMomentAxisLine]
  have hy : y∈D := hP0 ▸ hAxis x hx 0 (by norm_num)
  have hY : μ y=μ 0 :=
    actualMomentConstant_onAxis e d k A μ U D hU hDU hCv h0 hμ hHam hy (by simp [y,z,hde])
  have hder (t:ℝ) (ht:t∈uIcc (0:ℝ) 1) :
      HasDerivAt (μ ∘ P) (-(f t)*Complex.normSq z) t := by
    have ht' : t∈I := by rwa [uIcc_of_le zero_le_one] at ht
    have hp : P t∈D := hAxis x hx t ht'
    have hj : HasDerivAt P (e z) t := by
      simpa only [P,actualMomentAxisLine,z,id_eq,one_smul] using
        (((hasDerivAt_id t).smul_const (e z)).const_add (x-e z))
    have hμ' := (((hμ (P t) (hDU hp)).contDiffAt (hU.mem_nhds (hDU hp))).differentiableAt (by simp)).hasFDerivAt
    have h := hμ'.comp_hasDerivAt t hj
    have hFm : fderiv ℝ μ (P t) (e z)=-(f t)*Complex.normSq z := by
      rw [hHam _ hp]
      have hpz : d (P t)=t•z := actualMomentAxisLine_project e d hde x t
      rw [hpz]
      exact actualComplexAxis_scaled_rotation (A (P t)) e k t z
    rwa [hFm] at h
  let ev : A₂→L[ℝ]ℝ := actualRadialAltEval ![e 1,e Complex.I]
  have hp : Continuous P := (actualMomentAxisLine_smooth e d).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hf : ContinuousOn f I :=
    (continuous_const.mul continuous_id).continuousOn.mul
      (ev.continuous.comp_continuousOn (hA.comp hp.continuousOn (fun _ ht↦hAxis x hx _ ht)))
  have hfi : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hfi.neg.mul_const (Complex.normSq z))
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_neg] at hint
  change -(actualAxisMomentCoefficient e d k A x)*Complex.normSq z=μ (P 1)-μ (P 0) at hint
  rw [hP0,hP1,hY] at hint
  linarith only [hint]

#print axioms actualAxisMomentCoefficient_smooth
#print axioms actualAxisMomentCoefficient_center
#print axioms actualMomentConstant_onAxis
#print axioms actualMoment_eq_signed_axis_factor
end CannasHarness.Chapter28ActualAxisMomentFactor
