import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §26.2 PDF173:b007: local real-cylinder Cartan formula for all degrees
and its fixed-tangent-tuple fundamental-theorem-of-calculus integral. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff
namespace CannasHarness.Smooth.Ch26InvariantExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "ιE" => ContinuousLinearMap.inr ℝ ℝ E

/-- Purely spatial restriction of a form on the real cylinder. -/
def cylinderHorizontal {k : ℕ} (A : ℝ × E → (ℝ × E) [⋀^Fin k]→L[ℝ] ℝ)
    (t : ℝ) (x : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (A (t,x)).compContinuousLinearMap ιE

/-- Insert the positive time tangent first, then restrict all remaining
arguments to the spatial directions. -/
def cylinderVertical {k : ℕ} (A : ℝ × E → (ℝ × E) [⋀^Fin (k+1)]→L[ℝ] ℝ)
    (t : ℝ) (x : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  ((A (t,x)).curryLeft (1,0)).compContinuousLinearMap ιE

private theorem remove_succ_cons {F : Type*} {k : ℕ} (i : Fin (k+1)) (q : F)
    (v : Fin (k+1) → F) :
    @Fin.removeNth (k+1) (fun _ => F) i.succ (Fin.cons q v) = @Fin.cons k (fun _ => F) q (i.removeNth v) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [Fin.removeNth_apply]
  · simp [Fin.removeNth_apply, Fin.succ_succAbove_succ]

/-- The precise time/spatial split, with both signs fixed by insertion of
the time tangent in slot zero. No closedness or integrability is assumed. -/
theorem cylinder_extDeriv_split {k : ℕ}
    (A : ℝ × E → (ℝ × E) [⋀^Fin (k+1)]→L[ℝ] ℝ) (t : ℝ) (x : E)
    (hA : DifferentiableAt ℝ A (t,x))
    (hB : DifferentiableAt ℝ (cylinderVertical A t) x) (v : Fin (k+1) → E) :
    extDeriv A (t,x) (Fin.cons (1,0) (ιE ∘ v)) =
      deriv (fun s => cylinderHorizontal A s x v) t -
        extDeriv (cylinderVertical A t) x v := by
  rw [extDeriv_apply hA, Fin.sum_univ_succ, extDeriv_apply hB]
  have ht : fderiv ℝ (fun z => A z (ιE ∘ v)) (t,x) (1,0) =
      deriv (fun s => cylinderHorizontal A s x v) t := by
    let j : ℝ → ℝ × E := fun s => (s,x)
    have hj : HasDerivAt j ((1,0) : ℝ × E) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hd : DifferentiableAt ℝ (fun z => A z (ιE ∘ v)) (j t) :=
      ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ (ιE ∘ v) |>.differentiableAt.comp (j t) hA
    exact (hd.hasFDerivAt.comp_hasDerivAt t hj).deriv.symm
  have hx (i : Fin (k+1)) :
      fderiv ℝ (fun z => A z (Fin.cons (1,0) (ιE ∘ i.removeNth v))) (t,x) ((0,v i) : ℝ × E) =
        fderiv ℝ (fun y => cylinderVertical A t y (i.removeNth v)) x (v i) := by
    let j : E → ℝ × E := fun y => (t,y)
    have hj : HasFDerivAt j ιE x := (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    let b : Fin (k+1) → ℝ × E := Fin.cons ((1,0) : ℝ × E) (ιE ∘ i.removeNth v)
    have hd : DifferentiableAt ℝ (fun z => A z b) (j x) :=
      ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ b |>.differentiableAt.comp (j x) hA
    have h := (hd.hasFDerivAt.comp x hj).fderiv
    exact (DFunLike.congr_fun h (v i)).symm
  have hv (i : Fin (k+1)) : i.removeNth (ιE ∘ v) = ιE ∘ i.removeNth v := rfl
  simp only [Fin.removeNth_zero,Fin.tail_cons,Fin.cons_zero,Fin.val_zero,pow_zero,one_smul,ht,
    remove_succ_cons, hv, Fin.cons_succ]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_succ,pow_succ]
  simp [Function.comp_apply, ContinuousLinearMap.inr_apply, hx]

/-- For a closed cylinder form, the integrated spatial derivative on a
fixed tangent tuple is the difference between the two endpoint restrictions. -/
theorem cylinder_closed_integral_extDeriv {k : ℕ}
    (A : ℝ × E → (ℝ × E) [⋀^Fin (k+1)]→L[ℝ] ℝ)
    (x : E) (v : Fin (k+1) → E) (a b : ℝ)
    (hA : ∀ t, DifferentiableAt ℝ A (t,x))
    (hB : ∀ t, DifferentiableAt ℝ (cylinderVertical A t) x)
    (hc : ∀ t, extDeriv A (t,x) = 0)
    (hi : IntervalIntegrable (fun t => extDeriv (cylinderVertical A t) x v)
      MeasureTheory.volume a b) :
    (∫ t in a..b, extDeriv (cylinderVertical A t) x v) =
      cylinderHorizontal A b x v - cylinderHorizontal A a x v := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro t _
  let j : ℝ → ℝ × E := fun s => (s,x)
  have hj : HasDerivAt j ((1,0) : ℝ × E) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hd : DifferentiableAt ℝ (fun z => A z (ιE ∘ v)) (j t) :=
    ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ (ιE ∘ v) |>.differentiableAt.comp (j t) (hA t)
  have h := (hd.hasFDerivAt.comp_hasDerivAt t hj).differentiableAt.hasDerivAt
  have hs := cylinder_extDeriv_split A t x (hA t) (hB t) v
  rw [hc t] at hs
  change 0 = deriv (fun s => cylinderHorizontal A s x v) t - _ at hs
  change HasDerivAt (fun s => cylinderHorizontal A s x v)
    (deriv (fun s => cylinderHorizontal A s x v) t) t at h
  rwa [← sub_eq_zero.mp hs.symm]

private def cylinderVerticalCLM (k : ℕ) :
    ((ℝ × E) [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM ιE).comp
    ((ContinuousLinearMap.apply ℝ ((ℝ × E) [⋀^Fin k]→L[ℝ] ℝ) ((1,0) : ℝ × E)).comp
      ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap)

/-- The spatial differential of the vertical contraction varies continuously
along the whole smooth cylinder, giving Bochner interval integrability. -/
theorem cylinderVertical_extDeriv_continuous {k : ℕ}
    (A : ℝ × E → (ℝ × E) [⋀^Fin (k+1)]→L[ℝ] ℝ)
    (hA : ContDiff ℝ ∞ A) (x : E) :
    Continuous (fun t => extDeriv (cylinderVertical A t) x) := by
  let C : ((ℝ × E) [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ := cylinderVerticalCLM k
  have he (t : ℝ) : fderiv ℝ (cylinderVertical A t) x = C.comp ((fderiv ℝ A (t,x)).comp ιE) := by
    let j : E → ℝ × E := fun y => (t,y)
    have hj : HasFDerivAt j ιE x := (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    exact (C.hasFDerivAt.comp x (((hA.differentiable (by simp) (t,x)).hasFDerivAt).comp x hj)).fderiv
  have hh : Continuous (fun t : ℝ => fderiv ℝ A (t,x)) :=
    ((hA.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuous).comp
      (continuous_id.prodMk continuous_const)
  have hs : Continuous (fun t : ℝ => C.comp ((fderiv ℝ A (t,x)).comp ιE)) :=
    continuous_const.clm_comp (hh.clm_comp continuous_const)
  have h : (fun t => extDeriv (cylinderVertical A t) x) = fun t =>
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)
        (C.comp ((fderiv ℝ A (t,x)).comp ιE)) := by
    funext t
    rw [extDeriv,he]
    rfl
  rw [h]
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp hs

/-- No supplied integrability for a globally smooth cylinder. -/
theorem cylinder_closed_smooth_integral_extDeriv {k : ℕ}
    (A : ℝ × E → (ℝ × E) [⋀^Fin (k+1)]→L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A)
    (x : E) (v : Fin (k+1) → E) (a b : ℝ) (hc : ∀ t, extDeriv A (t,x) = 0) :
    (∫ t in a..b, extDeriv (cylinderVertical A t) x v) =
      cylinderHorizontal A b x v - cylinderHorizontal A a x v := by
  refine cylinder_closed_integral_extDeriv A x v a b (fun t => hA.differentiable (by simp) _) ?_ hc ?_
  · intro t
    exact ((cylinderVerticalCLM (E := E) k).differentiable.comp
      ((hA.differentiable (by simp)).comp ((differentiable_const t).prodMk differentiable_id))) x
  · exact ((ContinuousAlternatingMap.apply ℝ E ℝ v).continuous.comp
      (cylinderVertical_extDeriv_continuous A hA x)).intervalIntegrable a b

#print axioms cylinderVertical_extDeriv_continuous
#print axioms cylinder_closed_smooth_integral_extDeriv

#print axioms cylinder_extDeriv_split
#print axioms cylinder_closed_integral_extDeriv
end CannasHarness.Smooth.Ch26InvariantExtension
