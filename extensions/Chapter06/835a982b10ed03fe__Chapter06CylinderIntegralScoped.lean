import CannasHarness.Chapter06CylinderCartanScoped
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact narrow historical proof reuse (original SHAe1795674...), no new
original credit. §26.2 PDF173:b007 prerequisite: fixed compact-interval Bochner
integration preserves smoothness in an open spatial chart and commutes
with the actual local exterior derivative. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Topology Interval
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch06CylinderCalculus

section Closed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "ιE" => ContinuousLinearMap.inr ℝ ℝ E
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

end Closed

universe u
section Integral
variable {E B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Spatial derivative of a function on the real cylinder. -/
def cylinderSpatialDerivative (F : ℝ × E → B) (tx : ℝ × E) : E →L[ℝ] B :=
  (fderiv ℝ F tx).comp (ContinuousLinearMap.inr ℝ ℝ E)

omit [FiniteDimensional ℝ E] [CompleteSpace B] in
private theorem spatial_hasFDerivAt {s : Set E} (hs : IsOpen s)
    (F : ℝ × E → B) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ s))
    (t : ℝ) (x : E) (hx : x ∈ s) :
    HasFDerivAt (fun y => F (t,y)) (cylinderSpatialDerivative F (t,x)) x := by
  let j : E → ℝ × E := fun y => (t,y)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hd := (hF (t,x) ⟨mem_univ _,hx⟩).contDiffAt
    ((isOpen_univ.prod hs).mem_nhds ⟨mem_univ _,hx⟩)
  exact (hd.differentiableAt (by simp)).hasFDerivAt.comp x hj

omit [FiniteDimensional ℝ E] [CompleteSpace B] in
private theorem spatial_contDiffOn {s : Set E} (hs : IsOpen s)
    (F : ℝ × E → B) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ s)) :
    ContDiffOn ℝ ∞ (cylinderSpatialDerivative F) (univ ×ˢ s) := by
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_univ.prod hs)).mp hF).2
  exact hd.clm_comp contDiffOn_const

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ B] [CompleteSpace B] in
private theorem time_continuous {s : Set E} (F : ℝ × E → B)
    (hF : ContinuousOn F (univ ×ˢ s)) {x : E} (hx : x ∈ s) :
    Continuous (fun t : ℝ => F (t,x)) := by
  rw [← continuousOn_univ]
  exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ _ => ⟨mem_univ _,hx⟩)

omit [CompleteSpace B] in
/-- Differentiation under the actual interval integral on an open spatial
chart. The uniform bound is derived from compact time × a smaller closed
ball, so the statement has no supplied domination premise. -/
theorem cylinderParametricIntegral_hasFDerivAt {s : Set E} (hs : IsOpen s)
    (F : ℝ × E → B) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ s)) (a b : ℝ)
    {x : E} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ t in a..b, F (t,y))
      (∫ t in a..b, cylinderSpatialDerivative F (t,x)) x := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hs x hx
  let q := Metric.ball x (r/2)
  let K := uIcc a b ×ˢ Metric.closedBall x (r/2)
  let F' := cylinderSpatialDerivative F
  have hq : q ∈ 𝓝 x := Metric.ball_mem_nhds _ (by positivity)
  have hks : K ⊆ (univ : Set ℝ) ×ˢ s := by
    rintro ⟨t,y⟩ ⟨_,hy⟩
    exact ⟨mem_univ _,hrS (Metric.mem_ball.mpr (lt_of_le_of_lt hy (by linarith)))⟩
  have hqS : q ⊆ s := fun y hy => (hks (a := (a,y)) ⟨left_mem_uIcc, Metric.ball_subset_closedBall hy⟩).2
  obtain ⟨C,hC⟩ := (isCompact_uIcc.prod (isCompact_closedBall x (r/2))).exists_bound_of_continuousOn
    ((spatial_contDiffOn hs F hF).continuousOn.mono hks)
  have htime (y : E) (hy : y ∈ s) : Continuous (fun t : ℝ => F (t,y)) :=
    time_continuous F hF.continuousOn hy
  have htime' : Continuous (fun t : ℝ => F' (t,x)) :=
    time_continuous F' (spatial_contDiffOn hs F hF).continuousOn hx
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := q) (F' := fun y t => F' (t,y)) (bound := fun _ => C) hq
  · filter_upwards [hq] with y hy
    exact (htime y (hqS hy)).aestronglyMeasurable
  · exact (htime x hx).intervalIntegrable a b
  · exact htime'.aestronglyMeasurable
  · exact Eventually.of_forall fun t ht y hy =>
      hC (t,y) ⟨uIoc_subset_uIcc ht,Metric.ball_subset_closedBall hy⟩
  · exact continuous_const.intervalIntegrable a b
  · exact Eventually.of_forall fun t _ y hy => spatial_hasFDerivAt hs F hF t y (hqS hy)

/-- The actual compact interval integral is C∞ on the spatial domain.
The derivative calculation applies again to the continuous-linear-map
codomain, giving the induction in all finite differential orders. -/
theorem cylinderParametricIntegral_contDiffOn {s : Set E} (hs : IsOpen s)
    (F : ℝ × E → B) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ s)) (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in a..b, F (t,y)) s := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing B with
  | zero =>
      apply contDiffOn_zero.mpr
      intro x hx
      exact (cylinderParametricIntegral_hasFDerivAt hs F hF a b hx).continuousAt.continuousWithinAt
  | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
      refine ⟨fun x hx => (cylinderParametricIntegral_hasFDerivAt hs F hF a b hx).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      apply (ih (cylinderSpatialDerivative F) (spatial_contDiffOn hs F hF)).congr
      intro x hx
      exact (cylinderParametricIntegral_hasFDerivAt hs F hF a b hx).fderiv
end Integral

#print axioms cylinderParametricIntegral_hasFDerivAt
#print axioms cylinderParametricIntegral_contDiffOn

section Forms
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Actual spatial exterior differentiation commutes with compact interval
integration of the local alternating forms. -/
theorem extDeriv_cylinderParametricIntegral {k : ℕ} {s : Set E} (hs : IsOpen s)
    (F : ℝ × E → E [⋀^Fin k]→L[ℝ] ℝ) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ s))
    (a b : ℝ) {x : E} (hx : x ∈ s) :
    extDeriv (fun y => ∫ t in a..b, F (t,y)) x =
      ∫ t in a..b, extDeriv (fun y => F (t,y)) x := by
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := k)
  have hInt : IntervalIntegrable (fun t : ℝ => cylinderSpatialDerivative F (t,x)) volume a b :=
    (time_continuous _ (spatial_contDiffOn hs F hF).continuousOn hx).intervalIntegrable a b
  have he (t : ℝ) : extDeriv (fun y => F (t,y)) x = L (cylinderSpatialDerivative F (t,x)) := by
    unfold extDeriv
    rw [(spatial_hasFDerivAt hs F hF t x hx).fderiv]
    rfl
  change L (fderiv ℝ (fun y => ∫ t in a..b, F (t,y)) x) = _
  rw [(cylinderParametricIntegral_hasFDerivAt hs F hF a b hx).fderiv]
  simp only [he]
  exact (L.intervalIntegral_comp_comm hInt).symm

private def timeInsertionCLM (k : ℕ) :
    ((ℝ × E) [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)).comp
    ((ContinuousLinearMap.apply ℝ ((ℝ × E) [⋀^Fin k]→L[ℝ] ℝ) ((1,0) : ℝ × E)).comp
      ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap)

/-- The genuine local cylinder operator on a closed form: integrate
time contraction in the Banach space of continuous alternating forms,
then take the spatial exterior derivative. -/
theorem cylinder_closed_local_endpoint_difference {k : ℕ} {s : Set E} (hs : IsOpen s)
    (A : ℝ × E → (ℝ × E) [⋀^Fin (k+1)]→L[ℝ] ℝ)
    (hA : ContDiffOn ℝ ∞ A (univ ×ˢ s)) (a b : ℝ)
    {x : E} (hx : x ∈ s) (hc : ∀ t, extDeriv A (t,x) = 0) :
    extDeriv (fun y => ∫ t in a..b, cylinderVertical A t y) x =
      cylinderHorizontal A b x - cylinderHorizontal A a x := by
  let F : ℝ × E → E [⋀^Fin k]→L[ℝ] ℝ := (timeInsertionCLM k) ∘ A
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ s) :=
    (timeInsertionCLM k).contDiff.comp_contDiffOn hA
  change extDeriv (fun y => ∫ t in a..b, F (t,y)) x = _
  rw [extDeriv_cylinderParametricIntegral hs F hF a b hx]
  have hInt : IntervalIntegrable (fun t => extDeriv (fun y => F (t,y)) x) volume a b := by
    have h := (time_continuous _ (spatial_contDiffOn hs F hF).continuousOn hx)
    apply Continuous.intervalIntegrable _ a b
    have he (t : ℝ) : extDeriv (fun y => F (t,y)) x =
        (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)
          (cylinderSpatialDerivative F (t,x)) := by
      unfold extDeriv
      rw [(spatial_hasFDerivAt hs F hF t x hx).fderiv]
      rfl
    simp only [he]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp h
  apply ContinuousAlternatingMap.ext
  intro v
  have hi := (ContinuousAlternatingMap.apply ℝ E ℝ v).intervalIntegral_comp_comm hInt
  change (∫ t in a..b, extDeriv (fun y => F (t,y)) x v) =
    (∫ t in a..b, extDeriv (fun y => F (t,y)) x) v at hi
  rw [← hi]
  exact cylinder_closed_integral_extDeriv A x v a b
    (fun t => ((hA (t,x) ⟨mem_univ _,hx⟩).contDiffAt
      ((isOpen_univ.prod hs).mem_nhds ⟨mem_univ _,hx⟩)).differentiableAt (by simp))
    (fun t => (spatial_hasFDerivAt hs F hF t x hx).differentiableAt) hc
    ⟨(ContinuousAlternatingMap.apply ℝ E ℝ v).integrable_comp hInt.1,
      (ContinuousAlternatingMap.apply ℝ E ℝ v).integrable_comp hInt.2⟩
end Forms

#print axioms extDeriv_cylinderParametricIntegral
#print axioms cylinder_closed_local_endpoint_difference
end CannasHarness.Smooth.Ch06CylinderCalculus
