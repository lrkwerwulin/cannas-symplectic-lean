import CannasHarness.Chapter11HoferNativeCRSmoothRectangleEnergyModulus

/-! The elementary one-dimensional estimate used for local
fourth-power control, with the actual weakly needed derivative
here supplied by a classical smooth finite-window row. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 800000
noncomputable section
open Set MeasureTheory Topology
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary

theorem native_hofer_real_line_left_zero_square_le_actual_energy
    (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hD : ∀ t,HasDerivAt f (g t) t) (a b x : ℝ) (hx : x∈Icc a b) (h0 : f a=0) :
    f x^2≤∫ t in Ioc a b,f t^2+g t^2 := by
  let Q : ℝ→ℝ := fun t=>g t*f t+f t*g t
  let B : ℝ→ℝ := fun t=>f t^2+g t^2
  have hQ : Continuous Q := (hg.mul hf).add (hf.mul hg)
  have hB : Continuous B := (hf.pow 2).add (hg.pow 2)
  have hFn : (fun y=>f y^2)=f*f := by
    funext y
    simp only [pow_two,Pi.mul_apply]
  have hSq (t : ℝ) : HasDerivAt (fun y=>f y^2) (Q t) t := by
    rw [hFn]
    exact (hD t).mul (hD t)
  have hFTC : (∫ t in a..x,Q t)=f x^2-f a^2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hSq t) (hQ.intervalIntegrable a x)
  rw [h0,zero_pow (by decide : (2:ℕ)≠0),sub_zero] at hFTC
  have hPoint (t : ℝ) : Q t≤B t := by
    dsimp [Q,B]
    nlinarith [sq_nonneg (f t-g t)]
  have hCmp := intervalIntegral.integral_mono_on (μ:=(volume : Measure ℝ)) hx.1 (hQ.intervalIntegrable a x) (hB.intervalIntegrable a x)
    (fun t _=>hPoint t)
  simp only [intervalIntegral.integral_of_le hx.1] at hCmp hFTC
  calc
    _=∫ t in Ioc a x,Q t := hFTC.symm
    _≤∫ t in Ioc a x,B t := hCmp
    _≤∫ t in Ioc a b,B t := by
      apply setIntegral_mono_set ((hB.continuousOn.integrableOn_compact (μ:=(volume : Measure ℝ)) (isCompact_Icc (a:=a) (b:=b))).mono_set
        Ioc_subset_Icc_self) (ae_of_all _ (fun t=>add_nonneg (sq_nonneg (f t)) (sq_nonneg (g t))))
      exact ae_of_all _ (fun _ ht=>⟨ht.1,ht.2.trans hx.2⟩)

#print axioms native_hofer_real_line_left_zero_square_le_actual_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
