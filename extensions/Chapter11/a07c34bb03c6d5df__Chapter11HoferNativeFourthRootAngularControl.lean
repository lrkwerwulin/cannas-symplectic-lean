import CannasHarness.Chapter11HoferPowerTailCutoff
import CannasHarness.Chapter11HoferNativeLongitudinalPoisson

/-! The actual weighted Hofer density controls an unbounded
fourth-root angular transform, with a unit-circle two-point
estimate from true FTC and stock Hölder. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2700000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

private theorem actual_unit_interval_sqrt_integral_le
    (g : ℝ→ℝ) (hg : ContinuousOn g (Icc (0:ℝ) 1))
    (hN : ∀ t∈Icc (0:ℝ) 1,0≤g t) :
    (∫ t in (0:ℝ)..1,Real.sqrt (g t))≤Real.sqrt (∫ t in (0:ℝ)..1,g t) := by
  let I := Icc (0:ℝ) 1
  let μ := (volume : Measure ℝ).restrict I
  let f := fun t=>Real.sqrt (g t)
  haveI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict I) univ<(∞ : ℝ≥0∞)
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,show I=Icc (0:ℝ) 1 from rfl,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hf : ContinuousOn f I := Real.continuous_sqrt.comp_continuousOn hg
  obtain ⟨v,_,hv⟩ := (isCompact_Icc : IsCompact I).exists_isMaxOn ⟨0,by simp⟩ hf.norm
  have hB : ∀ᵐ t ∂μ,‖f t‖≤‖f v‖ :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall (fun _ ht=>hv ht))
  have hLf : MemLp f (ENNReal.ofReal 2) μ :=
    MemLp.of_bound (hf.integrableOn_compact isCompact_Icc).aestronglyMeasurable _ hB
  have hL1 : MemLp (fun _ : ℝ=>(1:ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have hNf : 0≤ᵐ[μ] f := Eventually.of_forall (fun _=>Real.sqrt_nonneg _)
  have hN1 : 0≤ᵐ[μ] (fun _ : ℝ=>(1:ℝ)) := Eventually.of_forall (fun _=>zero_le_one)
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hNf hN1 hLf hL1
  have hSq : (fun t=>(f t)^2)=ᵐ[μ]g :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall (fun t ht=>Real.sq_sqrt (hN t ht)))
  have hμ : μ.real univ=1 := by
    change (volume.restrict I).real univ=1
    rw [measureReal_restrict_apply_univ,show I=Icc (0:ℝ) 1 from rfl,
      Real.volume_real_Icc_of_le zero_le_one,sub_zero]
  simp only [mul_one,Real.rpow_two] at hHolder
  rw [integral_congr_ae hSq,integral_const,hμ,one_smul] at hHolder
  simp only [one_pow,Real.one_rpow,mul_one] at hHolder
  simp_rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc]
  rw [←Real.sqrt_eq_rpow] at hHolder
  exact hHolder

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- The actual transformed angular partial is controlled pointwise
by the genuine cutoff density. No gradient comparison is assumed. -/
theorem actual_hofer_fourthRoot_native_angular_derivative_sq_le_density
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (s t : ℝ) (hs : 0<s) (ha1 : 1≤F.a (s,t)) :
    (deriv (fun q : ℝ=>nativeFourthRoot (F.a (s,q))) t)^2≤
      actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun (s,t) := by
  let z : P := (s,t)
  let c := nativePowerTailHoferCutoff
  let aS := fderiv ℝ F.a z domainS
  let aT := fderiv ℝ F.a z domainT
  have hz : z∈hoferOpenHalfPlane := ⟨hs,mem_univ t⟩
  have ha := ((F.smooth_a z hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)).differentiableAt (by simp)
  have haT : HasDerivAt (fun q : ℝ=>F.a (s,q)) aT t :=
    ha.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have hP := (nativeFourthRoot_hasDerivAt (F.a z) (zero_lt_one.trans_le ha1)).comp t haT
  have hEq : deriv (fun q : ℝ=>nativeFourthRoot (F.a (s,q))) t=deriv nativeFourthRoot (F.a z)*aT := by
    have he : deriv nativeFourthRoot (F.a z)=1/(4*Real.sqrt (F.a z)*nativeFourthRoot (F.a z)) :=
      (nativeFourthRoot_hasDerivAt (F.a z) (zero_lt_one.trans_le ha1)).deriv
    rw [he]
    exact hP.deriv
  have hN : 0≤nativeHalfHorizontalDensity α R J F.u z :=
    (actual_halfStrip_horizontal_and_cutoff_nonnegative α hα R hR J F hJ c z hz).1
  have hArea := actual_hofer_density_identity α hα R hR (J (F.u z)) F.u hoferOpenHalfPlane_isOpen
    F.smooth_u F.a c.toFun z hz ha (c.smooth.differentiable (by simp) (F.a z)) (F.equations z hz)
  change actualHoferDensity α F.u F.a c.toFun z=
    deriv c.toFun (F.a z)*(aS^2+aT^2)+c.toFun (F.a z)*nativeHalfHorizontalDensity α R J F.u z at hArea
  rw [hEq,mul_pow]
  change (deriv nativeFourthRoot (F.a z))^2*aT^2≤actualHoferDensity α F.u F.a c.toFun z
  calc
    _≤deriv c.toFun (F.a z)*aT^2 :=
      mul_le_mul_of_nonneg_right (nativeFourthRoot_deriv_sq_le_actual_cutoff _ ha1) (sq_nonneg _)
    _≤deriv c.toFun (F.a z)*(aS^2+aT^2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (c.deriv_nonneg _)
    _≤_ := by rw [hArea]; exact le_add_of_nonneg_right (mul_nonneg (c.lower _) hN)

theorem actual_hofer_power_cutoff_density_continuous_on_positive_slice
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (s : ℝ) (hs : 0<s) :
    Continuous (fun t : ℝ=>actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun (s,t)) := by
  have hC : ContinuousOn (actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun) hoferOpenHalfPlane := by
    intro z hz
    exact (actual_hofer_density_continuousAt α hα F.u hoferOpenHalfPlane_isOpen F.smooth_u
      F.a nativePowerTailHoferCutoff.toFun z hz
      ((F.smooth_a z hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz))
      nativePowerTailHoferCutoff.smooth.contDiffAt).continuousWithinAt
  exact hC.comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨hs,mem_univ _⟩)

/-- Real angle-to-angle fourth-root oscillation, with a genuinely
measured Hofer energy slice and no supplied estimate. -/
theorem actual_hofer_fourthRoot_angular_oscillation_le_cutoff_slice
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (s : ℝ) (hs : 0<s) (ha1 : ∀ t∈Icc (0:ℝ) 1,1≤F.a (s,t))
    (t u : ℝ) (ht : t∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    |nativeFourthRoot (F.a (s,t))-nativeFourthRoot (F.a (s,u))| ≤
      Real.sqrt ((nativeHalfSliceIntegral
        (actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun) s).toReal) := by
  let I := Icc (0:ℝ) 1
  let a : ℝ→ℝ := fun t=>F.a (s,t)
  let g := nativeFourthRoot∘a
  let W : ℝ→ℝ := fun t=>actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun (s,t)
  let d : ℝ→ℝ := fun t=>nativeCylinderPartial F.a domainT (s,t)/
    (4*Real.sqrt (a t)*nativeFourthRoot (a t))
  have hA : Continuous a :=
    F.smooth_a.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨hs,mem_univ _⟩)
  have hDT : Continuous (fun t : ℝ=>nativeCylinderPartial F.a domainT (s,t)) :=
    (nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainT).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _=>⟨hs,mem_univ _⟩)
  have hDC : ContinuousOn d I :=
    hDT.continuousOn.div ((continuousOn_const.mul (Real.continuous_sqrt.comp hA).continuousOn).mul
      (nativeFourthRoot_continuous.comp hA).continuousOn) (fun v hv=>by
        have hv0 : 0<a v := zero_lt_one.trans_le (ha1 v hv)
        exact (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hv0)) (nativeFourthRoot_pos hv0)).ne')
  have hD (v : ℝ) (hv : v∈I) : HasDerivAt g (d v) v := by
    have hz : (s,v)∈hoferOpenHalfPlane := ⟨hs,mem_univ _⟩
    have ha := (F.smooth_a (s,v) hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)
    have haT := (ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const v s).prodMk (hasDerivAt_id v))
    have h := (nativeFourthRoot_hasDerivAt (a v) (zero_lt_one.trans_le (ha1 v hv))).comp v haT
    have he : d v=(1/(4*Real.sqrt (a v)*nativeFourthRoot (a v)))*fderiv ℝ F.a (s,v) domainT := by
      dsimp only [d,nativeCylinderPartial]
      ring
    rw [he]
    exact h
  have hWC : Continuous W := actual_hofer_power_cutoff_density_continuous_on_positive_slice α hα R J F s hs
  have hWN (v : ℝ) : 0≤W v :=
    (actual_halfStrip_horizontal_and_cutoff_nonnegative α hα R hR J F hJ nativePowerTailHoferCutoff
      (s,v) ⟨hs,mem_univ _⟩).2
  have hLocal (x y : ℝ) (hx : x∈I) (hy : y∈I) (hxy : x≤y) :
      |g y-g x|≤∫ v in (0:ℝ)..1, Real.sqrt (W v) := by
    have hSub : Icc x y⊆I := Icc_subset_Icc hx.1 hy.2
    have hI : IntervalIntegrable d volume x y := (hDC.mono hSub).intervalIntegrable_of_Icc hxy
    have hRootC : Continuous (fun v=>Real.sqrt (W v)) := Real.continuous_sqrt.comp hWC
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v hv=>hD v (hSub (by rw [←uIcc_of_le hxy]; exact hv))) hI]
    have hL : (∫ v in x..y,‖d v‖) ≤ ∫ v in x..y,Real.sqrt (W v) :=
      intervalIntegral.integral_mono_on hxy hI.norm (hRootC.intervalIntegrable _ _) (fun v hv=>by
        rw [Real.norm_eq_abs,←(hD v (hSub hv)).deriv]
        exact Real.abs_le_sqrt (actual_hofer_fourthRoot_native_angular_derivative_sq_le_density
          α hα R hR J F hJ s v hs (ha1 v (hSub hv))))
    have hB : (∫ v in x..y,Real.sqrt (W v))≤∫ v in (0:ℝ)..1,Real.sqrt (W v) := by
      rw [intervalIntegral.integral_of_le hxy,intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set ((hRootC.intervalIntegrable (μ:=volume) 0 1).1)
        (Eventually.of_forall (fun _=>Real.sqrt_nonneg _))
        (Eventually.of_forall (fun _ hv=>⟨hx.1.trans_lt hv.1,hv.2.trans hy.2⟩))
    exact (by simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f:=d) hxy :
      |∫ v in x..y,d v|≤∫ v in x..y,‖d v‖).trans (hL.trans hB)
  have hPair : |g t-g u|≤∫ v in (0:ℝ)..1,Real.sqrt (W v) := by
    rcases le_total u t with hut | htu
    · exact hLocal u t hu ht hut
    · rw [abs_sub_comm]
      exact hLocal t u ht hu htu
  have hReal : (∫ v in (0:ℝ)..1,W v)=
      (nativeHalfSliceIntegral (actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun) s).toReal := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hWN) hWC.aestronglyMeasurable
  exact hPair.trans ((actual_unit_interval_sqrt_integral_le W hWC.continuousOn (fun v _=>hWN v)).trans_eq
    (congrArg Real.sqrt hReal))

#print axioms actual_hofer_fourthRoot_native_angular_derivative_sq_le_density
#print axioms actual_hofer_power_cutoff_density_continuous_on_positive_slice
#print axioms actual_hofer_fourthRoot_angular_oscillation_le_cutoff_slice
end CannasHarness.Smooth.Ch11HoferEnergy
