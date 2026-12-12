import CannasHarness.Chapter11HoferNativeHalfCylinderActionLimit

/-! Exact mean longitudinal gain on every positive strip and a
strict limiting contact-action bound from actual gain, in particular
from an end whose real-coordinate mean escapes upward. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel

/-- The actual real-coordinate slice average, with the same period-one lift. -/
def nativeHalfLongitudinalMean (a : P→ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, a (s,t)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Fubini and the actual CR equation identify longitudinal gain
with the integral of the true signed α-action. -/
theorem actual_hofer_halfStrip_longitudinal_gain_and_action_integrable
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (r s : ℝ) (hr : 0<r) (hrs : r≤s) :
    IntervalIntegrable (nativeHalfSliceAction α F.u) volume r s ∧
      (nativeHalfLongitudinalMean F.a s-nativeHalfLongitudinalMean F.a r =
        ∫ q in r..s, nativeHalfSliceAction α F.u q) := by
  let W := Ioc r s
  let T := Ioc (0:ℝ) 1
  let D : P→ℝ := fun z=>fderiv ℝ F.a z domainS
  have hGrad := F.smooth_a.continuousOn_fderiv_of_isOpen hoferOpenHalfPlane_isOpen
    (by simp)
  have hD : ContinuousOn D hoferOpenHalfPlane := hGrad.clm_apply continuous_const.continuousOn
  have hComp : Icc r s ×ˢ Icc (0:ℝ) 1⊆hoferOpenHalfPlane :=
    fun _ hz=>⟨hr.trans_le hz.1.1,mem_univ _⟩
  have hi : IntegrableOn D (W×ˢT) ((volume : Measure ℝ).prod volume) :=
    ((hD.mono hComp).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hiSwap : Integrable (Function.uncurry (fun x y=>D (x,y)))
      ((volume.restrict W).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    exact hi
  have hFTC (t : ℝ) : (∫ x in W,D (x,t)) = F.a (s,t)-F.a (r,t) := by
    change (∫ x in Ioc r s,D (x,t)) = _
    rw [←intervalIntegral.integral_of_le hrs]
    have hdc : ContinuousOn (fun x : ℝ=>D (x,t)) (Icc r s) :=
      hD.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx=>⟨hr.trans_le hx.1,mem_univ _⟩)
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      (hdc.intervalIntegrable_of_Icc hrs)
    intro x hx
    rw [uIcc_of_le hrs] at hx
    have hp : (x,t)∈hoferOpenHalfPlane := ⟨hr.trans_le hx.1,mem_univ _⟩
    have ha := ((F.smooth_a (x,t) hp).contDiffAt
      (hoferOpenHalfPlane_isOpen.mem_nhds hp)).differentiableAt (by simp)
    exact ha.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  have hEq (x : ℝ) (hx : x ∈ W) : (∫ y in T,D (x,y))=nativeHalfSliceAction α F.u x := by
    rw [nativeHalfSliceAction,intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t _=>
      (F.equations (x,t) ⟨hr.trans hx.1,mem_univ _⟩).real_s)
  have hFub : (∫ x in W, ∫ y in T,D (x,y))=∫ y in T,F.a (s,y)-F.a (r,y) := by
    rw [integral_integral_swap hiSwap]
    exact integral_congr_ae (Eventually.of_forall hFTC)
  have haC (x : ℝ) (hx : 0<x) : Continuous (fun t : ℝ=>F.a (x,t)) :=
    F.smooth_a.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨hx,mem_univ _⟩)
  refine ⟨?_,?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrs]
    exact hiSwap.integral_prod_left.congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hEq))
  rw [intervalIntegral.integral_of_le hrs,
    ←setIntegral_congr_fun measurableSet_Ioc hEq, hFub, nativeHalfLongitudinalMean,
    nativeHalfLongitudinalMean,←intervalIntegral.integral_sub
      ((haC s (hr.trans_le hrs)).intervalIntegrable 0 1) ((haC r hr).intervalIntegrable 0 1),
    intervalIntegral.integral_of_le zero_le_one]

/-- Actual upward longitudinal gain gives the sharp secant lower
bound for the finite limiting signed α-action. -/
theorem actual_hofer_halfStrip_action_limit_ge_mean_secant
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (L r s : ℝ) (hr : 0<r) (hrs : r<s)
    (hBound : ∀ q>0,nativeHalfSliceAction α F.u q≤L) :
    (nativeHalfLongitudinalMean F.a s-nativeHalfLongitudinalMean F.a r)/(s-r)≤L := by
  obtain ⟨hI,hGain⟩ := actual_hofer_halfStrip_longitudinal_gain_and_action_integrable α R J F r s hr hrs.le
  have hInt := intervalIntegral.integral_mono_on hrs.le hI (intervalIntegrable_const (c:=L))
    (fun q hq=>hBound q (hr.trans_le hq.1))
  rw [←hGain,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hInt
  exact (div_le_iff₀ (sub_pos.mpr hrs)).mpr hInt

/-- A genuine upward escaping positive end has strictly positive
limiting α-action. This does not produce target convergence. -/
theorem actual_finite_hofer_halfStrip_positive_mean_end_has_positive_action
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (huSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ, ∃ s>1,C<nativeHalfLongitudinalMean F.a s) :
    ∃ L : ℝ, 0<L ∧ Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      ∀ r>0, L=nativeHalfSliceAction α F.u r+
        (∫⁻ z in halfStripTail r, ENNReal.ofReal (nativeHalfHorizontalDensity α R J F.u z)
          ∂(volume.prod volume)).toReal := by
  obtain ⟨L,hLim,hTail,_,hBound⟩ :=
    actual_finite_hofer_halfStrip_action_limit α hα R hR J F hJ huSeam hE
  obtain ⟨s,hs,hUp⟩ := hEscape (nativeHalfLongitudinalMean F.a 1)
  have hLe := actual_hofer_halfStrip_action_limit_ge_mean_secant α R J F L 1 s
    zero_lt_one hs hBound
  exact ⟨L,(div_pos (sub_pos.mpr hUp) (sub_pos.mpr hs)).trans_le hLe,hLim,hTail⟩

/-- Uniform divergence upward of the actual real component on the
period-one slice supplies mean divergence, without an action premise. -/
theorem actual_hofer_uniform_positive_end_mean_escape
    (a : P→ℝ) (ha : ContDiffOn ℝ ∞ a hoferOpenHalfPlane)
    (hEscape : ∀ C : ℝ, ∀ᶠ s in atTop, ∀ t∈Icc (0:ℝ) 1,C≤a (s,t)) :
    ∀ C : ℝ, ∃ s>1,C<nativeHalfLongitudinalMean a s := by
  intro C
  have hev := (hEscape (C+1)).and (eventually_gt_atTop (1:ℝ))
  obtain ⟨s,hs,hgt⟩ := hev.exists
  have h0 : 0<s := zero_lt_one.trans hgt
  have hCont := ha.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun t=>show (s,t)∈hoferOpenHalfPlane from ⟨h0,mem_univ _⟩)
  have hInt := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ)≤1 from zero_le_one)
    (intervalIntegrable_const (c:=C+1)) (hCont.intervalIntegrable 0 1) hs
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at hInt
  exact ⟨s,hgt,(lt_add_one C).trans_le hInt⟩

#print axioms actual_hofer_halfStrip_longitudinal_gain_and_action_integrable
#print axioms actual_hofer_halfStrip_action_limit_ge_mean_secant
#print axioms actual_finite_hofer_halfStrip_positive_mean_end_has_positive_action
#print axioms actual_hofer_uniform_positive_end_mean_escape
end CannasHarness.Smooth.Ch11HoferEnergy
