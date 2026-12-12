import CannasHarness.Chapter11HoferNativeLongitudinalMeanDrift
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Exact Tonelli identity for the integrated future horizontal
tail. The weight is the real length of the intervening s-interval,
not an abstract decay or moment assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel

/-- Integrating all future nonnegative real tails gives the exact
first moment above the reference time, by Tonelli on q<x. -/
theorem actual_integrated_future_tails_eq_first_moment
    (g : ℝ→ℝ≥0∞) (hg : Measurable g) (r : ℝ) :
    (∫⁻ q in Ioi r, (∫⁻ x in Ioi q,g x))=
      ∫⁻ x in Ioi r, ENNReal.ofReal (x-r)*g x := by
  classical
  let U := Ioi r
  let μ := (volume : Measure ℝ).restrict U
  let S := {z : ℝ×ℝ | z.1<z.2}
  let f : ℝ×ℝ→ℝ≥0∞ := S.indicator (g∘Prod.snd)
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  have hf : Measurable f := (hg.comp measurable_snd).indicator hS
  have hRow (q : ℝ) (hq : q∈U) :
      (∫⁻ x, f (q,x) ∂μ)=∫⁻ x in Ioi q,g x := by
    have he : (fun x : ℝ=>f (q,x))=(Ioi q).indicator g := by
      funext x
      by_cases hx : q<x <;> simp [f,S,hx]
    rw [he,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict_of_subset]
    exact Ioi_subset_Ioi hq.le
  have hCol (x : ℝ) :
      (∫⁻ q, f (q,x) ∂μ)=ENNReal.ofReal (x-r)*g x := by
    have he : (fun q : ℝ=>f (q,x))=(Iio x).indicator (fun _=>g x) := by
      funext q
      by_cases hq : q<x <;> simp [f,S,hq]
    rw [he,lintegral_indicator_const measurableSet_Iio]
    change g x*(volume : Measure ℝ).restrict (Ioi r) (Iio x)=_
    rw [Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo,mul_comm]
  calc
    _=∫⁻ q,∫⁻ x, f (q,x) ∂μ ∂μ :=
      setLIntegral_congr_fun measurableSet_Ioi (fun q hq=>(hRow q hq).symm)
    _=∫⁻ x,∫⁻ q, f (q,x) ∂μ ∂μ := lintegral_lintegral_swap hf.aemeasurable
    _=_ := lintegral_congr hCol

def nativeHoferHorizontalTail (H : P→ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in halfStripTail r, ENNReal.ofReal (H z) ∂(volume.prod volume)

def nativeHoferHorizontalFirstMoment (H : P→ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in halfStripTail r, ENNReal.ofReal (z.1-r)*ENNReal.ofReal (H z) ∂(volume.prod volume)

theorem nativeHoferHorizontalTail_antitone (H : P→ℝ) :
    Antitone (nativeHoferHorizontalTail H) :=
  fun _ _ hrs=>lintegral_mono_set (Set.prod_mono (Ioi_subset_Ioi hrs) subset_rfl)

/-- Native positive half-strip version of the exact first moment
identity. Continuity is only required on the original open half
plane, not across the artificial boundary s=0. -/
theorem actual_halfStrip_integrated_horizontal_tail_eq_first_moment
    (H : P→ℝ) (hH : ContinuousOn H hoferOpenHalfPlane) (r : ℝ) (hr : 0≤r) :
    (∫⁻ q in Ioi r,nativeHoferHorizontalTail H q)=nativeHoferHorizontalFirstMoment H r := by
  classical
  let F : P→ℝ≥0∞ := hoferOpenHalfPlane.piecewise (fun z=>ENNReal.ofReal (H z)) (fun _=>0)
  have hF : Measurable F :=
    (ENNReal.continuous_ofReal.comp_continuousOn hH).measurable_piecewise
      continuous_const.continuousOn hoferOpenHalfPlane_isOpen.measurableSet
  have heq (z : P) (hz : z∈hoferOpenHalfPlane) : F z=ENNReal.ofReal (H z) := by
    simp [F,hz]
  let g := halfStripSlice F
  have hg : Measurable g := halfStripSlice_measurable F hF
  have hRow (q : ℝ) (hq : 0≤q) :
      nativeHoferHorizontalTail H q=∫⁻ s in Ioi q,g s := by
    calc
      _=∫⁻ z in halfStripTail q,F z ∂(volume.prod volume) :=
        setLIntegral_congr_fun (halfStripTail_measurable q)
          (fun z hz=>(heq z (halfStripTail_subset_hoferOpenHalfPlane hq hz)).symm)
      _=_ := halfStrip_tail_tonelli F hF q
  have hWeighted : (∫⁻ z in halfStripTail r, ENNReal.ofReal (z.1-r)*F z ∂(volume.prod volume)) =
      ∫⁻ s in Ioi r, ENNReal.ofReal (s-r)*g s := by
    have hm : Measurable (fun z : P=>ENNReal.ofReal (z.1-r)*F z) :=
      (ENNReal.continuous_ofReal.comp (continuous_fst.sub continuous_const)).measurable.mul hF
    rw [halfStripTail,setLIntegral_prod _ hm.aemeasurable]
    refine lintegral_congr (fun s=>?_ )
    have hfS : Measurable (fun t : ℝ=>F (s,t)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal (s-r)*F (s,t))=
      ENNReal.ofReal (s-r)*(∫⁻ t in Ioc (0:ℝ) 1,F (s,t))
    exact lintegral_const_mul _ hfS
  calc
    _=∫⁻ q in Ioi r,(∫⁻ s in Ioi q,g s) :=
      setLIntegral_congr_fun measurableSet_Ioi (fun q hq=>hRow q (hr.trans_lt hq).le)
    _=∫⁻ s in Ioi r,ENNReal.ofReal (s-r)*g s := actual_integrated_future_tails_eq_first_moment g hg r
    _=∫⁻ z in halfStripTail r, ENNReal.ofReal (z.1-r)*F z ∂(volume.prod volume) := hWeighted.symm
    _=_ := setLIntegral_congr_fun (halfStripTail_measurable r) (fun z hz=>
      congrArg (fun x : ℝ≥0∞=>ENNReal.ofReal (z.1-r)*x) (heq z (halfStripTail_subset_hoferOpenHalfPlane hr hz)))

#print axioms actual_integrated_future_tails_eq_first_moment
#print axioms actual_halfStrip_integrated_horizontal_tail_eq_first_moment
end CannasHarness.Smooth.Ch11HoferEnergy
