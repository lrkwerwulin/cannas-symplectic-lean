import CannasHarness.Chapter25ActualTorusSmoothGaugeProbes
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

/-! §25.5 p.160 b006–b009 uses integration against smooth top forms.
That realizes the regular dual, not every continuous functional. The
point evaluation functional on the literal compact flat torus is not
represented even by an integrable density for its flat area. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch25ActualSmoothDual

scoped instance angleMeasurableSpace : MeasurableSpace Real.Angle := borel Real.Angle
scoped instance angleBorelSpace : BorelSpace Real.Angle := ⟨rfl⟩

scoped instance angleSecondCountable : SecondCountableTopology Real.Angle :=
  inferInstanceAs (SecondCountableTopology (AddCircle (2 * Real.pi)))

private theorem angularCover_measurable : Measurable angularCover :=
  (Real.Angle.continuous_coe.comp continuous_fst).measurable.prodMk
    (Real.Angle.continuous_coe.comp continuous_snd).measurable

def angularFundamentalSquare : Set (ℝ × ℝ) :=
  Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi

def flatArea : Measure FlatTorus :=
  Measure.map angularCover (volume.restrict angularFundamentalSquare)

theorem flatArea_total :
    flatArea Set.univ = (ENNReal.ofReal (2 * Real.pi)) ^ 2 := by
  rw [flatArea,Measure.map_apply angularCover_measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ,angularFundamentalSquare]
  change (volume : Measure ℝ).prod volume (Ioo (-Real.pi) Real.pi ×ˢ Ioo (-Real.pi) Real.pi) = _
  rw [Measure.prod_prod,Real.volume_Ioo,show Real.pi - (-Real.pi) = 2 * Real.pi by ring,pow_two]

private theorem angle_lift_eq_zero_in_open_period {x : ℝ}
    (hx : x ∈ Ioo (-Real.pi) Real.pi) (he : (x : Real.Angle) = 0) : x = 0 := by
  have hc := congrArg Real.Angle.cos he
  rw [Real.Angle.cos_coe,Real.Angle.cos_zero] at hc
  have hl : -(2*Real.pi) < x := by linarith [hx.1,Real.pi_pos]
  have hu : x < 2*Real.pi := by linarith [hx.2,Real.pi_pos]
  exact (Real.cos_eq_one_iff_of_lt_of_lt hl hu).mp hc

theorem flatArea_origin_zero : flatArea {origin} = 0 := by
  have hs : MeasurableSet ({origin} : Set FlatTorus) := by
    rw [origin,← Set.singleton_prod_singleton]
    exact (measurableSet_singleton (0 : Real.Angle)).prod (measurableSet_singleton (0 : Real.Angle))
  rw [flatArea,Measure.map_apply angularCover_measurable hs,
    Measure.restrict_apply (angularCover_measurable hs)]
  apply measure_mono_null (t := {(0,0)})
  · intro x hx
    have he : angularCover x = origin := hx.1
    have h1 : (x.1 : Real.Angle) = 0 := congrArg Prod.fst he
    have h2 : (x.2 : Real.Angle) = 0 := congrArg Prod.snd he
    exact Prod.ext (angle_lift_eq_zero_in_open_period hx.2.1 h1)
      (angle_lift_eq_zero_in_open_period hx.2.2 h2)
  · rw [← Set.singleton_prod_singleton]
    change (volume : Measure ℝ).prod volume (({0} : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0
    rw [Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem peak_density_integrals_tendsto_zero (ρ : FlatTorus → ℝ) (hρ : Integrable ρ flatArea) :
    Tendsto (fun n : ℕ => ∫ p, peak n p * ρ p ∂flatArea) atTop (𝓝 0) := by
  have hne : ∀ᵐ p ∂flatArea, p ≠ origin := by
    rw [ae_iff]
    simpa using flatArea_origin_zero
  have hm (n : ℕ) : AEStronglyMeasurable (fun p => peak n p * ρ p) flatArea :=
    ((peak n).continuous.aestronglyMeasurable).mul hρ.aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ p ∂flatArea, ‖peak n p * ρ p‖ ≤ ‖ρ p‖ := by
    exact Filter.Eventually.of_forall fun p => by
      rw [norm_mul,Real.norm_eq_abs (peak n p),abs_of_nonneg (peak_nonneg n p)]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (peak_le_one n p) (norm_nonneg (ρ p))
  have hl : ∀ᵐ p ∂flatArea, Tendsto (fun n : ℕ => peak n p * ρ p) atTop (𝓝 ((0:FlatTorus → ℝ) p)) := by
    filter_upwards [hne] with p hp
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (height_nonneg p) (height_lt_one_off_origin hp)
    change Tendsto (fun n : ℕ => height p ^ n * ρ p) atTop (𝓝 0)
    simpa only [zero_mul] using ht.mul (tendsto_const_nhds (x := ρ p))
  simpa only [integral_zero'] using
    tendsto_integral_of_dominated_convergence (fun p => ‖ρ p‖) hm hρ.norm hb hl

theorem originEvaluation_not_regular_density (ρ : FlatTorus → ℝ) (hρ : Integrable ρ flatArea) :
    ¬ ∀ f : SmoothTorusTests, originEvaluation f = ∫ p, f.val p * ρ p ∂flatArea := by
  intro he
  have hone (n : ℕ) : (∫ p, peak n p * ρ p ∂flatArea) = 1 :=
    (he ⟨peak n,peakSmooth n⟩).symm.trans (peak_origin n)
  have ht := peak_density_integrals_tendsto_zero ρ hρ
  rw [show (fun n : ℕ => ∫ p, peak n p * ρ p ∂flatArea) = fun _ => 1 from funext hone] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

#print axioms flatArea_total
#print axioms flatArea_origin_zero
#print axioms peak_density_integrals_tendsto_zero
#print axioms originEvaluation_not_regular_density
end CannasHarness.Smooth.Ch25ActualSmoothDual
