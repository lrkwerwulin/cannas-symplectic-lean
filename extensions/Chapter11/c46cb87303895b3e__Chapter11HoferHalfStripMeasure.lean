import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact nonnegative product Lebesgue measure on a genuine
half-strip. No curve or energy bound is produced by this module. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open scoped ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferHalfStrip
local notation "P" => ℝ×ℝ

def halfStripTail (r : ℝ) : Set P := Ioi r ×ˢ Ioc (0:ℝ) 1
def halfStripBand : Set P := halfStripTail 0
def halfStripWindow (n : ℕ) : Set P := Ioc (0:ℝ) (n:ℝ) ×ˢ Ioc (0:ℝ) 1

def halfStripSlice (f : P→ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0:ℝ) 1, f (s,t)

theorem halfStripTail_subset_band {r : ℝ} (hr : 0≤r) :
    halfStripTail r⊆halfStripBand :=
  Set.prod_mono (Ioi_subset_Ioi hr) subset_rfl

theorem halfStripTail_measurable (r : ℝ) : MeasurableSet (halfStripTail r) :=
  measurableSet_Ioi.prod measurableSet_Ioc

theorem halfStripSlice_measurable (f : P→ℝ≥0∞) (hf : Measurable f) :
    Measurable (halfStripSlice f) := by
  exact Measurable.lintegral_prod_right' (ν:=(volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)) hf

/-- Actual Tonelli for the given real half-strip; no supplied slice
energy or measure comparison. -/
theorem halfStrip_tail_tonelli (f : P→ℝ≥0∞) (hf : Measurable f) (r : ℝ) :
    (∫⁻ z in halfStripTail r, f z ∂(volume.prod volume)) =
      ∫⁻ s in Ioi r, halfStripSlice f s := by
  exact setLIntegral_prod f hf.aemeasurable

private theorem halfStripWindow_mono : Monotone halfStripWindow := by
  intro n m h
  exact Set.prod_mono (Ioc_subset_Ioc le_rfl (Nat.cast_le.mpr h)) subset_rfl

private theorem halfStrip_windows_union :
    (⋃ n,halfStripWindow n)=halfStripBand := by
  apply Subset.antisymm
  · exact iUnion_subset (fun _=>Set.prod_mono (fun _ hx=>hx.1) subset_rfl)
  · intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt z.1
    exact mem_iUnion.mpr ⟨n,⟨⟨hz.1,hn.le⟩,hz.2⟩⟩

/-- Increasing finite s-windows recover the full genuine half-strip
lower integral, even before its finiteness is known. -/
theorem halfStrip_lintegral_window_exhaustion (f : P→ℝ≥0∞) :
    (∫⁻ z in halfStripBand, f z ∂(volume.prod volume)) =
      ⨆ n, ∫⁻ z in halfStripWindow n, f z ∂(volume.prod volume) := by
  rw [← halfStrip_windows_union,setLIntegral_iUnion_of_directed _ halfStripWindow_mono.directed_le]

/-- Finite nonnegative mass on the genuine half-strip forces the
mass of the decreasing real s-tails to tend to zero. -/
theorem finite_halfStrip_tails_tendsto_zero (f : P→ℝ≥0∞)
    (hF : (∫⁻ z in halfStripBand, f z ∂(volume.prod volume))<∞) :
    Tendsto (fun r : ℝ=>∫⁻ z in halfStripTail r, f z ∂(volume.prod volume)) atTop (𝓝 0) := by
  let μ : Measure P := (volume : Measure P)
  let ν := (μ.restrict halfStripBand).withDensity f
  have hv (r : ℝ) (hr : 0≤r) :
      ν (halfStripTail r) = ∫⁻ z in halfStripTail r, f z ∂(volume.prod volume) := by
    unfold ν
    rw [withDensity_apply _ (halfStripTail_measurable r)]
    change (∫⁻ z, f z ∂((μ.restrict halfStripBand).restrict (halfStripTail r))) = _
    rw [Measure.restrict_restrict_of_subset (halfStripTail_subset_band hr)]
    rfl
  have hAnt : Antitone halfStripTail := by
    intro r s hrs
    exact Set.prod_mono (Ioi_subset_Ioi hrs) subset_rfl
  have hNone : (⋂ r : ℝ, halfStripTail r)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hz₁ : z.1<z.1 := (mem_iInter.mp hz z.1).1
    exact (lt_irrefl _) hz₁
  have hFin : ν (halfStripTail 0) ≠ ∞ := by
    rw [hv 0 le_rfl]
    exact hF.ne
  have hV : Tendsto (ν ∘ halfStripTail) atTop (𝓝 (ν (⋂ r : ℝ,halfStripTail r))) :=
    tendsto_measure_iInter_atTop (fun r=>(halfStripTail_measurable r).nullMeasurableSet)
      hAnt ⟨0,hFin⟩
  rw [hNone,measure_empty] at hV
  apply hV.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  exact hv r hr

/-- A finite half-strip nonnegative integral cannot carry a slice
uniformly bounded below by ε>0 at every time in any real tail. -/
theorem finite_halfStrip_exists_arbitrarily_late_small_slice
    (f : P→ℝ≥0∞) (hf : Measurable f)
    (hF : (∫⁻ z in halfStripBand, f z ∂(volume.prod volume))<∞)
    (r : ℝ) (hr : 0≤r) (ε : ℝ≥0∞) (hε : 0<ε) :
    ∃ s>r, halfStripSlice f s<ε := by
  by_contra! hn
  have hTail : (∫⁻ z in halfStripTail r, f z ∂(volume.prod volume))<∞ :=
    (lintegral_mono_set (halfStripTail_subset_band hr)).trans_lt hF
  rw [halfStrip_tail_tonelli f hf] at hTail
  have hLow : (∫⁻ s in Ioi r, ε ∂(volume : Measure ℝ)) ≤
      ∫⁻ s in Ioi r, halfStripSlice f s :=
    setLIntegral_mono' measurableSet_Ioi (fun s hs=>hn s hs)
  rw [setLIntegral_const,Real.volume_Ioi,ENNReal.mul_top hε.ne'] at hLow
  exact hTail.not_ge hLow

/-- A single actual sequence of real times tending to +∞ on which
the slice of a finite nonnegative density tends to zero. -/
theorem finite_halfStrip_vanishing_slice_sequence
    (f : P→ℝ≥0∞) (hf : Measurable f)
    (hF : (∫⁻ z in halfStripBand, f z ∂(volume.prod volume))<∞) :
    ∃ s : ℕ→ℝ, Tendsto s atTop atTop ∧ (∀ n : ℕ, (n:ℝ)<s n) ∧
      Tendsto (fun n=>halfStripSlice f (s n)) atTop (𝓝 0) := by
  classical
  let ε : ℕ→ℝ := fun n=>1/((n:ℝ)+1)
  have hSmall (n : ℕ) : ∃ s>(n:ℝ), halfStripSlice f s<ENNReal.ofReal (ε n) := by
    have hn : 0<ε n := by unfold ε; positivity
    exact finite_halfStrip_exists_arbitrarily_late_small_slice f hf hF n (Nat.cast_nonneg n)
      _ (ENNReal.ofReal_pos.mpr hn)
  choose s hs hq using hSmall
  have hE : Tendsto (fun n=>ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto ε atTop (𝓝 0))
  refine ⟨s,tendsto_atTop_mono (fun n=>(hs n).le) tendsto_natCast_atTop_atTop,hs,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE
    (fun _=>by positivity) (fun n=>(hq n).le)

/-- The same late slices can make two specified finite nonnegative
densities vanish, by applying the calculation to their sum. -/
theorem finite_halfStrip_two_densities_common_vanishing_slices
    (f g : P→ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hF : (∫⁻ z in halfStripBand, f z ∂(volume.prod volume))<∞)
    (hG : (∫⁻ z in halfStripBand, g z ∂(volume.prod volume))<∞) :
    ∃ s : ℕ→ℝ, Tendsto s atTop atTop ∧ (∀ n : ℕ, (n:ℝ)<s n) ∧
      Tendsto (fun n=>halfStripSlice f (s n)) atTop (𝓝 0) ∧
      Tendsto (fun n=>halfStripSlice g (s n)) atTop (𝓝 0) := by
  have hSum :
      (∫⁻ z in halfStripBand, f z+g z ∂(volume.prod volume))<∞ := by
    rw [lintegral_add_left hf g]
    exact ENNReal.add_lt_top.mpr ⟨hF,hG⟩
  obtain ⟨s,hs,hsn,hq⟩ := finite_halfStrip_vanishing_slice_sequence
    (fun z=>f z+g z) (hf.add hg) hSum
  refine ⟨s,hs,hsn,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq
      (fun _=>by positivity) (fun _=>lintegral_mono fun _=>le_self_add)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq
      (fun _=>by positivity) (fun _=>lintegral_mono fun _=>le_add_self)

#print axioms halfStrip_tail_tonelli
#print axioms halfStrip_lintegral_window_exhaustion
#print axioms finite_halfStrip_tails_tendsto_zero
#print axioms finite_halfStrip_exists_arbitrarily_late_small_slice
#print axioms finite_halfStrip_vanishing_slice_sequence
#print axioms finite_halfStrip_two_densities_common_vanishing_slices
end CannasHarness.Smooth.Ch11HoferHalfStrip
