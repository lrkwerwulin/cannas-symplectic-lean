import CannasHarness.NativeLocalHaarDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Chapter28RelativeCornerIntervalIntegral
open CannasHarness.NativeLocalHaarDerivative

variable {X K V : Type} [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- True compact-parameter continuity with arbitrary topological base.
In particular the base can be the actual non-open corner subtype. -/
theorem continuous_compact_unitAverage (μ : Measure K) [IsFiniteMeasure μ]
    (hM : μ univ=1) (G : X×K→V) (hG : Continuous G) :
    Continuous (fun x ↦ ∫t : K,G (x,t) ∂μ) := by
  have hI (x : X) : Integrable (fun t : K↦G (x,t)) μ :=
    (hG.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε↦?_
  have hh : 0<ε/2 := half_pos hε
  have Hu : ∀ᶠ y in 𝓝 x,∀t∈(univ:Set K),dist (G (y,t)) (G (x,t))<ε/2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro g _
    have h₁ : ContinuousAt G (x,g) := hG.continuousAt
    have h₀ : ContinuousAt (fun w : X×K↦G (x,w.2)) (x,g) :=
      h₁.comp (f:=fun w : X×K↦(x,w.2)) (continuous_const.prodMk continuous_snd).continuousAt
    exact (h₁.dist h₀).eventually_lt continuousAt_const (by simpa using hh)
  filter_upwards [Hu] with y hy
  rw [dist_eq_norm_sub,←integral_sub (hI y) (hI x)]
  have hb (t : K) : ‖G (y,t)-G (x,t)‖≤ε/2 := by
    have ht := hy t (mem_univ t)
    rw [dist_eq_norm_sub] at ht
    exact ht.le
  have hle := norm_integral_le_of_norm_le_const (μ:=μ)
    (f:=fun t↦G (y,t)-G (x,t)) (Eventually.of_forall hb)
  rw [measureReal_def,hM,ENNReal.toReal_one,mul_one] at hle
  exact hle.trans_lt (half_lt_self hε)

abbrev ActualCornerUnitInterval := Icc (0:ℝ) 1

def actualCornerUnitIntervalMeasure : Measure ActualCornerUnitInterval :=
  Measure.comap (Subtype.val : ActualCornerUnitInterval→ℝ) volume

theorem actualCornerUnitIntervalMeasure_mass :
    actualCornerUnitIntervalMeasure univ=1 := by
  unfold actualCornerUnitIntervalMeasure
  rw [comap_subtype_coe_apply measurableSet_Icc,Set.image_univ,Subtype.range_coe]
  norm_num

theorem actualUnitInterval_integral_eq (g : ℝ→V) :
    (∫t : ActualCornerUnitInterval,g t.1 ∂actualCornerUnitIntervalMeasure)=∫t : ℝ in 0..1,g t := by
  unfold actualCornerUnitIntervalMeasure
  calc
    _=∫t in Icc (0:ℝ) 1,g t := integral_subtype_comap measurableSet_Icc _
    _=∫t in Ioc (0:ℝ) 1,g t := integral_Icc_eq_integral_Ioc
    _=_ := (intervalIntegral.integral_of_le zero_le_one).symm

omit [CompactSpace K] in
/-- Joint continuity within the literal parameter set is sufficient to
make its interval integral continuous within that same set. -/
theorem relativeUnitAverage_continuousOn (G : X×ℝ→V) (D : Set X)
    (hG : ContinuousOn G (D×ˢIcc (0:ℝ) 1)) :
    ContinuousOn (fun q↦∫t : ℝ in 0..1,G (q,t)) D := by
  let μ := actualCornerUnitIntervalMeasure
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_iff.mpr actualCornerUnitIntervalMeasure_mass
  let Gc : D×ActualCornerUnitInterval→V := fun p↦G (p.1.val,p.2.val)
  have hc : Continuous Gc :=
    hG.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun p↦⟨p.1.property,p.2.property⟩)
  rw [continuousOn_iff_continuous_restrict]
  have hs := continuous_compact_unitAverage μ actualCornerUnitIntervalMeasure_mass Gc hc
  have hE : (fun q : D ↦∫t : ActualCornerUnitInterval,Gc (q,t) ∂μ) =
    D.restrict (fun q↦∫t : ℝ in 0..1,G (q,t)) :=
    funext (fun q ↦ actualUnitInterval_integral_eq (fun t↦G (q.val,t)))
  rw [hE] at hs
  exact hs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For the actual regular-interior differentiation, use the existing
strict compact derivative result. No derivative extension in t is
assumed, and the compact t-window is the literal closed unit interval. -/
theorem relativeUnitAverage_hasFDerivAt_open (G : E×ℝ→V) (Q : E×ℝ→E→L[ℝ]V)
    (S : Set E) (hS : IsOpen S) (q : E) (hq : q∈S)
    (hG : ContinuousOn G (S×ˢIcc (0:ℝ) 1))
    (hQ : ContinuousOn Q (S×ˢIcc (0:ℝ) 1))
    (hD : ∀x∈S,∀t∈Icc (0:ℝ) 1,HasFDerivAt (fun y ↦G (y,t)) (Q (x,t)) x) :
    HasFDerivAt (fun x ↦∫t : ℝ in 0..1,G (x,t)) (∫t : ℝ in 0..1,Q (q,t)) q := by
  let μ := actualCornerUnitIntervalMeasure
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_iff.mpr actualCornerUnitIntervalMeasure_mass
  let Gc : E×ActualCornerUnitInterval→V := fun p↦G (p.1,p.2.val)
  let Qc : E×ActualCornerUnitInterval→E→L[ℝ]V := fun p↦Q (p.1,p.2.val)
  have hC : Continuous (fun p : E×ActualCornerUnitInterval↦(p.1,p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hcG : ContinuousOn Gc (S×ˢuniv) := hG.comp hC.continuousOn (fun p hp↦⟨hp.1,p.2.property⟩)
  have hcQ : ContinuousOn Qc (S×ˢuniv) := hQ.comp hC.continuousOn (fun p hp↦⟨hp.1,p.2.property⟩)
  have hd := hasFDerivAt_average_on_open_product μ Gc Qc hS hq hcG hcQ
    (fun x hx t ↦ hD x hx t.val t.property)
  have hE : (fun x : E ↦∫t : ActualCornerUnitInterval,Gc (x,t) ∂μ) =
      fun x ↦∫t : ℝ in 0..1,G (x,t) :=
    funext (fun x↦ actualUnitInterval_integral_eq (fun t↦G (x,t)))
  have hA : (∫t : ActualCornerUnitInterval,Qc (q,t) ∂μ)=∫t : ℝ in 0..1,Q (q,t) :=
    actualUnitInterval_integral_eq (fun t↦Q (q,t))
  rw [hE,hA] at hd
  exact hd
end CannasHarness.Chapter28RelativeCornerIntervalIntegral
