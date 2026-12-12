import CannasHarness.Chapter28CompactSmoothParameterAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Ch27MorseTaylor
open CannasHarness.Chapter28CompactSmoothParameterAverage

/-- The TRUE spatial set where a genuine compact-parameter tube stays
in an original open domain is OPEN, from the actual compact tube lemma. -/
theorem actual_compact_tube_open {E G X : Type*} [TopologicalSpace E]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
    (F : E × G → X) (hF : Continuous F) (U : Set X) (hU : IsOpen U) :
    IsOpen {x : E | ∀ t : G, F (x,t) ∈ U} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let O := F ⁻¹' U
  have hO : IsOpen O := hU.preimage hF
  have hsub : ({x} : Set E) ×ˢ (univ : Set G) ⊆ O := by
    rintro ⟨y,t⟩ ⟨hy,_ht⟩
    rcases hy with rfl
    exact hx t
  obtain ⟨V,W,hV,_hW,hxV,hallW,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hO hsub
  apply Filter.mem_of_superset (hV.mem_nhds (hxV (mem_singleton x)))
  intro y hy t
  exact hprod ⟨hy,hallW (mem_univ t)⟩

/-- A true smooth family on an ACTUAL open real-parameter tube has a
C-infinity actual unit-interval integral. The compact interval measure is
constructed/normalized explicitly; all smooth parameter charts are
constructed from the actual ambient family, never supplied jets. -/
theorem actual_interval_average_contDiffOn {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (F : E × ℝ → V) (O : Set (E × ℝ)) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (U : Set E) (hU : IsOpen U)
    (hsub : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (x,t) ∈ O) :
    ContDiffOn ℝ ∞ (fun x => ∫ t : ℝ in 0..1, F (x,t)) U := by
  let K := Icc (0 : ℝ) 1
  let μ : Measure K := Measure.comap (Subtype.val : K → ℝ) volume
  have hmass : μ univ = 1 := by
    rw [comap_subtype_coe_apply measurableSet_Icc,Set.image_univ,Subtype.range_coe]
    norm_num
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_iff.mpr hmass
  let A : E × K → V := fun q => F (q.1,q.2)
  have hcharts : ∀ q ∈ U ×ˢ (univ : Set K), Nonempty (SmoothParameterChart (P := ℝ) A q) := by
    intro q hq
    exact ⟨{
      chart := {
        U := U
        Vg := univ
        O := O
        hU := hU
        hVg := isOpen_univ
        hO := hO
        hx := hq.1
        hg := mem_univ _
        coordinate := Subtype.val
        hcoord := continuous_subtype_val.continuousOn
        F := F
        hF := hF.of_le (by simp)
        hsub := fun x hx t _ => hsub x hx t t.2
        agrees := fun _ _ _ _ => rfl }
      smooth := hF }⟩
  have hs := contDiffOn_smoothParameterAverage μ hmass hU A hcharts
  have heq (x : E) : (∫ t : K, A (x,t) ∂μ) = ∫ t : ℝ in 0..1, F (x,t) := by
    change (∫ t : K, F (x,(t : ℝ)) ∂Measure.comap (Subtype.val : K → ℝ) volume) = _
    calc
      _ = ∫ t in Icc (0 : ℝ) 1, F (x,t) := integral_subtype_comap measurableSet_Icc _
      _ = ∫ t in Ioc (0 : ℝ) 1, F (x,t) := integral_Icc_eq_integral_Ioc
      _ = _ := (intervalIntegral.integral_of_le zero_le_one).symm
  exact hs.congr (fun x _ => (heq x).symm)
#print axioms actual_compact_tube_open
#print axioms actual_interval_average_contDiffOn
end CannasHarness.Ch27MorseTaylor
