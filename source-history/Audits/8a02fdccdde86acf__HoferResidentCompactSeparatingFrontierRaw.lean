import CannasHarness.Chapter11HoferNativeCRWeakMixedTestSymmetry

/-! Readiness check only: verify the allowed narrow alternative to
missing Mathlib distribution uniqueness. A positive-measure set
inside the actual ball contains a positive compact subset and
has a smooth bounded cutoff near that compact subset. This does
not itself assert separation by smooth tests. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal Manifold
namespace HoferResidentCompactSeparatingFrontierRaw
open CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem positive_compact_and_smooth_cutoff_in_actual_ball
    (p : P) (ε : ℝ) (S : Set P) (hS : MeasurableSet S) (hSB : S⊆ball p ε)
    (hPos : 0<(Measure.restrict ν (ball p ε)) S) :
    ∃ K⊆S,IsCompact K ∧ 0<(Measure.restrict ν (ball p ε)) K ∧
      ∃ χ : P→ℝ,ContDiff ℝ ∞ χ ∧ tsupport χ⊆ball p ε ∧
        Set.range χ⊆Icc 0 1 ∧ ∀ z∈K,χ z=1 := by
  let μ := Measure.restrict ν (ball p ε)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  haveI : Measure.InnerRegular μ := inferInstance
  obtain ⟨K,hKS,hK,hμK⟩ := hS.exists_lt_isCompact (μ:=μ) hPos
  have hKB := hKS.trans hSB
  obtain ⟨δ,hδ,hD⟩ := hK.exists_cthickening_subset_open isOpen_ball hKB
  obtain ⟨χ,hχ,hRange,hSupp,hOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓘(ℝ,P)) (n:=(⊤:ℕ∞))
      Metric.isOpen_thickening hK.isClosed (Metric.self_subset_thickening hδ K)
  have ht : tsupport χ⊆ball p ε := by
    change closure (support χ)⊆_
    rw [hSupp]
    exact (closure_minimal (Metric.thickening_subset_cthickening δ K) Metric.isClosed_cthickening).trans hD
  exact ⟨K,hKS,hK,hμK,χ,hχ.contDiff,ht,hRange,fun z hz=>(hOne z).mp hz⟩

#print axioms positive_compact_and_smooth_cutoff_in_actual_ball
end HoferResidentCompactSeparatingFrontierRaw
