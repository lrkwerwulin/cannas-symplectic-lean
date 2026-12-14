import CannasHarness.Chapter11HoferNative76ActualCounterclockwiseUnitArcs
import CannasHarness.Chapter11HoferNative76ActualRegularLeafLimits

/-! The argument after Eq. (76) on printed p.544: if the actual
normalized projected maps converge uniformly on compact subsets
of the genuine punctured boundary, the limit is not constant there.
No subsequence, normalization or compactness is assumed by name. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Function Filter Topology Metric
open scoped Topology Filter
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel

theorem actual_native_hofer_76_three_marked_boundary_leaf_limit_nonconstant_away_from_one_point
    {M : Type*} [MetricSpace M]
    (Z : Set M) (L : Fin 3→Set M) (hClose : ∀ i,closure (L i)⊆L i∪Z)
    (hLeaves : Pairwise fun i j=>Disjoint (L i) (L j))
    {ε : ℝ} (hε : 0<ε)
    (u : ℕ→P→M) (φ : ℕ→P→P) (σ : ℕ→ℕ) (g : P→M) (b : P)
    (hu : ∀ n,ContinuousOn (u n) (nativeRoundBoundary 1))
    (hφ : ∀ n,ContinuousOn (φ n) (nativeRoundBoundary 1))
    (hPhiBoundary : ∀ n,MapsTo (φ n) (nativeRoundBoundary 1) (nativeRoundBoundary 1))
    (hMark : ∀ n i,u n (φ n (nativeHofer76ActualMark i))∈L i)
    (hGap : ∀ n z,z∈nativeRoundBoundary 1→ε≤Metric.infDist (u n z) Z)
    (hC0 : ∀ K : Set P,IsCompact K→K⊆nativeRoundBoundary 1\{b}→
      ∀ δ>0,∀ᶠ n in atTop,∀ z∈K,dist (u (σ n) (φ (σ n) z)) (g z)<δ) :
    ∃ i : Fin 3,
      nativeHofer76ActualArc i⊆nativeRoundBoundary 1\{b} ∧
      0<Metric.infDist b (nativeHofer76ActualArc i) ∧
      IsEmbedding (fun t : nativeHofer76ActualArcSpan i=>nativeHofer76ActualAngle t.val) ∧
      ContinuousOn (g∘nativeHofer76ActualAngle) (nativeHofer76ActualArcSpan i) ∧
      g (nativeHofer76ActualMark i)∈L i ∧ ε≤Metric.infDist (g (nativeHofer76ActualMark i)) Z ∧
      g (nativeHofer76ActualMark (nativeHofer76MarkNext i))∈L (nativeHofer76MarkNext i) ∧
      ε≤Metric.infDist (g (nativeHofer76ActualMark (nativeHofer76MarkNext i))) Z ∧
      0<dist (g (nativeHofer76ActualAngle (nativeHofer76ArcStart i)))
        (g (nativeHofer76ActualAngle (nativeHofer76ArcEnd i))) ∧
      ¬∃ c : M,EqOn g (fun _=>c) (nativeRoundBoundary 1\{b}) := by
  let v : ℕ→P→M := fun n z=>u (σ n) (φ (σ n) z)
  obtain ⟨i,hi,hGapSrc⟩ := native_hofer_76_actual_counterclockwise_arc_avoids_one_point_with_positive_gap b
  have hiK := native_hofer_76_actual_arc_compact i
  have hApprox : ∀ δ>0,∀ᶠ n in atTop,∀ z∈nativeHofer76ActualArc i,dist (v n z) (g z)<δ :=
    hC0 (nativeHofer76ActualArc i) hiK hi
  have hV (n : ℕ) : ContinuousOn (v n) (nativeHofer76ActualArc i) :=
    ((hu (σ n)).comp (hφ (σ n)) (hPhiBoundary (σ n))).mono (native_hofer_76_actual_arc_sub_original_boundary i)
  have hG : ContinuousOn g (nativeHofer76ActualArc i) :=
    native_hofer_76_actual_metric_uniform_limit_continuousOn v g hV hApprox
  have hGPath : ContinuousOn (g∘nativeHofer76ActualAngle) (nativeHofer76ActualArcSpan i) :=
    hG.comp native_hofer_76_actual_angle_continuous.continuousOn (fun t ht=>⟨t,ht,rfl⟩)
  have hLim (j : Fin 3) (hj : nativeHofer76ActualMark j∈nativeHofer76ActualArc i) :
      g (nativeHofer76ActualMark j)∈L j ∧ ε≤Metric.infDist (g (nativeHofer76ActualMark j)) Z := by
    have hjC : nativeHofer76ActualMark j∈nativeRoundBoundary 1 := (hi hj).1
    exact native_hofer_76_actual_marked_regular_leaf_limit hε (hClose j)
      (fun n=>v n (nativeHofer76ActualMark j)) (g (nativeHofer76ActualMark j))
      (native_hofer_76_actual_metric_limit_point_of_uniform_convergence v g hApprox hj)
      (Eventually.of_forall (fun n=>⟨hMark (σ n) j,hGap (σ n) _
        (hPhiBoundary (σ n) hjC)⟩))
  obtain ⟨hi₁,hi₂⟩ := native_hofer_76_actual_arc_contains_both_marks i
  obtain ⟨hL₁,hG₁⟩ := hLim i hi₁
  obtain ⟨hL₂,hG₂⟩ := hLim (nativeHofer76MarkNext i) hi₂
  have hNe : g (nativeHofer76ActualMark i)≠g (nativeHofer76ActualMark (nativeHofer76MarkNext i)) := by
    intro he
    exact Set.disjoint_left.mp (hLeaves (native_hofer_76_actual_next_mark_ne i)) hL₁ (he.symm ▸ hL₂)
  refine ⟨i,hi,hGapSrc,native_hofer_76_actual_arc_is_embedding i,hGPath,hL₁,hG₁,hL₂,hG₂,?_,?_⟩
  · rw [(native_hofer_76_actual_arc_endpoints i).1,(native_hofer_76_actual_arc_endpoints i).2]
    exact dist_pos.mpr hNe
  · rintro ⟨c,hc⟩
    exact hNe ((hc (hi hi₁)).trans (hc (hi hi₂)).symm)

theorem actual_native_hofer_76_no_constant_projected_limit_away_from_one_point
    {M : Type*} [MetricSpace M]
    (Z : Set M) (L : Fin 3→Set M) (hClose : ∀ i,closure (L i)⊆L i∪Z)
    (hLeaves : Pairwise fun i j=>Disjoint (L i) (L j))
    {ε : ℝ} (hε : 0<ε)
    (u : ℕ→P→M) (φ : ℕ→P→P) (σ : ℕ→ℕ) (b : P)
    (hu : ∀ n,ContinuousOn (u n) (nativeRoundBoundary 1))
    (hφ : ∀ n,ContinuousOn (φ n) (nativeRoundBoundary 1))
    (hPhiBoundary : ∀ n,MapsTo (φ n) (nativeRoundBoundary 1) (nativeRoundBoundary 1))
    (hMark : ∀ n i,u n (φ n (nativeHofer76ActualMark i))∈L i)
    (hGap : ∀ n z,z∈nativeRoundBoundary 1→ε≤Metric.infDist (u n z) Z) (c : M) :
    ¬(∀ K : Set P,IsCompact K→K⊆nativeRoundBoundary 1\{b}→
      ∀ δ>0,∀ᶠ n in atTop,∀ z∈K,dist (u (σ n) (φ (σ n) z)) c<δ) := by
  intro hC0
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hNot⟩ :=
    actual_native_hofer_76_three_marked_boundary_leaf_limit_nonconstant_away_from_one_point
      Z L hClose hLeaves hε u φ σ (fun _=>c) b hu hφ hPhiBoundary hMark hGap hC0
  exact hNot ⟨c,fun _ _=>rfl⟩

#print axioms actual_native_hofer_76_three_marked_boundary_leaf_limit_nonconstant_away_from_one_point
#print axioms actual_native_hofer_76_no_constant_projected_limit_away_from_one_point
end CannasHarness.Smooth.Ch11HoferNativeBubble
