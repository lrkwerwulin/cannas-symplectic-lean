import CannasHarness.Chapter11HoferNative76ActualSingleBubbleMarkedLimit

/-! Literal original source marks and actual boundary-preserving
normalizations. The three given genuine regular leaf arcs have
continuous compactifications whose endpoints lie in the true
excluded set; their interiors, not their closures, are disjoint. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11500000
open Set Filter Function Topology Metric
open scoped Topology Filter
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBubble
local notation "P" => CylinderModel
private abbrev rawUnitCircle : Set P := fun z=>z.1^2+z.2^2=(1:ℝ)^2
private abbrev rawMarks : Fin 3→P := ![(1,0),(0,1),(-1,0)]
local notation "C" => rawUnitCircle

theorem rawHoferEq76TrueProjectedLimitConnectsTwoDistinctLeavesOnAnArcAvoidingTheBubble
    {M : Type*} [MetricSpace M] (Z : Set M) (ℓ : Fin 3→ℝ→M)
    (hℓ : ∀ i,ContinuousOn (ℓ i) (Icc (0:ℝ) 1))
    (hTips : ∀ i,ℓ i 0∈Z ∧ ℓ i 1∈Z)
    (hLeaves : Pairwise fun i j=>Disjoint (ℓ i '' Ioo (0:ℝ) 1) (ℓ j '' Ioo (0:ℝ) 1))
    {ε : ℝ} (hε : 0<ε)
    (u : ℕ→P→M) (φ : ℕ→P→P) (σ : ℕ→ℕ) (g : P→M) (b : C)
    (hu : ∀ n,ContinuousOn (u n) C) (hφ : ∀ n,ContinuousOn (φ n) C)
    (hMaps : ∀ n,MapsTo (φ n) C C)
    (hMarks : ∀ n i,u n (φ n (rawMarks i))∈ℓ i '' Ioo (0:ℝ) 1)
    (hGap : ∀ n z,z∈C→ε≤Metric.infDist (u n z) Z)
    (hConv : ∀ K : Set P,IsCompact K→K⊆C\{b.val}→∀ δ>0,
      ∀ᶠ n in atTop,∀ z∈K,dist (u (σ n) (φ (σ n) z)) (g z)<δ) :
    ∃ i : Fin 3,
      nativeHofer76ActualArc i⊆C\{b.val} ∧
      0<Metric.infDist b.val (nativeHofer76ActualArc i) ∧
      IsEmbedding (fun t : nativeHofer76ActualArcSpan i=>(Real.cos t.val,Real.sin t.val)) ∧
      ContinuousOn (fun t=>g (Real.cos t,Real.sin t)) (nativeHofer76ActualArcSpan i) ∧
      g (rawMarks i)∈ℓ i '' Ioo (0:ℝ) 1 ∧ ε≤Metric.infDist (g (rawMarks i)) Z ∧
      g (rawMarks (nativeHofer76MarkNext i))∈ℓ (nativeHofer76MarkNext i) '' Ioo (0:ℝ) 1 ∧
      ε≤Metric.infDist (g (rawMarks (nativeHofer76MarkNext i))) Z ∧
      0<dist (g (Real.cos (nativeHofer76ArcStart i),Real.sin (nativeHofer76ArcStart i)))
        (g (Real.cos (nativeHofer76ArcEnd i),Real.sin (nativeHofer76ArcEnd i))) ∧
      ¬∃ c : M,EqOn g (fun _=>c) (C\{b.val}) :=
  actual_native_hofer_76_three_marked_boundary_leaf_limit_nonconstant_away_from_one_point
    Z (fun i=>ℓ i '' Ioo (0:ℝ) 1)
    (fun i=>native_hofer_76_actual_leaf_arc_closure_adds_only_excluded_tips Z (ℓ i) (hℓ i)
      (hTips i).1 (hTips i).2) hLeaves hε u φ σ g b.val hu hφ hMaps hMarks hGap hConv

#print axioms rawHoferEq76TrueProjectedLimitConnectsTwoDistinctLeavesOnAnArcAvoidingTheBubble
#print axioms native_hofer_76_actual_counterclockwise_arc_avoids_one_point_with_positive_gap
