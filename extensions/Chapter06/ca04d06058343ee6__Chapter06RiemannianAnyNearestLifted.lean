import CannasHarness.Chapter06RiemannianNativeClosePair
import CannasHarness.Chapter06RiemannianCompactDiagonalDistance
import CannasHarness.Chapter06RiemannianLiteralNearestNormalLift
import CannasHarness.Chapter06RiemannianNormalizedMinimizer

/-! A single positive original distance threshold works simultaneously
for all possible minimizers. No preferred choice is used, so distinct
nearest points would give distinct actual normal vectors in the same
injectivity disk with exactly the same endpoint. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold ENNReal
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle IE M
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i

theorem actual_compact_all_nearest_have_short_normal_lift {G : SmoothRiemannianMetric E M}
    (hK : IsCompact (range i)) (g : CompactNativeExponential G (range i)) {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d < (⊤ : ℝ≥0∞) ∧ d ≤ ENNReal.ofReal (Real.sqrt r) ∧ ∀ (x : X) (y : M),
      originalPiecewiseEDist G (i x) y < d →
      (∀ x' : X, originalPiecewiseEDist G (i x) y ≤ originalPiecewiseEDist G (i x') y) →
      ∃ z : NB, z.proj = x ∧ normalMetricToTangent h G z ∈ g.domain ∧
        originalTangentSquare G (normalMetricToTangent h G z) < r ∧
        g.toFun (normalMetricToTangent h G z) = y ∧
        originalPiecewiseEDist G (i x) y =
          ENNReal.ofReal (Real.sqrt (originalTangentSquare G (normalMetricToTangent h G z))) ∧
        OriginalUniqueSmoothGeodesic G y (i x) := by
  have hL (p : range i) := g.short_pair_neighborhood p.prop
  choose O A hOo hOp hA using hL
  let W : Set (M × M) := ⋃ p, O p
  have hWo : IsOpen W := isOpen_iUnion hOo
  have hDiag : ∀ x ∈ range i, (x,x) ∈ W := fun x hx =>
    mem_iUnion.2 ⟨⟨x,hx⟩,hOp ⟨x,hx⟩⟩
  obtain ⟨d₀,hd₀,hdf,hD⟩ := original_compact_diagonal_radius G hK hWo hDiag
  let d := min d₀ (ENNReal.ofReal (Real.sqrt r))
  have hRoot := Real.sqrt_pos.2 hr
  refine ⟨d,lt_min hd₀ (ENNReal.ofReal_pos.2 hRoot),(min_le_left _ _).trans_lt hdf,min_le_right _ _,?_⟩
  intro x y hDist hNear
  have hxM : i x ∈ range i := mem_range_self x
  have hP : (i x,y) ∈ W := hD (i x) hxM y (hDist.trans_le (min_le_left _ _))
  obtain ⟨p,hp⟩ := mem_iUnion.mp hP
  obtain ⟨hx,B,v,hv,hvδ,hEnd,hDom,hEval⟩ := hA p (i x) y hp
  obtain ⟨z,hz,hLz,hLen⟩ := actual_nearest_base_normal_lift h hx B hv hvδ.le hEnd hNear
  let t := normalMetricToTangent h G z
  let s := originalTangentSquare G t
  have hs : 0 ≤ s := by
    change 0 ≤ (G.metric t.proj).bilinear t.snd t.snd
    by_cases h0 : t.snd = 0
    · simp [h0]
    · exact ((G.metric t.proj).positive _ h0).le
  have he : ENNReal.ofReal (Real.sqrt s) < ENNReal.ofReal (Real.sqrt r) :=
    hLen ▸ hDist.trans_le (min_le_right _ _)
  have hR : Real.sqrt s < Real.sqrt r := (ENNReal.ofReal_lt_ofReal_iff hRoot).1 he
  have hSq := (sq_lt_sq₀ (Real.sqrt_nonneg s) (Real.sqrt_nonneg r)).2 hR
  rw [Real.sq_sqrt hs,Real.sq_sqrt hr.le] at hSq
  obtain ⟨hSm,hMin,hU⟩ := B.reversed_actual_normalized_minimizer hv hvδ
  have hx0 : (extChartAt IE p.val).symm (extChartAt IE p.val (i x)) = i x :=
    (extChartAt IE p.val).left_inv hx
  have hGeom : OriginalUniqueSmoothGeodesic G (B.point v)
      ((extChartAt IE p.val).symm (extChartAt IE p.val (i x))) := ⟨_,hSm,hMin,hU⟩
  have hG : OriginalUniqueSmoothGeodesic G y (i x) :=
    Eq.mp (congrArg₂ (OriginalUniqueSmoothGeodesic G) hEnd hx0) hGeom
  exact ⟨z,hz,hLz.symm ▸ hDom,hSq,hLz.symm ▸ hEval,hLen,hG⟩

#print axioms actual_compact_all_nearest_have_short_normal_lift
end CannasHarness.Smooth.Ch06RiemannianCoordinates
