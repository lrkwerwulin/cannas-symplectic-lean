import CannasHarness.Chapter06RiemannianNormalLocalDiffeomorph
import CannasHarness.Chapter06RiemannianNormalMetricDisk
import CannasHarness.Chapter06RiemannianNativeClosePair
import CannasHarness.Chapter06RiemannianLiteralNearestNormalLift
import CannasHarness.Chapter06RiemannianNormalizedMinimizer
import CannasHarness.Chapter06RiemannianCompactNearestProjection
import CannasHarness.Chapter06RiemannianLocalClosedNearest

/-! A thin local actual normal chart has the true closest point on the
entire closed submanifold, not just on an auxiliary compact set.
The compact set used in the proof is wholly local to one base point. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2150000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 55000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold ENNReal
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F
local notation "TM" => TangentBundle IE M
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,E)) (𝓘(ℝ,E)))
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "IN" => (ModelWithCorners.prod (𝓘(ℝ,F)) (𝓘(ℝ,Q)))

def TrueClosestNormalAt (g : CompactNativeExponential G (i '' (univ : Set X))) (z : NB) : Prop :=
  let y := g.toFun (normalMetricToTangent h G z)
  (∀ x : X, originalPiecewiseEDist G (i x) y = originalEDistanceTo G (range i) y ↔ x = z.proj) ∧
  originalPiecewiseEDist G (i z.proj) y = actualNormalMagnitude h G z ∧
  OriginalUniqueSmoothGeodesic G (i z.proj) y

theorem exists_thin_true_local_normal_chart (hi : IsClosedEmbedding i)
    (g : CompactNativeExponential G (i '' (univ : Set X))) (p : X) :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI := V.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := V.contMDiffVectorBundle (n := ∞) IF
    ∃ U : Set NB, IsOpen U ∧ literalNormalZero p ∈ U ∧
      U ⊆ (normalMetricToTangent h G) ⁻¹' g.domain ∧
      ∀ z ∈ U, IsLocalDiffeomorphAt IN IE ∞ (g.toFun ∘ normalMetricToTangent h G) z ∧
        TrueClosestNormalAt h G g z := by
  classical
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace F X
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  let L := normalMetricToTangent h G
  let f := g.toFun ∘ L
  let z₀ : NB := literalNormalZero p
  have hp : i p ∈ i '' (univ : Set X) := mem_image_of_mem i (mem_univ p)
  obtain ⟨O,A,hOo,hOp,hA⟩ := g.short_pair_neighborhood hp
  have hSing : ({i p} : Set M) ×ˢ ({i p} : Set M) ⊆ O := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    have ea : a = i p := ha
    have eb : b = i p := hb
    rw [ea,eb]
    exact hOp
  obtain ⟨B,Y,hBo,hYo,hpB,hpY,hBY⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_singleton hOo hSing
  have hpB' : i p ∈ B := hpB rfl
  have hpY' : i p ∈ Y := hpY rfl
  have hLocal : IsLocalDiffeomorphAt IN IE ∞ f z₀ :=
    actual_normal_shooting_local_diffeomorph_at_zero h G g (show p ∈ (univ : Set X) from mem_univ p)
  obtain ⟨e,he₀,hEq⟩ := hLocal
  let u : X → NB := literalNormalZero
  have hu : Continuous u := Bundle.Trivialization.continuous_zeroSection ℝ
  let Q₀ : Set X := u ⁻¹' e.source ∩ i ⁻¹' B
  have hQo : IsOpen Q₀ := (e.open_source.preimage hu).inter (hBo.preimage hi.isEmbedding.continuous)
  have hpQ : p ∈ Q₀ := ⟨he₀,hpB'⟩
  obtain ⟨K,hK,hpK,hKQ⟩ := exists_compact_subset hQo hpQ
  obtain ⟨r,hr,hDisk⟩ := normal_metricDisk_near_compact h G hi.isEmbedding hK e.open_source
    (fun _ hx => (hKQ hx).1)
  let S := range i
  let P : Set M := (i '' (interior K)ᶜ)ᶜ
  have hPo : IsOpen P := (hi.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl
  have hIP {x : X} (hx : i x ∈ P) : x ∈ interior K := by
    by_contra hNo
    exact hx ⟨x,hNo,rfl⟩
  have hpP : i p ∈ P := by
    rintro ⟨x,hx,he⟩
    apply hx
    rwa [hi.isEmbedding.injective he]
  have hSP : S ∩ P ⊆ i '' K := by
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    exact mem_image_of_mem i (interior_subset (hIP hx))
  obtain ⟨d,hd,_,hD⟩ := closed_subset_local_global_nearest G hi.isClosed_range hPo
    (hK.image hi.isEmbedding.continuous) hSP (mem_range_self p) hpP
  let a := min d (ENNReal.ofReal (Real.sqrt r))
  have ha : 0 < a := lt_min hd (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hr))
  let Y' : Set M := Y ∩ {y | originalPiecewiseEDist G (i p) y < a}
  have hY'o : IsOpen Y' := hYo.inter (isOpen_Iio.preimage
    ((originalPiecewiseEDist_continuous G).comp (continuous_const.prodMk continuous_id)))
  have hpY'' : i p ∈ Y' := by
    refine ⟨hpY',?_⟩
    change originalPiecewiseEDist G (i p) (i p) < a
    simpa only [originalPiecewiseEDist_self] using ha
  have hLift (y : M) (hy : y ∈ Y') (x : X)
      (hx : originalPiecewiseEDist G (i x) y = originalEDistanceTo G S y) :
      ∃ z : NB, z ∈ e.source ∧ z.proj = x ∧ e z = y ∧
        originalPiecewiseEDist G (i x) y = actualNormalMagnitude h G z ∧
        OriginalUniqueSmoothGeodesic G (i x) y := by
    have hMin (x' : X) : originalPiecewiseEDist G (i x) y ≤ originalPiecewiseEDist G (i x') y := by
      rw [hx]
      exact iInf_le (fun q : S => originalPiecewiseEDist G (q : M) y) ⟨i x',mem_range_self x'⟩
    have hpx := hMin p
    have hxI : x ∈ K := interior_subset (hIP ((hD y (hy.2.trans_le (min_le_left _ _))).2 (i x) hpx))
    have hAll : (i x,y) ∈ O := hBY ⟨(hKQ hxI).2,hy.1⟩
    obtain ⟨hxS,C,v,hv,hvδ,hEnd,_,hEval⟩ := hA (i x) y hAll
    obtain ⟨z,hz,hzL,hLen⟩ := actual_nearest_base_normal_lift h hxS C hv hvδ.le hEnd hMin
    let b := originalTangentSquare G (L z)
    have hb : 0 ≤ b := by
      change 0 ≤ (G.metric (L z).proj).bilinear (L z).snd (L z).snd
      by_cases he : (L z).snd = 0
      · simp [he]
      · exact ((G.metric (L z).proj).positive _ he).le
    have hLt : ENNReal.ofReal (Real.sqrt b) < ENNReal.ofReal (Real.sqrt r) :=
      hLen ▸ (hpx.trans_lt hy.2).trans_le (min_le_right _ _)
    have hRt := (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 hr)).1 hLt
    have hSq := (sq_lt_sq₀ (Real.sqrt_nonneg b) (Real.sqrt_nonneg r)).2 hRt
    rw [Real.sq_sqrt hb,Real.sq_sqrt hr.le] at hSq
    have hzS : z ∈ e.source := hDisk z (hz.symm ▸ hxI) hSq
    have hFz : f z = y := by
      change g.toFun (normalMetricToTangent h G z) = y
      rw [hzL]
      exact hEval
    have hzY : e z = y := (hEq hzS).symm.trans hFz
    obtain ⟨hSm,hMinC,hUnique⟩ := C.actual_normalized_minimizer hv hvδ
    have hx0 : (extChartAt IE (i p)).symm (extChartAt IE (i p) (i x)) = i x :=
      (extChartAt IE (i p)).left_inv hxS
    have hG : OriginalUniqueSmoothGeodesic G (i x) y :=
      Eq.mp (congrArg₂ (OriginalUniqueSmoothGeodesic G) hx0 hEnd) ⟨_,hSm,hMinC,hUnique⟩
    exact ⟨z,hzS,hz,hzY,hLen,hG⟩
  have hL : Continuous L := (normalMetricToTangent_smooth h G).continuous
  let D : Set NB := L ⁻¹' g.domain
  let U : Set NB := e.source ∩ e ⁻¹' Y' ∩ D
  have hU : IsOpen U :=
    (e.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_source hY'o).inter
      (g.domain_open.preimage hL)
  have hL0 : L z₀ = tangentZero (i p) := normalMetricToTangent_zero h G p
  have hf0 : f z₀ = i p := by
    change g.toFun (L z₀) = _
    rw [hL0,g.zero_identity _ hp]
  have hz₀ : z₀ ∈ U := by
    refine ⟨⟨he₀,?_⟩,?_⟩
    · change e z₀ ∈ Y'
      rw [←hEq he₀,hf0]
      exact hpY''
    · change L z₀ ∈ g.domain
      rw [hL0]
      exact g.includes_zero hp
  refine ⟨U,hU,hz₀,inter_subset_right,?_⟩
  intro z hz
  refine ⟨⟨e,hz.1.1,hEq⟩,?_⟩
  let y := e z
  have hy : y ∈ Y' := hz.1.2
  have hFz : f z = y := hEq hz.1.1
  have hIdent (x : X) (hx : originalPiecewiseEDist G (i x) y = originalEDistanceTo G S y) :
      x = z.proj := by
    obtain ⟨w,hw,hwx,hwY,_,_⟩ := hLift y hy x hx
    have hEqz : w = z := e.toPartialEquiv.injOn hw hz.1.1 hwY
    exact hwx.symm.trans (congrArg Bundle.TotalSpace.proj hEqz)
  obtain ⟨m,hm,hmy⟩ := (hD y (hy.2.trans_le (min_le_left _ _))).1
  obtain ⟨x,rfl⟩ := hm.1
  obtain ⟨w,hw,hwx,hwY,hwL,hwG⟩ := hLift y hy x hmy
  have hEqz : w = z := e.toPartialEquiv.injOn hw hz.1.1 hwY
  have hx : x = z.proj := hwx.symm.trans (congrArg Bundle.TotalSpace.proj hEqz)
  change (∀ x', originalPiecewiseEDist G (i x') (f z) = originalEDistanceTo G S (f z) ↔
      x' = z.proj) ∧ originalPiecewiseEDist G (i z.proj) (f z) = actualNormalMagnitude h G z ∧
      OriginalUniqueSmoothGeodesic G (i z.proj) (f z)
  rw [hFz]
  refine ⟨fun t => ⟨hIdent t,?_⟩,?_,?_⟩
  · intro ht
    exact (hx.trans ht.symm) ▸ hmy
  · rw [←hx,←hEqz]
    exact hwL
  · rw [←hx]
    exact hwG

#print axioms exists_thin_true_local_normal_chart
end CannasHarness.Smooth.Ch06RiemannianCoordinates
