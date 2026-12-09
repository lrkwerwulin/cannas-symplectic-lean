import CannasHarness.CodexAIGCChapter30NativeWeightedFiniteExcision

/-! Construct the simultaneous actual flat cutoff family in supplied
disjoint centered positive charts. The construction uses compact
closed-ball cores, not a postulated excision measure computation. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6800000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology BigOperators Interval
open Metric Set Filter MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision

variable {m : ℕ} {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Fintype ι]
  [ChartedSpace (ConePi m) M] [IsManifold 𝓘(ℝ,ConePi m) ∞ M]

def weightedExcisionChartCoord (p x : M) : Model (m+1) :=
  (blockCoordinatesEquiv m).symm (chartAt (ConePi m) p x)

omit [T2Space M] [CompactSpace M] in
theorem weightedExcisionChartCoord_smooth (p : M) :
    ContMDiffOn 𝓘(ℝ,ConePi m) 𝓘(ℝ,Model (m+1)) ∞ (weightedExcisionChartCoord (m := m) p)
      (chartAt (ConePi m) p).source :=
  (blockCoordinatesEquiv m).symm.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart

omit [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,ConePi m) ∞ M] in
theorem weightedExcision_small_closedBall {p : M} (V : TopologicalSpace.Opens M)
    (hp : p ∈ V) (hV : (V : Set M) ⊆ (chartAt (ConePi m) p).source)
    (h0 : weightedExcisionChartCoord (m := m) p p = 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ closedBall (0 : Model (m+1)) R,
      blockCoordinatesEquiv m z ∈ (chartAt (ConePi m) p).target ∧
        (chartAt (ConePi m) p).symm (blockCoordinatesEquiv m z) ∈ V := by
  let e := chartAt (ConePi m) p
  let L := blockCoordinatesEquiv m
  let T : Set (Model (m+1)) := L.symm '' (e '' (V : Set M))
  have hT : IsOpen T := L.symm.toHomeomorph.isOpenMap _ (e.isOpen_image_of_subset_source V.isOpen hV)
  have hT0 : 0 ∈ T := ⟨e p,⟨p,hp,rfl⟩,h0⟩
  obtain ⟨r,hr,hin⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds hT0)
  refine ⟨r/2,div_pos hr (by norm_num),?_⟩
  intro z hz
  have ht : z ∈ T := hin (by
    change dist z 0 < r
    have hh : dist z 0 ≤ r/2 := hz
    linarith)
  obtain ⟨y,⟨x,hx,hxy⟩,hy⟩ := ht
  have he : e x = L z := hxy.trans (L.symm_apply_eq.mp hy)
  exact ⟨he ▸ e.map_source (hV hx),by rw [← he,e.left_inv (hV hx)]; exact hx⟩

def weightedExcisionChartBump (p : M) (ε : ℝ) (x : M) : ℝ := by
  classical
  exact if x ∈ (chartAt (ConePi m) p).source then
    1 - flatWeightedShellCutoff ε (weightedExcisionChartCoord (m := m) p x) else 0

omit [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,ConePi m) ∞ M] in
theorem weightedExcisionChartBump_in (ε : ℝ) {p x : M}
    (hx : x ∈ (chartAt (ConePi m) p).source) :
    weightedExcisionChartBump (m := m) p ε x =
      1 - flatWeightedShellCutoff ε (weightedExcisionChartCoord (m := m) p x) := by
  classical
  exact if_pos hx

omit [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,ConePi m) ∞ M] in
theorem weightedExcisionChartBump_off (ε : ℝ) {p x : M}
    (hx : x ∉ (chartAt (ConePi m) p).source) :
    weightedExcisionChartBump (m := m) p ε x = 0 := by
  classical
  exact if_neg hx

omit [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,ConePi m) ∞ M] in
theorem weightedExcisionChartBump_zero_off_core (p : M) {ε : ℝ} (hε : 0 < ε)
    {x : M} (hx : x ∉ excisionChartCore (m := m) p ε) :
    weightedExcisionChartBump (m := m) p ε x = 0 := by
  let e := chartAt (ConePi m) p
  let L := blockCoordinatesEquiv m
  by_cases he : x ∈ e.source
  · have hnorm : 2*ε ≤ ‖weightedExcisionChartCoord (m := m) p x‖ := by
      by_contra! h
      exact hx ⟨e x,⟨L.symm (e x),by
        have hn : ‖L.symm (e x)‖ ≤ 2*ε := h.le
        simpa only [mem_closedBall,dist_zero_right] using hn,L.apply_symm_apply _⟩,e.left_inv he⟩
    rw [weightedExcisionChartBump_in ε he,flatWeightedShellCutoff_one hε _ hnorm,sub_self]
  · exact weightedExcisionChartBump_off ε he

omit [T2Space M] [CompactSpace M] in
theorem weightedExcisionChartBump_smooth (p : M) {ε : ℝ} (hε : 0 < ε)
    (hc : IsClosed (excisionChartCore (m := m) p ε))
    (hs : excisionChartCore (m := m) p ε ⊆ (chartAt (ConePi m) p).source) :
    ContMDiff 𝓘(ℝ,ConePi m) 𝓘(ℝ,ℝ) ∞ (weightedExcisionChartBump (m := m) p ε) := by
  intro x
  let e := chartAt (ConePi m) p
  by_cases hx : x ∈ e.source
  · have H := (contMDiffOn_const (c := (1:ℝ))).sub
      ((flatWeightedShellCutoff_smooth ε).contMDiff.comp_contMDiffOn
        (weightedExcisionChartCoord_smooth (m := m) p))
    exact ((H.congr fun _ hy => weightedExcisionChartBump_in ε hy) x hx).contMDiffAt
      (e.open_source.mem_nhds hx)
  · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.isOpen_compl.mem_nhds (show x ∈ (excisionChartCore (m := m) p ε)ᶜ from
      fun h => hx (hs h))] with y hy
    exact weightedExcisionChartBump_zero_off_core p hε hy

omit [CompactSpace M] in
/-- One simultaneous actual flat family for finite disjoint centered
charts. Where its varying support is excluded it is locally one. -/
theorem weightedExcisionCutoffData_exists
    (U : TopologicalSpace.Opens M) (p : ι → M) (V : ι → TopologicalSpace.Opens M)
    (hfixed : (U : Set M)ᶜ = range p) (hp : ∀ i, p i ∈ V i)
    (hV : ∀ i, (V i : Set M) ⊆ (chartAt (ConePi m) (p i)).source)
    (h0 : ∀ i, weightedExcisionChartCoord (m := m) (p i) (p i) = 0)
    (hdisj : Pairwise (fun i j => Disjoint (V i : Set M) (V j : Set M))) :
    Nonempty (WeightedExcisionCutoffData (m := m) U p V) := by
  classical
  choose R hR hsub using fun i =>
    weightedExcision_small_closedBall (V i) (hp i) (hV i) (h0 i)
  let Good (ε : ℝ) := 0 < ε ∧ ∀ i, 2*ε ≤ R i
  let K (ε : ℝ) (i : ι) := excisionChartCore (m := m) (p i) ε
  let B (ε : ℝ) (i : ι) := weightedExcisionChartBump (m := m) (p i) ε
  let F (ε : ℝ) (x : M) := 1 - ∑ i, B ε i x
  let χ (ε : ℝ) : M → ℝ := if Good ε then F ε else fun _ => 0
  have hGood : ∀ᶠ ε : ℝ in 𝓝[>] 0, Good ε := by
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
    refine hpos.and ?_
    rw [Filter.eventually_all]
    intro i
    have h := div_pos (hR i) (by norm_num : (0:ℝ)<2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with ε he
    change ε < R i / 2 at he
    linarith
  have hball {ε : ℝ} (he : Good ε) (i : ι) :
      blockCoordinatesEquiv m '' closedBall (0 : Model (m+1)) (2*ε) ⊆
          (chartAt (ConePi m) (p i)).target ∧ K ε i ⊆ V i := by
    have hs' := closedBall_subset_closedBall (he.2 i) (x := (0 : Model (m+1)))
    constructor
    · rintro _ ⟨z,hz,rfl⟩
      exact (hsub i z (hs' hz)).1
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact (hsub i z (hs' hz)).2
  have hclosed {ε : ℝ} (he : Good ε) (i : ι) : IsClosed (K ε i) := by
    let e := chartAt (ConePi m) (p i)
    let L := blockCoordinatesEquiv m
    exact (((isCompact_closedBall (0 : Model (m+1)) (2*ε)).image L.continuous).image_of_continuousOn
      (e.continuousOn_symm.mono (hball he i).1)).isClosed
  have hBzero {ε : ℝ} (he : Good ε) (i : ι) {x : M} (hx : x ∉ K ε i) : B ε i x = 0 :=
    weightedExcisionChartBump_zero_off_core (p i) he.1 hx
  have heq {ε : ℝ} (he : Good ε) (i : ι) (x : M) (hx : x ∈ V i) :
      χ ε x = flatWeightedShellCutoff ε (weightedExcisionChartCoord (m := m) (p i) x) := by
    change (if Good ε then F ε else fun _ => 0) x = _
    rw [if_pos he]
    unfold F
    rw [Finset.sum_eq_single i]
    · rw [show B ε i x = _ from weightedExcisionChartBump_in ε (hV i hx)]
      ring
    · intro j _ hji
      exact hBzero he j fun h => Set.disjoint_left.mp (hdisj hji) ((hball he j).2 h) hx
    · simp
  have hoff {ε : ℝ} (he : Good ε) (x : M) (hx : x ∉ ⋃ i, K ε i) : χ ε x = 1 := by
    change (if Good ε then F ε else fun _ => 0) x = _
    rw [if_pos he]
    have hz : (∑ i, B ε i x) = 0 := Finset.sum_eq_zero fun i _ =>
      hBzero he i (fun h => hx (mem_iUnion.mpr ⟨i,h⟩))
    simp [F,hz]
  refine ⟨⟨χ,?_,?_,?_,?_,?_⟩⟩
  · intro ε
    change ContMDiff _ _ _ (if Good ε then F ε else fun _ => 0)
    by_cases he : Good ε
    · rw [if_pos he]
      exact (contMDiff_const (c := (1:ℝ))).sub (contMDiff_finsetSum fun i _ =>
        weightedExcisionChartBump_smooth (p i) he.1 (hclosed he i) ((hball he i).2.trans (hV i)))
    · rw [if_neg he]
      exact contMDiff_const
  · intro ε x hx
    by_contra hxU
    have hxR : x ∈ range p := hfixed ▸ (show x ∈ (U : Set M)ᶜ from hxU)
    obtain ⟨i,rfl⟩ := hxR
    by_cases he : Good ε
    · let N := (V i : Set M) ∩ {q | ‖weightedExcisionChartCoord (m := m) (p i) q‖ < ε}
      have hopen : IsOpen N :=
        ((continuous_norm.comp_continuousOn (weightedExcisionChartCoord_smooth (m := m) (p i)).continuousOn).mono
          (hV i)).isOpen_inter_preimage (V i).isOpen isOpen_Iio
      have hpN : p i ∈ N := by
        refine ⟨hp i,?_⟩
        change ‖weightedExcisionChartCoord (m := m) (p i) (p i)‖ < ε
        rw [h0 i,norm_zero]
        exact he.1
      have hsupport : Function.support (χ ε) ⊆ Nᶜ := by
        intro y hy hyN
        exact hy ((heq he i y hyN.1).trans (flatWeightedShellCutoff_zero he.1 _ hyN.2.le))
      exact (closure_minimal hsupport hopen.isClosed_compl hx) hpN
    · have hz : χ ε = 0 := by
        change (if Good ε then F ε else fun _ => 0) = _
        rw [if_neg he]
        rfl
      simp [hz] at hx
  · intro ε x
    by_cases he : Good ε
    · by_cases hx : x ∈ ⋃ i, V i
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        rw [heq he i x hi]
        exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
      · have hx' : x ∉ ⋃ i, K ε i := fun h => by
          obtain ⟨i,hi⟩ := mem_iUnion.mp h
          exact hx (mem_iUnion.mpr ⟨i,(hball he i).2 hi⟩)
        rw [hoff he x hx']
        exact ⟨zero_le_one,le_rfl⟩
    · simp [χ,if_neg he]
  · intro x hx
    have hxp (i : ι) : x ≠ p i := by
      intro h
      have hs : p i ∈ (U : Set M)ᶜ := hfixed.symm ▸ mem_range_self i
      exact hs (show p i ∈ (U : Set M) from h ▸ hx)
    have hBsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, B ε i x = 0 := by
      rw [Filter.eventually_all]
      intro i
      let e := chartAt (ConePi m) (p i)
      by_cases hxe : x ∈ e.source
      · have hn : weightedExcisionChartCoord (m := m) (p i) x ≠ 0 := by
          intro h
          apply hxp i
          apply e.injOn hxe (mem_chart_source (ConePi m) (p i))
          exact (blockCoordinatesEquiv m).symm.injective (h.trans (h0 i).symm)
        have hlt := div_pos (norm_pos_iff.mpr hn) (by norm_num : (0:ℝ)<2)
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with ε hε hsmall
        change ε < ‖weightedExcisionChartCoord (m := m) (p i) x‖ / 2 at hsmall
        change weightedExcisionChartBump (m := m) (p i) ε x = 0
        rw [weightedExcisionChartBump_in ε hxe,flatWeightedShellCutoff_one (show 0 < ε from hε) _
          (by linarith),sub_self]
      · exact Eventually.of_forall fun ε => weightedExcisionChartBump_off ε hxe
    filter_upwards [hGood,hBsmall] with ε he hz
    change (if Good ε then F ε else fun _ => 0) x = _
    rw [if_pos he]
    have hsum : (∑ i, B ε i x) = 0 := Finset.sum_eq_zero fun i _ => hz i
    simp [F,hsum]
  · filter_upwards [hGood] with ε he
    refine ⟨hball he,heq he,?_⟩
    intro x hx
    have H : IsClosed (⋃ i, K ε i) := isClosed_iUnion_of_finite (hclosed he)
    filter_upwards [H.isOpen_compl.mem_nhds hx] with y hy
    exact hoff he y hy

/-- Finite excision on an actual compact oriented manifold under the
supplied disjoint centered charts and their literal model matches.
No cutoff, chart integral limit, or residue formula is supplied. -/
theorem nativeWeightedExcision_suppliedCenteredCharts
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin ((m*2+1)+1))) M)
    (U : TopologicalSpace.Opens M) (p : ι → M) (V : ι → TopologicalSpace.Opens M)
    (hfixed : (U : Set M)ᶜ = range p)
    (hp : ∀ i, p i ∈ V i)
    (hV : ∀ i, (V i : Set M) ⊆ (chartAt (ConePi m) (p i)).source)
    (h0 : ∀ i, weightedExcisionChartCoord (m := m) (p i) (p i) = 0)
    (hdisj : Pairwise (fun i j => Disjoint (V i : Set M) (V j : Set M)))
    (α : Form (ConePi m) M ((m*2+1)+1)) (hα : α.IsSmooth)
    (β : Form (ConePi m) U (m*2+1)) (hβ : β.IsSmooth)
    (hd : β.exteriorDerivative = Form.pullback (E := ConePi m) (Subtype.val : U → M) α)
    (w : ι → Fin (m+1) → ℤ) (hw : ∀ i j, w i j ≠ 0)
    (A : ∀ i, NativeEvenInvariantForms (blockAction (w i)))
    (hA : ∀ i, NativeEvenCartanEquations (blockAction (w i)) (m+1) (A i))
    (hmodel : ∀ i y, y ∈ (chartAt (ConePi m) (p i)).target →
      (chartAt (ConePi m) (p i)).symm y ∈ V i →
      Form.inChart (nativeOpenFormExtend U β) (p i) y =
        actualWeightedChartTensor (nativeOpenFormExtend (Moving (w i))
          (actualWeightedPrimitive (w i) (hw i) (A i))) y) :
    compactTopIntegral volume (Pi.basisFun ℝ (Fin ((m*2+1)+1))) α =
      ∑ i, ambientZeroCoeff (fun k => ((A i) k).val) *
        ((2*Real.pi)^(m+1) / ∏ j, (w i j : ℝ)) := by
  obtain ⟨P⟩ := weightedExcisionCutoffData_exists U p V hfixed hp hV h0 hdisj
  exact nativeWeightedExcision_suppliedCompatibleCharts ho U p V hfixed hV hdisj P α hα β hβ hd
    w hw A hA hmodel

end CannasHarness.Smooth.NativeCartanExcision
