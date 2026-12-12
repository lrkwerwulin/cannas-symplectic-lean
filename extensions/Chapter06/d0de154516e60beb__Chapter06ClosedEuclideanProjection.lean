import CannasHarness.Chapter07ActualCompactNearestRetraction
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Genuine nearest points near a noncompact closed embedded manifold.
Properness of the Euclidean ambient space supplies a minimizer, and
closed embedding, not compactness of the base, isolates its chart.
The local uniqueness of the native stationary branch applies to all
short normal pairs in that same chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold RealInnerProductSpace
namespace CannasHarness.Ch06ClosedEuclideanProjection
open Chapter07ActualNearestStationarity Chapter07ActualStationaryLocalBranch
  Chapter07ActualCompactNearestRetraction
variable {E F M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)

omit [TopologicalSpace M] in
theorem closed_image_actual_distance_minimum [FiniteDimensional ℝ E]
    {e : M → E} (hC : IsClosed (range e)) (p : M) (q : E) :
    ∃ x,IsNearest e q x := by
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := hC.exists_infDist_eq_dist ⟨e p,mem_range_self p⟩ q
  exact ⟨x,fun y => hx ▸ Metric.infDist_le_dist_of_mem (mem_range_self y)⟩

def closedImageNearest [FiniteDimensional ℝ E] {e : M → E} (hC : IsClosed (range e))
    (p : M) (q : E) : M :=
  Classical.choose (closed_image_actual_distance_minimum hC p q)

omit [TopologicalSpace M] in
theorem closedImageNearest_isNearest [FiniteDimensional ℝ E] {e : M → E}
    (hC : IsClosed (range e)) (p : M) (q : E) :
    IsNearest e q (closedImageNearest hC p q) :=
  Classical.choose_spec (closed_image_actual_distance_minimum hC p q)

omit [InnerProductSpace ℝ E] [TopologicalSpace M] in
theorem genuine_nearest_on_image {e : M → E} (he : Injective e) (p x : M)
    (hn : IsNearest e (e p) x) : x=p := by
  have h := hn p
  rw [dist_self] at h
  exact he ((dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm)

variable [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def IsActualNormal (e : M → E) (p : M) (v : E) : Prop :=
  ∀ u : F, inner ℝ v ((mfderiv IF IE e p) u) = 0

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem chart_stationary_iff_actual_normal {e : M → E} (he : ContMDiff IF IE ∞ e)
    (c : M) {a : M} (ha : a ∈ (chartAt F c).source) (q : E) :
    stationaryCovector (e ∘ (chartAt F c).symm) (q,chartAt F c a) = 0 ↔
      IsActualNormal (F:=F) e a (q-e a) := by
  let C := chartAt F c
  let y := C a
  let g := e ∘ C.symm
  let L : F→L[ℝ]E := mfderiv IF IE e a
  let D : F→L[ℝ]F := mfderiv IF IF C.symm y
  have hy : y∈C.target := C.map_source ha
  have hai : C.symm y=a := C.left_inv ha
  have hD : Surjective D := (mdifferentiable_chart (I:=IF) c).symm.mfderiv_surjective hy
  have hdiff := mfderiv_comp y (he.mdifferentiableAt (x:=C.symm y) (by simp))
    ((mdifferentiable_chart (I:=IF) c).mdifferentiableAt_symm hy)
  rw [mfderiv_eq_fderiv,hai] at hdiff
  have hCoord : fderiv ℝ g y = L.comp D := hdiff
  have heval : g y=e a := congrArg e hai
  change stationaryCovector g (q,y)=0 ↔ _
  constructor
  · intro h u
    obtain ⟨w,rfl⟩ := hD u
    have hv := congrArg (fun T : F→L[ℝ]ℝ => T w) h
    change inner ℝ (g y - q) ((fderiv ℝ g y) w) = 0 at hv
    rw [hCoord,heval,ContinuousLinearMap.comp_apply] at hv
    change inner ℝ (q-e a) (L (D w)) = 0
    rw [show q-e a=-(e a-q) by abel,inner_neg_left]
    rw [hv,neg_zero]
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    change inner ℝ (g y - q) ((fderiv ℝ g y) w) = 0
    rw [hCoord,heval, show e a-q=-(q-e a) by abel,inner_neg_left]
    change -inner ℝ (q-e a) (L (D w))=0
    have hh : inner ℝ (q-e a) (L (D w))=0 := h (D w)
    exact neg_eq_zero.mpr hh

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem actual_nearest_is_orthogonal {e : M → E} (he : ContMDiff IF IE ∞ e)
    {q : E} {a : M} (hn : IsNearest e q a) : IsActualNormal (F:=F) e a (q - e a) := by
  let c := chartAt F a
  let y := c a
  let g : F→E := e ∘ c.symm
  have ha : a∈c.source := mem_chart_source _ _
  have hy : y∈c.target := c.map_source ha
  have hgy : g y=e a := congrArg e (c.left_inv ha)
  have hg : ContDiffOn ℝ ∞ g c.target :=
    contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn (contMDiffOn_chart_symm (I:=IF) (x:=a)))
  have hMin : IsLocalMin (fun z=>‖g z-q‖^2) y := by
    apply Eventually.of_forall
    intro z
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc
      ‖g y-q‖=dist q (e a) := by rw [←dist_eq_norm,hgy,dist_comm]
      _≤dist q (g z) := hn (c.symm z)
      _=‖g z-q‖ := by rw [←dist_eq_norm,dist_comm]
  exact (chart_stationary_iff_actual_normal he a ha q).mp
    (stationaryCovector_zero_of_localMin ((hg.contDiffAt (c.open_target.mem_nhds hy)).differentiableAt (by simp)) hMin)

/-- True local neighborhoods at each base point for both the unique
ambient minimizer and the uniqueness of all normal candidates with
base in the same base patch. -/
theorem closedImmersion_local_true_normal_projection
    {e : M→E} (he : ContMDiff IF IE ∞ e) (hEmb : IsClosedEmbedding e)
    (p : M) (hImm : Injective (mfderiv IF IE e p)) :
    ∃ O : Set E, ∃ P : Set M,
      IsOpen O ∧ e p∈O ∧ IsOpen P ∧ p∈P ∧
      ContMDiffOn IE IF ∞ (closedImageNearest hEmb.isClosed_range p) O ∧
      (∀ q∈O,∀ a,IsNearest e q a→a=closedImageNearest hEmb.isClosed_range p q) ∧
      (∀ q∈O,∀ a∈P,IsActualNormal (F:=F) e a (q-e a)→a=closedImageNearest hEmb.isClosed_range p q) := by
  let c := chartAt F p
  let x := c p
  let g : F→E := e ∘ c.symm
  let π := closedImageNearest hEmb.isClosed_range p
  have hp : p∈c.source := mem_chart_source F p
  have hx : x∈c.target := c.map_source hp
  have hg : ContDiffOn ℝ ∞ g c.target :=
    contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn (contMDiffOn_chart_symm (I:=IF) (x:=p)))
  have hgx : g x = e p := congrArg e (c.left_inv hp)
  obtain ⟨O₀,V,r,hO₀,heO₀,hV,hxV,hVD,hr,hrD,_,hBranch⟩ :=
    exists_actual_smooth_stationary_branch g c.target c.open_target hg x hx
      (actual_chart_immersion he p hImm)
  let P := c.source∩c⁻¹'V
  have hP : IsOpen P := c.continuousOn.isOpen_inter_preimage c.open_source hV
  have hpP : p∈P := ⟨hp,hxV⟩
  have hClosed : IsClosed (e '' Pᶜ) := hEmb.isClosedMap _ hP.isClosed_compl
  have hOutside : e p∈(e '' Pᶜ)ᶜ := by
    rintro ⟨a,ha,hap⟩
    exact ha (hEmb.injective hap ▸ hpP)
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hClosed.isOpen_compl (e p) hOutside
  let O := O₀∩Metric.ball (e p) (δ/2)
  have hO : IsOpen O := hO₀.inter Metric.isOpen_ball
  have hpO : e p∈O := ⟨hgx ▸ heO₀,Metric.mem_ball_self (half_pos hδ)⟩
  have hPnear : ∀ q∈O,∀ a,IsNearest e q a→a∈P := by
    intro q hq a ha
    by_contra hno
    have hdist : dist (e a) (e p)<δ := calc
      dist (e a) (e p) ≤ dist (e a) q+dist q (e p) := dist_triangle _ _ _
      _ ≤ dist q (e p)+dist q (e p) := by rw [dist_comm (e a) q]; exact add_le_add (ha p) le_rfl
      _ < δ := by have hd : dist q (e p)<δ/2 := hq.2; linarith
    exact hBall (show e a∈Metric.ball (e p) δ from hdist) ⟨a,hno,rfl⟩
  have hLocal : ∀ q∈O,∀ a∈P,IsActualNormal (F:=F) e a (q-e a)→a=c.symm (r q) := by
    intro q hq a ha hd
    have hs := (chart_stationary_iff_actual_normal he p ha.1 q).mpr hd
    exact (c.left_inv ha.1).symm.trans (congrArg c.symm (hBranch q hq.1 (c a) ha.2 hs))
  have hEq : ∀ q∈O,∀ a,IsNearest e q a→a=c.symm (r q) :=
    fun q hq a ha => hLocal q hq a (hPnear q hq a ha) (actual_nearest_is_orthogonal he ha)
  have hπ (q : E) (hq : q∈O) : π q=c.symm (r q) :=
    hEq q hq _ (closedImageNearest_isNearest hEmb.isClosed_range p q)
  have hRC : ContMDiffOn IE IF ∞ (c.symm ∘ r) O :=
    (contMDiffOn_chart_symm (I:=IF) (x:=p)).comp
      (contMDiffOn_iff_contDiffOn.mpr (hr.mono inter_subset_left))
      (fun q hq=>hrD q hq.1)
  refine ⟨O,P,hO,hpO,hP,hpP,hRC.congr (fun q hq => hπ q hq),?_,?_⟩
  · intro q hq a ha
    exact (hEq q hq a ha).trans ((hπ q hq).symm)
  · intro q hq a ha hn
    exact (hLocal q hq a ha hn).trans ((hπ q hq).symm)

#print axioms closed_image_actual_distance_minimum
#print axioms chart_stationary_iff_actual_normal
#print axioms actual_nearest_is_orthogonal
#print axioms closedImmersion_local_true_normal_projection
end CannasHarness.Ch06ClosedEuclideanProjection
