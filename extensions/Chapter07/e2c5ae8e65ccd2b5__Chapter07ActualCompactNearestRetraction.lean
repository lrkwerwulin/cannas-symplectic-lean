import CannasHarness.Chapter07ActualStationaryLocalBranch
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Direct smooth retraction to an actual compact injective immersion into
a finite-dimensional Euclidean ambient space. Compactness forces every
nearest point into the local stationary uniqueness chart. This uses neither
a normal-bundle atlas nor a supplied tubular neighborhood. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Chapter07ActualCompactNearestRetraction
open Chapter07ActualNearestStationarity Chapter07ActualStationaryLocalBranch
variable {E F M : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)

def IsNearest (e : M→E) (q : E) (a : M) : Prop :=
  ∀ b,dist q (e a)≤dist q (e b)

variable [CompactSpace M] [Nonempty M]

theorem exists_actual_distance_minimum {e : M→E} (he : Continuous e) (q : E) :
    ∃ a,IsNearest e q a := by
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn
    (s := (univ : Set M)) univ_nonempty (continuous_const.dist he).continuousOn
  exact ⟨a,fun b=>ha (mem_univ b)⟩

def actualNearest (e : M→E) (he : Continuous e) (q : E) : M :=
  Classical.choose (exists_actual_distance_minimum he q)

theorem actualNearest_isNearest (e : M→E) (he : Continuous e) (q : E) :
    IsNearest e q (actualNearest e he q) :=
  Classical.choose_spec (exists_actual_distance_minimum he q)

theorem actualNearest_on_image {e : M→E} (he : Continuous e) (hinj : Injective e) (p : M) :
    actualNearest e he (e p)=p := by
  have h := actualNearest_isNearest e he (e p) p
  rw [dist_self] at h
  exact hinj ((dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm)

variable [InnerProductSpace ℝ E] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [CompactSpace M] [Nonempty M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Actual chart derivative at its own base is the identity in the native
atlas convention. Hence the coordinate representative is an immersion. -/
theorem actual_chart_immersion {e : M→E} (he : ContMDiff IF IE ∞ e)
    (p : M) (hImm : Injective (mfderiv IF IE e p)) :
    Injective (fderiv ℝ (e ∘ (chartAt F p).symm) (chartAt F p p)) := by
  let c := chartAt F p
  let y := c p
  have hp : p∈c.source := mem_chart_source F p
  have hy : y∈c.target := c.map_source hp
  have hi := (mdifferentiable_chart (I:=IF) p).mdifferentiableAt_symm hy
  have hd := he.mdifferentiableAt (x:=c.symm y) (by simp)
  have hb := mfderivWithin_range_extChartAt_symm (I:=IF) (x:=p)
  rw [show range (IF : F→F)=univ by simp,mfderivWithin_univ] at hb
  change mfderiv IF IF c.symm y=ContinuousLinearMap.id ℝ F at hb
  have h := mfderiv_comp y hd hi
  rw [mfderiv_eq_fderiv,hb,c.left_inv hp] at h
  change fderiv ℝ (e ∘ c.symm) y = (show F→L[ℝ]E from mfderiv IF IE e p).comp
    (ContinuousLinearMap.id ℝ F) at h
  have hEq := h.trans (ContinuousLinearMap.comp_id _)
  exact hEq.symm ▸ hImm

/-- At each original manifold point there is ONE ordinary ambient open
neighborhood on which every actual closest point is the same smooth
local branch. No uniform tubular radius or nearest-map regularity is
assumed. -/
theorem local_unique_smooth_actualNearest {e : M→E} (he : ContMDiff IF IE ∞ e)
    (hinj : Injective e) (p : M) (hImm : Injective (mfderiv IF IE e p)) :
    ∃ O : Set E, IsOpen O ∧ e p∈O ∧ ContMDiffOn IE IF ∞ (actualNearest e he.continuous) O ∧
      ∀ q∈O,∀ a,IsNearest e q a→a=actualNearest e he.continuous q := by
  let c := chartAt F p
  let x := c p
  let g : F→E := e ∘ c.symm
  have hp : p∈c.source := mem_chart_source F p
  have hx : x∈c.target := c.map_source hp
  have hg : ContDiffOn ℝ ∞ g c.target :=
    contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn (contMDiffOn_chart_symm (I:=IF) (x:=p)))
  have hgx : g x=e p := congrArg e (c.left_inv hp)
  obtain ⟨O₀,V,r,hO₀,heO₀,hV,hxV,hVD,hr,hrD,_,hBranch⟩ :=
    exists_actual_smooth_stationary_branch g c.target c.open_target hg x hx
      (actual_chart_immersion he p hImm)
  let P := c.source∩c⁻¹'V
  have hP : IsOpen P := c.continuousOn.isOpen_inter_preimage c.open_source hV
  have hpP : p∈P := ⟨hp,hxV⟩
  have hClosed : IsClosed (e '' Pᶜ) := (hP.isClosed_compl.isCompact.image he.continuous).isClosed
  have hOutside : e p∈(e '' Pᶜ)ᶜ := by
    rintro ⟨a,ha,hap⟩
    rw [hinj hap] at ha
    exact ha hpP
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
  have hEq : ∀ q∈O,∀ a,IsNearest e q a→a=c.symm (r q) := by
    intro q hq a ha
    have haP := hPnear q hq a ha
    let y := c a
    have hy : y∈V := haP.2
    have hay : c.symm y=a := c.left_inv haP.1
    have hgy : g y=e a := congrArg e hay
    have hMin : IsLocalMin (fun z=>‖g z-q‖^2) y := by
      apply Eventually.of_forall
      intro z
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      calc
        ‖g y-q‖=dist q (e a) := by rw [←dist_eq_norm,hgy,dist_comm]
        _≤dist q (g z) := ha (c.symm z)
        _=‖g z-q‖ := by rw [←dist_eq_norm,dist_comm]
    have hD : DifferentiableAt ℝ g y :=
      (hg.contDiffAt (c.open_target.mem_nhds (hVD hy))).differentiableAt (by simp)
    have hyEq := hBranch q hq.1 y hy (stationaryCovector_zero_of_localMin hD hMin)
    exact hay.symm.trans (congrArg c.symm hyEq)
  have hRC : ContMDiffOn IE IF ∞ (c.symm ∘ r) O :=
    (contMDiffOn_chart_symm (I:=IF) (x:=p)).comp
      (contMDiffOn_iff_contDiffOn.mpr (hr.mono inter_subset_left))
      (fun q hq=>hrD q hq.1)
  refine ⟨O,hO,hpO,hRC.congr (fun q hq=>hEq q hq _ (actualNearest_isNearest e he.continuous q)),?_⟩
  intro q hq a ha
  exact (hEq q hq a ha).trans ((hEq q hq _ (actualNearest_isNearest e he.continuous q)).symm)

/-- Actual smooth nearest-point retraction on a single ambient OPEN
neighborhood containing the entire embedded manifold. -/
theorem exists_actual_compact_nearest_retraction {e : M→E} (he : ContMDiff IF IE ∞ e)
    (hinj : Injective e) (hImm : ∀ p,Injective (mfderiv IF IE e p)) :
    ∃ W : Set E, IsOpen W ∧ range e⊆W ∧
      ContMDiffOn IE IF ∞ (actualNearest e he.continuous) W ∧
      (∀ p,actualNearest e he.continuous (e p)=p) ∧
      ∀ q∈W,∀ a,IsNearest e q a→a=actualNearest e he.continuous q := by
  choose O hO hpO hSmooth hUnique using fun p=>local_unique_smooth_actualNearest he hinj p (hImm p)
  refine ⟨⋃ p,O p,isOpen_iUnion hO,?_,?_,actualNearest_on_image he.continuous hinj,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact mem_iUnion.mpr ⟨p,hpO p⟩
  · intro q hq
    obtain ⟨p,hpq⟩ := mem_iUnion.mp hq
    exact ((hSmooth p).contMDiffAt ((hO p).mem_nhds hpq)).contMDiffWithinAt
  · intro q hq
    obtain ⟨p,hpq⟩ := mem_iUnion.mp hq
    exact hUnique p q hpq

#print axioms exists_actual_distance_minimum
#print axioms actualNearest_on_image
#print axioms actual_chart_immersion
#print axioms local_unique_smooth_actualNearest
#print axioms exists_actual_compact_nearest_retraction
end CannasHarness.Chapter07ActualCompactNearestRetraction
