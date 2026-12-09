import CannasHarness.Chapter04IntrinsicRestriction
import CannasHarness.Chapter04EndpointCollars

/-! # Genuine endpoint-supported variations of an arbitrary minimizer

An actual Riemannian action minimizer may cross many charts. Work
only in a genuine chart on a short endpoint collar and vary its
endpoint. The cutoff leaves the original curve untouched on a
nonconstant common germ at the seam. The global action is the sum
of the affected local action and the fixed remaining action. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
open CannasHarness.CannasSix.Ch19
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04RegularizedAction
open CannasHarness.Smooth.Ch04ChartKinetic
open CannasHarness.Smooth.Ch04LocalEndpointVariation
open CannasHarness.Smooth.Ch04IntrinsicRestriction
open CannasHarness.Smooth.Ch04EndpointCollars
open CannasHarness.Variation.Ch19
open CannasHarness.Variation.Ch19CornerRounding

namespace CannasHarness.Smooth.Ch04CollarTrial

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)
local notation "J" => Icc (0 : ℝ) 1

/-- Local smooth families that have a common reference germ glue as
actual smooth nearby competitors. The negative half-action derivative
is the sum of the two genuine constituent derivatives. -/
theorem splice_negativeAction_hasDerivAt (g : SmoothRiemannianMetric E M)
    (f k : ℝ → ℝ → M) (ref : ℝ → M) {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hRef : ContMDiffWithinAt IReal IBase ∞ ref (Icc a b) c)
    (hF : ∀ᶠ s : ℝ in 𝓝 0, ContMDiffOn IReal IBase ∞ (f s) (Icc a c))
    (hK : ∀ᶠ s : ℝ in 𝓝 0, ContMDiffOn IReal IBase ∞ (k s) (Icc c b))
    (hN : ∀ s : ℝ, f s =ᶠ[𝓝 c] ref ∧ k s =ᶠ[𝓝 c] ref)
    {dF dK : ℝ}
    (hdF : HasDerivAt (fun s ↦ -intervalAction g.metric (f s) a c / 2) dF 0)
    (hdK : HasDerivAt (fun s ↦ -intervalAction g.metric (k s) c b / 2) dK 0) :
    (∀ᶠ s : ℝ in 𝓝 0, ContMDiffOn IReal IBase ∞ (splice c (f s) (k s)) (Icc a b)) ∧
      HasDerivAt (fun s ↦ -intervalAction g.metric (splice c (f s) (k s)) a b / 2) (dF + dK) 0 := by
  have hNear (s : ℝ) : splice c (f s) (k s) =ᶠ[𝓝 c] ref := by
    filter_upwards [(hN s).1,(hN s).2] with t hf hk
    by_cases ht : t ≤ c
    · exact (if_pos ht).trans hf
    · exact (if_neg ht).trans hk
  have hSmooth : ∀ᶠ s : ℝ in 𝓝 0, ContMDiffOn IReal IBase ∞ (splice c (f s) (k s)) (Icc a b) := by
    filter_upwards [hF,hK] with s hf hk
    exact splice_contMDiffOn_of_reference_germ (f s) (k s) ref hac hcb hf hk hRef (hNear s)
  have hIntegral :
      (fun s ↦ -intervalAction g.metric (splice c (f s) (k s)) a b / 2) =ᶠ[𝓝 (0 : ℝ)]
      (fun s ↦ -intervalAction g.metric (f s) a c / 2 + -intervalAction g.metric (k s) c b / 2) := by
    filter_upwards [hSmooth] with s hs
    have hJoin := (hN s).1.eq_of_nhds.trans (hN s).2.eq_of_nhds.symm
    have hI := splice_manifoldAction (kineticDensity g.metric) (kineticDensity_continuous g)
      (f s) (k s) hac hcb hJoin hs
    simp only [kinetic_manifoldAction] at hI
    change -intervalAction g.metric (splice c (f s) (k s)) a b / 2 =
      -intervalAction g.metric (f s) a c / 2 + -intervalAction g.metric (k s) c b / 2
    rw [hI]
    ring
  exact ⟨hSmooth,(hdF.add hdK).congr_of_eventuallyEq hIntegral⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem actionMinimizer_of_eqOn (g : RiemannianMetric E M) {gamma delta : ℝ → M}
    {a b : ℝ} (hab : a ≤ b) (hEq : EqOn delta gamma (Icc a b))
    (hMin : Ch04HW2.IsActionMinimizer g gamma a b) :
    Ch04HW2.IsActionMinimizer g delta a b := by
  rintro eta ⟨hs,h0,h1⟩
  have hc := manifoldAction_eqOn (kineticDensity g) hab hEq
  simp only [kinetic_manifoldAction] at hc
  rw [hc]
  exact hMin eta ⟨hs,h0.trans (hEq ⟨le_rfl,hab⟩),h1.trans (hEq ⟨hab,le_rfl⟩)⟩

/-- Variation on the initial chart only, with all other trajectory
data unchanged. The derivatives are against the genuine chart momentum. -/
theorem initialChartTrial (g : SmoothRiemannianMetric E M) (gamma : ℝ → M)
    (hGamma : ContMDiffOn IReal IBase ∞ gamma J)
    (hLen : riemannianLength g gamma = riemannianDistance g (gamma 0) (gamma 1))
    (hSpeed : ∀ t ∈ Ioo (0 : ℝ) 1, intervalSpeed g.metric gamma 0 1 t = riemannianLength g gamma)
    (p : M) (u : E) {b : ℝ} (h0b : 0 < b) (hb1 : b < 1)
    (hMap : MapsTo gamma (Icc 0 b) (chartAt E p).source) :
    let e := chartAt E p
    let z := e ∘ gamma
    let path (s : ℝ) := splice b (e.symm ∘ vary z (fun t ↦ fade 0 b t • u) s) gamma
    (∀ᶠ s : ℝ in 𝓝 0, ContMDiffOn IReal IBase ∞ (path s) J) ∧
    (∀ s : ℝ, path s 0 = e.symm (z 0 + s • u) ∧ path s 1 = gamma 1) ∧
    EqOn (path 0) gamma J ∧
    HasDerivAt (fun s ↦ -intervalAction g.metric (path s) 0 1 / 2)
      (chartMomentum g p (z 0) (derivWithin z (Icc 0 b) 0) u) 0 := by
  intro e z path
  let c : ℝ → E := fun t ↦ fade 0 b t • u
  let trial (s : ℝ) := e.symm ∘ vary z c s
  have hb : b ∈ J := ⟨h0b.le,hb1.le⟩
  have hRes : ContMDiffOn IReal IBase ∞ gamma (Icc 0 b) :=
    hGamma.mono (Icc_subset_Icc le_rfl hb1.le)
  have hZ : ContDiffOn ℝ ∞ z (Icc 0 b) :=
    ((show ContMDiffOn IBase IBase ∞ e e.source from contMDiffOn_chart).comp hRes hMap).contDiffOn
  have hZMap : MapsTo z (Icc 0 b) e.target := fun _ ht ↦ e.map_source (hMap ht)
  have hC : ContDiffOn ℝ ∞ c (Icc 0 b) := ((fade_smooth 0 b).smul contDiff_const).contDiffOn
  have hBase : EqOn (e.symm ∘ z) gamma (Icc 0 b) := fun _ ht ↦ e.left_inv (hMap ht)
  have hMin := distanceRealizer_restrict_actionMinimizer g gamma hGamma hLen hSpeed
    le_rfl h0b hb1.le
  have hLocalMin := actionMinimizer_of_eqOn g.metric h0b.le hBase hMin
  have hL := minimizing_nativeNegativeAction_hasDerivAt_chartEndpoints g p z c
    h0b hZ hC hZMap hLocalMin
  have hc0 : c 0 = u := by simp only [c,fade_at_left,one_smul]
  have hcb : c b = 0 := by
    simp only [c,fade_zero_of_midpoint_le h0b (by linarith : (0 + b) / 2 ≤ b),zero_smul]
  rw [hc0,hcb,ContinuousLinearMap.map_zero,sub_zero] at hL
  have hNear : ∀ᶠ s : ℝ in 𝓝 0, ContMDiffOn IReal IBase ∞ (trial s) (Icc 0 b) := by
    filter_upwards [vary_mapsTo_eventually e.open_target hZ.continuousOn hC.continuousOn hZMap]
      with s hs
    have hInv : ContMDiffOn IBase IBase ∞ e.symm e.target := contMDiffOn_chart_symm
    exact hInv.comp (hZ.add (contDiffOn_const.smul hC)).contMDiffOn hs
  have hGerm (s : ℝ) : trial s =ᶠ[𝓝 b] gamma := by
    have hAt : ContinuousAt gamma b :=
      (hGamma b hb).continuousWithinAt.continuousAt (Icc_mem_nhds h0b hb1)
    filter_upwards [hAt.preimage_mem_nhds (e.open_source.mem_nhds (hMap ⟨h0b.le,le_rfl⟩)),
      lt_mem_nhds (show (0 + b) / 2 < b by linarith)] with t ht ht'
    change e.symm (z t + s • c t) = gamma t
    have hc : c t = 0 := by simp only [c,fade_zero_of_midpoint_le h0b ht'.le,zero_smul]
    rw [hc,smul_zero,add_zero]
    exact e.left_inv ht
  have hJoint := splice_negativeAction_hasDerivAt g trial (fun _ ↦ gamma) gamma
    h0b.le hb1.le (hGamma b hb) hNear (Filter.Eventually.of_forall fun _ ↦ hGamma.mono
      (Icc_subset_Icc h0b.le le_rfl))
    (fun s ↦ ⟨hGerm s,Filter.EventuallyEq.rfl⟩) hL
    (hasDerivAt_const (0 : ℝ) (-intervalAction g.metric gamma b 1 / 2))
  refine ⟨hJoint.1,?_,?_,?_⟩
  · intro s
    constructor
    · change splice b (trial s) gamma 0 = _
      rw [splice,if_pos h0b.le]
      simp only [trial,Function.comp_apply,vary,hc0]
    · exact if_neg hb1.not_ge
  · intro t ht
    by_cases htb : t ≤ b
    · change splice b (trial 0) gamma t = _
      rw [splice,if_pos htb]
      simpa only [trial,Function.comp_apply,vary,zero_smul,add_zero] using hBase ⟨ht.1,htb⟩
    · exact if_neg htb
  · simpa only [add_zero] using hJoint.2

/-- The mirrored variation, restricted to the terminal chart, with
the terminal momentum entering with the negative sign. -/
theorem terminalChartTrial (g : SmoothRiemannianMetric E M) (gamma : ℝ → M)
    (hGamma : ContMDiffOn IReal IBase ∞ gamma J)
    (hLen : riemannianLength g gamma = riemannianDistance g (gamma 0) (gamma 1))
    (hSpeed : ∀ t ∈ Ioo (0 : ℝ) 1, intervalSpeed g.metric gamma 0 1 t = riemannianLength g gamma)
    (p : M) (u : E) {a : ℝ} (h0a : 0 < a) (ha1 : a < 1)
    (hMap : MapsTo gamma (Icc a 1) (chartAt E p).source) :
    let e := chartAt E p
    let z := e ∘ gamma
    let path (s : ℝ) := splice a gamma (e.symm ∘ vary z (fun t ↦ rise a 1 t • u) s)
    (∀ᶠ s : ℝ in 𝓝 0, ContMDiffOn IReal IBase ∞ (path s) J) ∧
    (∀ s : ℝ, path s 0 = gamma 0 ∧ path s 1 = e.symm (z 1 + s • u)) ∧
    EqOn (path 0) gamma J ∧
    HasDerivAt (fun s ↦ -intervalAction g.metric (path s) 0 1 / 2)
      (-chartMomentum g p (z 1) (derivWithin z (Icc a 1) 1) u) 0 := by
  intro e z path
  let c : ℝ → E := fun t ↦ rise a 1 t • u
  let trial (s : ℝ) := e.symm ∘ vary z c s
  have ha : a ∈ J := ⟨h0a.le,ha1.le⟩
  have hRes : ContMDiffOn IReal IBase ∞ gamma (Icc a 1) :=
    hGamma.mono (Icc_subset_Icc h0a.le le_rfl)
  have hZ : ContDiffOn ℝ ∞ z (Icc a 1) :=
    ((show ContMDiffOn IBase IBase ∞ e e.source from contMDiffOn_chart).comp hRes hMap).contDiffOn
  have hZMap : MapsTo z (Icc a 1) e.target := fun _ ht ↦ e.map_source (hMap ht)
  have hC : ContDiffOn ℝ ∞ c (Icc a 1) := ((rise_smooth a 1).smul contDiff_const).contDiffOn
  have hBase : EqOn (e.symm ∘ z) gamma (Icc a 1) := fun _ ht ↦ e.left_inv (hMap ht)
  have hMin := distanceRealizer_restrict_actionMinimizer g gamma hGamma hLen hSpeed
    h0a.le ha1 le_rfl
  have hLocalMin := actionMinimizer_of_eqOn g.metric ha1.le hBase hMin
  have hR := minimizing_nativeNegativeAction_hasDerivAt_chartEndpoints g p z c
    ha1 hZ hC hZMap hLocalMin
  have hc1 : c 1 = u := by simp only [c,rise_at_right,one_smul]
  have hca : c a = 0 := by
    simp only [c,rise_zero_of_le_midpoint ha1 (by linarith : a ≤ (a + 1) / 2),zero_smul]
  rw [hca,hc1,ContinuousLinearMap.map_zero,zero_sub] at hR
  have hNear : ∀ᶠ s : ℝ in 𝓝 0, ContMDiffOn IReal IBase ∞ (trial s) (Icc a 1) := by
    filter_upwards [vary_mapsTo_eventually e.open_target hZ.continuousOn hC.continuousOn hZMap]
      with s hs
    have hInv : ContMDiffOn IBase IBase ∞ e.symm e.target := contMDiffOn_chart_symm
    exact hInv.comp (hZ.add (contDiffOn_const.smul hC)).contMDiffOn hs
  have hGerm (s : ℝ) : trial s =ᶠ[𝓝 a] gamma := by
    have hAt : ContinuousAt gamma a :=
      (hGamma a ha).continuousWithinAt.continuousAt (Icc_mem_nhds h0a ha1)
    filter_upwards [hAt.preimage_mem_nhds (e.open_source.mem_nhds (hMap ⟨le_rfl,ha1.le⟩)),
      gt_mem_nhds (show a < (a + 1) / 2 by linarith)] with t ht ht'
    change e.symm (z t + s • c t) = gamma t
    have hc : c t = 0 := by simp only [c,rise_zero_of_le_midpoint ha1 ht'.le,zero_smul]
    rw [hc,smul_zero,add_zero]
    exact e.left_inv ht
  have hJoint := splice_negativeAction_hasDerivAt g (fun _ ↦ gamma) trial gamma
    h0a.le ha1.le (hGamma a ha)
    (Filter.Eventually.of_forall fun _ ↦ hGamma.mono (Icc_subset_Icc le_rfl ha1.le)) hNear
    (fun s ↦ ⟨Filter.EventuallyEq.rfl,hGerm s⟩)
    (hasDerivAt_const (0 : ℝ) (-intervalAction g.metric gamma 0 a / 2)) hR
  refine ⟨hJoint.1,?_,?_,?_⟩
  · intro s
    constructor
    · exact if_pos h0a.le
    · change splice a gamma (trial s) 1 = _
      rw [splice,if_neg ha1.not_ge]
      simp only [trial,Function.comp_apply,vary,hc1]
  · intro t ht
    by_cases hta : t ≤ a
    · exact if_pos hta
    · change splice a gamma (trial 0) t = _
      rw [splice,if_neg hta]
      simpa only [trial,Function.comp_apply,vary,zero_smul,add_zero] using hBase ⟨le_of_not_ge hta,ht.2⟩
  · simpa only [zero_add] using hJoint.2

end CannasHarness.Smooth.Ch04CollarTrial
