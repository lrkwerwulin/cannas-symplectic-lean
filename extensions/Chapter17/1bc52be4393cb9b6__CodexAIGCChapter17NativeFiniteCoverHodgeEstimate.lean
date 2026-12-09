import CannasHarness.CodexAIGCChapter17NativeChartDensityTransfer

/-! The compact, oriented four-manifold estimate from the native local
Caccioppoli inequalities. All global masses are the original partition-independent
compact Hodge pairing. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Set Module MeasureTheory ContinuousAlternatingMap Function
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch17NativeFiniteCover

open Ch17HodgeStar Ch17HodgeCovector Ch17HodgeOverlap Ch17VariableHodgeStar
  Ch17HodgePositivity Ch17TopFormChartIntegral Ch17TopFormPartition
  Ch17CompactTopIntegral Ch17TopIntegralPositivity Ch17NativeChartDensity
  Ch17IntegratedAdjoint Ch17FlatTwoGaffney Ch17ManifoldHodgeLaplacian Ch30CartanPrincipal

local notation "B₄" => Basis (Fin 4) ℝ K
local notation "λ₄" => (volume : Measure K)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M]

/-- An actual smooth cutoff supported inside a chart, equal to one on
a prescribed compact region of its source, with values in the unit interval. -/
theorem exists_compactChart_cutoff (p : M) {H : Set M} (hH : IsCompact H)
    (hsub : H ⊆ (chartAt K p).source) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ f ∧
      tsupport f ⊆ (chartAt K p).source ∧ EqOn f 1 H ∧ ∀ x, f x ∈ Icc 0 1 := by
  obtain ⟨U,hU,hHU,hUs⟩ := normal_exists_closure_subset hH.isClosed (chartAt K p).open_source hsub
  obtain ⟨f,hf0,hf1,hfI⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ,K) hU.isClosed_compl hH.isClosed
      (disjoint_left.2 (fun x hx hxH ↦ hx (hHU hxH))) (n := ⊤)
  refine ⟨f,f.contMDiff,?_,hf1,hfI⟩
  apply (closure_mono ?_).trans hUs
  intro x hx
  by_contra hxU
  exact hx (hf0 hxU)

/-- A smooth weight taking values in the unit interval can only decrease
the intrinsic integral of a smooth top form with nonnegative chart coefficients. -/
theorem compactTopIntegral_weight_le (b : B₄) (ho : PositiveAtlas b M)
    (T : Form K M 4) (hT : T.IsSmooth)
    (hn : ∀ p y, y ∈ (chartAt K p).target → 0 ≤ topFormCoefficient b T p y)
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,ℝ) ∞ f) (hfi : ∀ x, f x ∈ Icc 0 1) :
    compactTopIntegral λ₄ b (weightForm f T) ≤ compactTopIntegral λ₄ b T := by
  obtain ⟨s,P,hP⟩ := exists_nonneg_finiteChartCutoffs (E := K) (M := M)
  rw [compactTopIntegral_eq_partition λ₄ b ho _ (weightForm_isSmooth f hf T hT) P,
      compactTopIntegral_eq_partition λ₄ b ho T hT P]
  unfold finiteTopIntegral
  apply Finset.sum_le_sum
  intro i _
  let p := P.center i
  apply setIntegral_mono_on
    (weighted_fullChart_integrable λ₄ b _ (weightForm_isSmooth f hf T hT) p _
      (P.smooth i) (P.compact i) (P.subordinate i))
    (weighted_fullChart_integrable λ₄ b T hT p _ (P.smooth i) (P.compact i) (P.subordinate i))
    (chartAt K p).open_target.measurableSet
  intro y hy
  rw [topFormCoefficient_weight,topFormCoefficient_weight,topFormCoefficient_weight]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hn p y hy) (hfi _).2) (hP i _)

/-- Local compact chart mass never exceeds the actual global integral
of a nonnegative smooth top form. -/
theorem topFormChartIntegral_le_compact (b : B₄) (ho : PositiveAtlas b M)
    (T : Form K M 4) (hT : T.IsSmooth)
    (hn : ∀ p y, y ∈ (chartAt K p).target → 0 ≤ topFormCoefficient b T p y)
    (p : M) {S : Set K} (hS : IsCompact S) (hs : S ⊆ (chartAt K p).target) :
    topFormChartIntegral λ₄ b T p S ≤ compactTopIntegral λ₄ b T := by
  let e := chartAt K p
  let H := e.symm '' S
  have hH : IsCompact H := hS.image_of_continuousOn (e.continuousOn_symm.mono hs)
  have hHs : H ⊆ e.source := by
    rintro x ⟨y,hy,rfl⟩
    exact e.map_target (hs hy)
  obtain ⟨f,hf,hfsub,hfone,hfI⟩ := exists_compactChart_cutoff p hH hHs
  have hfc : IsCompact (tsupport f) := isClosed_closure.isCompact
  let W := weightForm f T
  have hWs : W.IsSmooth := weightForm_isSmooth f hf T hT
  have hΩ : ∀ x ∉ tsupport f, W x = 0 := by
    intro x hx
    change f x • T x = 0
    have hfx : f x = 0 := notMem_support.1 (fun h ↦ hx (subset_tsupport f h))
    simp [hfx]
  have hWpos : 0 ≤ᵐ[λ₄.restrict e.target] topFormCoefficient b W p := by
    apply (ae_restrict_iff' e.open_target.measurableSet).mpr
    filter_upwards with y hy
    change 0 ≤ topFormCoefficient b (weightForm f T) p y
    rw [topFormCoefficient_weight]
    exact mul_nonneg (hfI _).1 (hn p y hy)
  have hlocal : topFormChartIntegral λ₄ b T p S = topFormChartIntegral λ₄ b W p S := by
    unfold topFormChartIntegral
    apply setIntegral_congr_fun hS.measurableSet
    intro y hy
    change _ = topFormCoefficient b (weightForm f T) p y
    rw [topFormCoefficient_weight, hfone ⟨y,hy,rfl⟩]
    simp
  calc
    topFormChartIntegral λ₄ b T p S = topFormChartIntegral λ₄ b W p S := hlocal
    _ ≤ topFormChartIntegral λ₄ b W p e.target :=
      setIntegral_mono_set (weighted_fullChart_integrable λ₄ b T hT p f hf hfc hfsub)
        hWpos (Filter.Eventually.of_forall hs)
    _ = compactTopIntegral λ₄ b W :=
      (compactTopIntegral_eq_singleChart λ₄ b ho W hWs p hfc hfsub hΩ).symm
    _ ≤ compactTopIntegral λ₄ b T := compactTopIntegral_weight_le b ho T hT hn f hf hfI

/-- The global Hodge self-mass is literally the native compact top integral
of the original form A wedge star A, not a coordinate norm surrogate. -/
def nativeCompactTwoHodgeMass (b : B₄) (g : RiemannianMetric K M) (A : Form K M 2) : ℝ :=
  compactHodgePairing λ₄ b (rfl : 2+2=4) g A A

omit [T2Space M] [CompactSpace M] in
private theorem nativeHodgeTop_isSmooth (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    (A : Form K M 2) (hA : A.IsSmooth) : (nativeTwoHodgeTopForm b g A).IsSmooth := by
  unfold nativeTwoHodgeTopForm
  exact formWedgeTo_isSmooth b (rfl : 2+2=4) A _ hA
    (manifoldHodgeStar_isSmooth b ho (rfl : 2+2=4) g hg A hA)

omit [T2Space M] [CompactSpace M] in
private theorem nativeHodgeTop_coeff_nonneg (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (A : Form K M 2)
    (p : M) (y : K) (hy : y ∈ (chartAt K p).target) :
    0 ≤ topFormCoefficient b (nativeTwoHodgeTopForm b g A) p y :=
  (topFormCoefficient_hodgePairing_self b ho (rfl : 2+2=4) g A p hy).1

theorem nativeTwoHodgeChartMass_le_compact (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    (A : Form K M 2) (hA : A.IsSmooth) (p : M)
    {S : Set K} (hS : IsCompact S) (hs : S ⊆ (chartAt K p).target) :
    nativeTwoHodgeChartMass b g A p S ≤ nativeCompactTwoHodgeMass b g A :=
  topFormChartIntegral_le_compact b ho _ (nativeHodgeTop_isSmooth b ho g hg A hA)
    (nativeHodgeTop_coeff_nonneg b ho g A) p hS hs


/-- Cover by the inverse images of actual chart domains in coordinate space.
The target-containment hypotheses ensure these inverse-chart regions are
genuine open sets, not values of an extended partial inverse. -/
def nativeChartRegion (p : M) (S : Set K) : Set M := (chartAt K p).symm '' S

omit [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M] in
theorem nativeChartRegion_open (p : M) {S : Set K}
    (hS : IsOpen S) (hs : S ⊆ (chartAt K p).target) :
    IsOpen (nativeChartRegion p S) :=
  (chartAt K p).symm.isOpen_image_of_subset_source hS hs

omit [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M] in
theorem nativeChartRegion_subset_source (p : M) {S : Set K}
    (hs : S ⊆ (chartAt K p).target) :
    nativeChartRegion p S ⊆ (chartAt K p).source := by
  rintro x ⟨y,hy,rfl⟩
  exact (chartAt K p).map_target (hs hy)

omit [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M] in
theorem chartAt_image_nativeChartRegion (p : M) {S : Set K}
    (hs : S ⊆ (chartAt K p).target) :
    chartAt K p '' nativeChartRegion p S = S := by
  ext y
  constructor
  · rintro ⟨x,⟨z,hz,rfl⟩,rfl⟩
    simpa only [(chartAt K p).right_inv (hs hz)] using hz
  · intro hy
    exact ⟨(chartAt K p).symm y, ⟨y,hy,rfl⟩, (chartAt K p).right_inv (hs hy)⟩

/-- A finite genuine chart cover dominates the global compact integral of a
nonnegative top form by the sum of its ordinary chart integrals. The smooth
partition is constructed subordinate to exactly the claimed regions. -/
theorem compactTopIntegral_le_sum_chartIntegrals (b : B₄) (ho : PositiveAtlas b M)
    (T : Form K M 4) (hT : T.IsSmooth)
    (hn : ∀ p y, y ∈ (chartAt K p).target → 0 ≤ topFormCoefficient b T p y)
    {ι : Type*} [Fintype ι] (p : ι → M) (S : ι → Set K)
    (hS : ∀ i, IsOpen (S i)) (hSt : ∀ i, S i ⊆ (chartAt K (p i)).target)
    (hCover : (Set.univ : Set M) ⊆ ⋃ i, nativeChartRegion (p i) (S i))
    (hInteg : ∀ i, IntegrableOn (topFormCoefficient b T (p i)) (S i) λ₄) :
    compactTopIntegral λ₄ b T ≤ ∑ i, topFormChartIntegral λ₄ b T (p i) (S i) := by
  classical
  let U (i : ι) := nativeChartRegion (p i) (S i)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,K) isClosed_univ U
    (fun i ↦ nativeChartRegion_open (p i) (hS i) (hSt i)) hCover
  let P : FiniteChartCutoffs ι K M :=
    { center := p
      weight := fun i ↦ ρ i
      smooth := fun i ↦ (ρ i).contMDiff
      compact := fun _ ↦ isClosed_closure.isCompact
      subordinate := fun i ↦ (hρ i).trans (nativeChartRegion_subset_source (p i) (hSt i))
      total := fun x ↦ by rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ x) }
  rw [compactTopIntegral_eq_partition λ₄ b ho T hT P]
  unfold finiteTopIntegral
  apply Finset.sum_le_sum
  intro i _
  let e := chartAt K (p i)
  let W := weightForm (ρ i) T
  change topFormChartIntegral λ₄ b W (p i) e.target ≤ topFormChartIntegral λ₄ b T (p i) (S i)
  have hrestrict : topFormChartIntegral λ₄ b W (p i) e.target =
      topFormChartIntegral λ₄ b W (p i) (S i) := by
    unfold topFormChartIntegral
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet (hSt i)
    intro y hy
    have hx : e.symm y ∉ U i := by
      intro H
      have hh : y ∈ e '' U i := ⟨e.symm y,H,e.right_inv hy.1⟩
      rw [show e '' U i = S i from chartAt_image_nativeChartRegion (p i) (hSt i)] at hh
      exact hy.2 hh
    have h0 : ρ i (e.symm y) = 0 := notMem_support.1
      (fun h ↦ hx (hρ i (subset_tsupport (ρ i) h)))
    change topFormCoefficient b (weightForm (ρ i) T) (p i) y = 0
    rw [topFormCoefficient_weight,h0,zero_mul]
  rw [hrestrict]
  apply setIntegral_mono_on
    ((weighted_fullChart_integrable λ₄ b T hT (p i) (ρ i)
      (P.smooth i) (P.compact i) (P.subordinate i)).mono_set (hSt i))
    (hInteg i) (hS i).measurableSet
  intro y hy
  change topFormCoefficient b (weightForm (ρ i) T) (p i) y ≤ topFormCoefficient b T (p i) y
  rw [topFormCoefficient_weight]
  exact mul_le_of_le_one_left (hn _ _ (hSt i hy)) (ρ.le_one i _)

private theorem ball_subset_larger_closedBall (x : K) {r R : ℝ} (hr : r ≤ R) :
    Metric.ball x r ⊆ Metric.closedBall x R := by
  intro y hy
  exact Metric.mem_closedBall.2 ((Metric.mem_ball.1 hy).le.trans hr)

/-- A patch carries the actual nested coordinate balls, the true frozen
inner product at its center and the local integrated harmonic estimate. -/
structure NativeHodgePatch (b : B₄) (g : RiemannianMetric K M) (p : M) where
  frame : B₄
  oriented : frame.orientation = b.orientation
  frozen : (metricInChart g p (chartAt K p p)).bilinear = frame.toDual
  r : ℝ
  R : ℝ
  rpos : 0 < r
  rltR : r < R
  outer_subset : Metric.closedBall (chartAt K p p) R ⊆ (chartAt K p).target
  L : ℝ
  Lnn : 0 ≤ L
  jet : ∀ A : Form K M 2, A.IsSmooth → A.exteriorDerivative = 0 →
    manifoldMetricCodifferential b (k := 1) (by decide) g A = 0 →
    (∫ y in Metric.ball (chartAt K p p) r, nativeManifoldChartTwoJetEnergy frame A p y ∂λ₄) ≤
      L * nativeTwoHodgeChartMass b g A p (Metric.closedBall (chartAt K p p) R)

namespace NativeHodgePatch
variable {b : B₄} {g : RiemannianMetric K M} {p : M}

def core (P : NativeHodgePatch b g p) : Set K := Metric.ball (chartAt K p p) (P.r/2)

def inner (P : NativeHodgePatch b g p) : Set K := Metric.ball (chartAt K p p) P.r
def outer (P : NativeHodgePatch b g p) : Set K := Metric.closedBall (chartAt K p p) P.R

omit [T2Space M] [CompactSpace M] in
theorem inner_subset_outer (P : NativeHodgePatch b g p) : P.inner ⊆ P.outer :=
  ball_subset_larger_closedBall _ P.rltR.le

omit [T2Space M] [CompactSpace M] in
theorem inner_subset (P : NativeHodgePatch b g p) : P.inner ⊆ (chartAt K p).target :=
  P.inner_subset_outer.trans P.outer_subset

omit [T2Space M] [CompactSpace M] in
theorem outer_compact (P : NativeHodgePatch b g p) : IsCompact P.outer :=
  isCompact_closedBall _ _

omit [T2Space M] [CompactSpace M] in
theorem outer_nonempty (P : NativeHodgePatch b g p) : P.outer.Nonempty :=
  ⟨_, Metric.mem_closedBall_self (P.rpos.trans P.rltR).le⟩

omit [T2Space M] [CompactSpace M] in
theorem center_mem_inner (P : NativeHodgePatch b g p) :
    p ∈ nativeChartRegion p P.inner :=
  ⟨_,Metric.mem_ball_self P.rpos,(chartAt K p).left_inv (mem_chart_source K p)⟩

omit [T2Space M] [CompactSpace M] in
theorem region_open (P : NativeHodgePatch b g p) : IsOpen (nativeChartRegion p P.inner) :=
  nativeChartRegion_open p Metric.isOpen_ball P.inner_subset

omit [T2Space M] [CompactSpace M] in
theorem core_subset_inner (P : NativeHodgePatch b g p) : P.core ⊆ P.inner := by
  intro y hy
  exact Metric.mem_ball.2 ((Metric.mem_ball.1 hy).trans (by linarith [P.rpos]))

omit [T2Space M] [CompactSpace M] in
theorem core_subset (P : NativeHodgePatch b g p) : P.core ⊆ (chartAt K p).target :=
  P.core_subset_inner.trans P.inner_subset

omit [T2Space M] [CompactSpace M] in
theorem center_mem_core (P : NativeHodgePatch b g p) :
    p ∈ nativeChartRegion p P.core :=
  ⟨_,Metric.mem_ball_self (by linarith [P.rpos]),(chartAt K p).left_inv (mem_chart_source K p)⟩

omit [T2Space M] [CompactSpace M] in
theorem core_region_open (P : NativeHodgePatch b g p) : IsOpen (nativeChartRegion p P.core) :=
  nativeChartRegion_open p Metric.isOpen_ball P.core_subset

omit [T2Space M] [CompactSpace M] in
/-- A genuine coordinate cutoff equal to one throughout the covering core,
with compact support strictly inside the ball where the derivative estimate
is valid. -/
theorem exists_core_bump (P : NativeHodgePatch b g p) :
    ∃ φ : ContDiffBump (chartAt K p p),
      tsupport (φ : K → ℝ) ⊆ P.inner ∧ EqOn (φ : K → ℝ) 1 P.core := by
  let φ : ContDiffBump (chartAt K p p) :=
    { rIn := P.r / 2
      rOut := 3 * P.r / 4
      rIn_pos := by linarith [P.rpos]
      rIn_lt_rOut := by linarith [P.rpos] }
  refine ⟨φ,?_,?_⟩
  · rw [φ.tsupport_eq]
    intro y hy
    apply Metric.mem_ball.2
    have h := Metric.mem_closedBall.1 hy
    change dist y (chartAt K p p) ≤ 3 * P.r / 4 at h
    exact h.trans_lt (by linarith [P.rpos])
  · intro y hy
    exact φ.one_of_mem_closedBall (Metric.mem_closedBall.2 (Metric.mem_ball.1 hy).le)

end NativeHodgePatch

omit [T2Space M] in
/-- Actual finite cover by the strictly smaller cores of Caccioppoli charts. -/
theorem exists_nativeHodgeFiniteCover (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) :
    ∃ t : Finset M, ∃ P : (i : ↥t) → NativeHodgePatch b g i.val,
      (Set.univ : Set M) ⊆ ⋃ i, nativeChartRegion i.val (P i).core := by
  classical
  have hex (p : M) : Nonempty (NativeHodgePatch b g p) := by
    obtain ⟨c,hc,hcf,r,hr,R,hR,hsub,_,L,hL,hE⟩ :=
      nativeTwoHodgeInteriorEstimate_compactChart b ho g hg p
    exact ⟨⟨c,hc,hcf,r,R,hr,hR,hsub,L,hL,hE⟩⟩
  let P (p : M) := Classical.choice (hex p)
  let U (p : M) := nativeChartRegion p (P p).core
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U (fun p ↦ (P p).core_region_open)
    (fun p _ ↦ mem_iUnion.2 ⟨p,(P p).center_mem_core⟩)
  refine ⟨t,fun i ↦ P i.val,?_⟩
  intro x hx
  obtain ⟨p,hp⟩ := mem_iUnion.1 (ht hx)
  obtain ⟨hp,hxp⟩ := mem_iUnion.1 hp
  exact mem_iUnion.2 ⟨⟨p,hp⟩,hxp⟩


/-- Coordinate (L^2) mass on a genuine coordinate region. The component norm
is the actual finite-dimensional continuous alternating-map norm. -/
def nativeChartTwoL2Mass (A : Form K M 2) (p : M) (S : Set K) : ℝ :=
  ∫ y in S, ‖Form.inChart A p y‖^2 ∂λ₄

omit [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M] in
private theorem nativeChartTwoL2Mass_nonneg (A : Form K M 2) (p : M)
    {S : Set K} (hS : MeasurableSet S) : 0 ≤ nativeChartTwoL2Mass A p S :=
  setIntegral_nonneg hS (fun _ _ ↦ sq_nonneg _)

omit [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M] in
private theorem nativeChartTwoL2Mass_mono (A : Form K M 2) (hA : A.IsSmooth) (p : M)
    {S T : Set K} (hS : S ⊆ T) (hT : IsCompact T) (hTt : T ⊆ (chartAt K p).target) :
    nativeChartTwoL2Mass A p S ≤ nativeChartTwoL2Mass A p T := by
  have hi : IntegrableOn (fun y ↦ ‖Form.inChart A p y‖^2) T λ₄ :=
    (((hA p).continuousOn.mono hTt).norm.pow 2).integrableOn_compact hT
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))
    (Filter.Eventually.of_forall hS)

theorem nativeCompactTwoHodgeMass_nonneg (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    (A : Form K M 2) (hA : A.IsSmooth) : 0 ≤ nativeCompactTwoHodgeMass b g A :=
  compactHodgePairing_self_nonneg λ₄ b ho (rfl : 2+2=4) g hg A hA

theorem nativeCompactTwoHodgeMass_pos (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    (A : Form K M 2) (hA : A.IsSmooth) (h0 : A ≠ 0) :
    0 < nativeCompactTwoHodgeMass b g A :=
  compactHodgePairing_self_pos λ₄ b ho (rfl : 2+2=4) g hg A hA h0

/-- Any genuine finite core cover controls the global intrinsic Hodge
mass from above by its sum of core-chart masses, with multiplicity
allowed. -/
theorem nativeCompactTwoHodgeMass_le_sum_core (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    {ι : Type*} [Fintype ι] (p : ι → M) (P : (i : ι) → NativeHodgePatch b g (p i))
    (hc : (Set.univ : Set M) ⊆ ⋃ i, nativeChartRegion (p i) (P i).core)
    (A : Form K M 2) (hA : A.IsSmooth) :
    nativeCompactTwoHodgeMass b g A ≤ ∑ i, nativeTwoHodgeChartMass b g A (p i) (P i).core := by
  apply compactTopIntegral_le_sum_chartIntegrals b ho _ (nativeHodgeTop_isSmooth b ho g hg A hA)
    (nativeHodgeTop_coeff_nonneg b ho g A) p (fun i ↦ (P i).core)
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ (P i).core_subset) hc
  intro i
  exact (topFormChartIntegrable_compact λ₄ b _ (nativeHodgeTop_isSmooth b ho g hg A hA)
    (p i) (P i).outer (P i).outer_compact (P i).outer_subset).mono_set ((P i).core_subset_inner.trans (P i).inner_subset_outer)

omit [T2Space M] [CompactSpace M] in
/-- Actual core-chart Hodge masses are uniformly comparable from above
to ordinary (L^2) mass on those same core balls. -/
theorem NativeHodgePatch.core_hodgeMass_le (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    (p : M) (P : NativeHodgePatch b g p) :
    ∃ C > 0, ∀ A : Form K M 2, A.IsSmooth →
      nativeTwoHodgeChartMass b g A p P.core ≤ C * nativeChartTwoL2Mass A p P.core := by
  obtain ⟨_,_,C,hC,h⟩ := nativeChartTwoHodgeQuadratic_bounds_compact b ho g hg p
    P.outer_compact P.outer_nonempty P.outer_subset
  refine ⟨C,hC,?_⟩
  intro A hA
  let T := nativeTwoHodgeTopForm b g A
  have hTs : T.IsSmooth := nativeHodgeTop_isSmooth b ho g hg A hA
  have hIn : IntegrableOn (fun y ↦ ‖Form.inChart A p y‖^2) P.core λ₄ :=
    (((hA p).continuousOn.mono P.outer_subset).norm.pow 2).integrableOn_compact
      (μ := λ₄) P.outer_compact |>.mono_set (P.core_subset_inner.trans P.inner_subset_outer)
  change (∫ y in P.core, topFormCoefficient b T p y ∂λ₄) ≤
    C * (∫ y in P.core, ‖Form.inChart A p y‖^2 ∂λ₄)
  rw [← integral_const_mul]
  apply setIntegral_mono_on
    ((topFormChartIntegrable_compact λ₄ b T hTs p
      P.outer P.outer_compact P.outer_subset).mono_set (P.core_subset_inner.trans P.inner_subset_outer))
    (hIn.const_mul C) Metric.isOpen_ball.measurableSet
  intro y hy
  change topFormCoefficient b (nativeTwoHodgeTopForm b g A) p y ≤ _
  rw [nativeTwoHodgeTopForm,nativeTwoHodge_chartCoefficient b ho g A p (P.core_subset hy)]
  exact (h y ((P.core_subset_inner.trans P.inner_subset_outer) hy) (Form.inChart A p y)).2

/-- On one actual patch, the inner coordinate (L^2) term and its
frozen-frame square-summed first-jet term are bounded by the global Hodge
self-mass. The (L^2) term alone requires only smoothness. -/
theorem NativeHodgePatch.inner_sobolev_le (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g)
    (p : M) (P : NativeHodgePatch b g p) :
    ∃ C ≥ 0, ∀ A : Form K M 2, A.IsSmooth → A.exteriorDerivative = 0 →
      manifoldMetricCodifferential b (k := 1) (by decide) g A = 0 →
      nativeChartTwoL2Mass A p P.inner +
        (∫ y in P.inner, nativeManifoldChartTwoJetEnergy P.frame A p y ∂λ₄) ≤
        C * nativeCompactTwoHodgeMass b g A := by
  obtain ⟨a,ha,_,_,hMass⟩ :=
    nativeTwoHodgeChartIntegral_compare_compact b ho g hg p
      P.outer_compact P.outer_nonempty P.outer_subset
  refine ⟨a⁻¹ + P.L, add_nonneg (inv_nonneg.mpr ha.le) P.Lnn,?_⟩
  intro A hA hd hδ
  have hmg := nativeTwoHodgeChartMass_le_compact b ho g hg A hA p P.outer_compact P.outer_subset
  have hm : nativeChartTwoL2Mass A p P.outer ≤ a⁻¹ * nativeCompactTwoHodgeMass b g A := by
    have h₂ : a * nativeChartTwoL2Mass A p P.outer ≤ nativeCompactTwoHodgeMass b g A :=
      (hMass A hA).1.trans hmg
    calc
      _ = a⁻¹ * (a * nativeChartTwoL2Mass A p P.outer) := by
        rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr ha.le)
  have hinner : nativeChartTwoL2Mass A p P.inner ≤ a⁻¹ * nativeCompactTwoHodgeMass b g A :=
    (nativeChartTwoL2Mass_mono A hA p P.inner_subset_outer P.outer_compact P.outer_subset).trans hm
  have hjet : (∫ y in P.inner, nativeManifoldChartTwoJetEnergy P.frame A p y ∂λ₄) ≤
      P.L * nativeCompactTwoHodgeMass b g A :=
    (P.jet A hA hd hδ).trans (mul_le_mul_of_nonneg_left hmg P.Lnn)
  rw [add_mul]
  exact add_le_add hinner hjet

/-- Finite-cover (H^1)-type estimate for true harmonic two-forms on an
actual compact oriented four-manifold. The two comparisons use the same
genuine finite cover: inner (L^2) masses dominate the global Hodge mass,
and inner (L^2) plus first-jet mass is controlled by it for harmonic forms.
No abstract Sobolev completion or compact embedding is used. -/
theorem nativeHarmonicTwo_finiteCover_estimate (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) :
    ∃ t : Finset M, ∃ P : (i : ↥t) → NativeHodgePatch b g i.val, ∃ B > 0, ∃ C ≥ 0,
      (Set.univ : Set M) ⊆ (⋃ i, nativeChartRegion i.val (P i).core) ∧
      (∀ A : Form K M 2, A.IsSmooth →
        nativeCompactTwoHodgeMass b g A ≤
          B * (∑ i, nativeChartTwoL2Mass A i.val (P i).core)) ∧
      (∀ A : Form K M 2, A.IsSmooth → A.exteriorDerivative = 0 →
        manifoldMetricCodifferential b (k := 1) (by decide) g A = 0 →
        (∑ i, (nativeChartTwoL2Mass A i.val (P i).inner +
          (∫ y in (P i).inner, nativeManifoldChartTwoJetEnergy (P i).frame A i.val y ∂λ₄))) ≤
          C * nativeCompactTwoHodgeMass b g A) := by
  classical
  obtain ⟨t,P,hc⟩ := exists_nativeHodgeFiniteCover b ho g hg
  have hloc (i : ↥t) := (P i).core_hodgeMass_le b ho g hg i.val
  choose D hDp hD using hloc
  have hsob (i : ↥t) := (P i).inner_sobolev_le b ho g hg i.val
  choose E hEp hE using hsob
  let B : ℝ := 1 + ∑ i, D i
  let C : ℝ := ∑ i, E i
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg (fun i _ ↦ (hDp i).le))
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ ↦ hEp i)
  refine ⟨t,P,B,hB,C,hC,hc,?_,?_⟩
  · intro A hA
    calc
      _ ≤ ∑ i, nativeTwoHodgeChartMass b g A i.val (P i).core :=
        nativeCompactTwoHodgeMass_le_sum_core b ho g hg Subtype.val P hc A hA
      _ ≤ ∑ i, B * nativeChartTwoL2Mass A i.val (P i).core := by
        apply Finset.sum_le_sum
        intro i hi
        have hDsum : D i ≤ ∑ j, D j :=
          Finset.single_le_sum (fun j _ ↦ (hDp j).le) hi
        have hDB : D i ≤ B := hDsum.trans (le_add_of_nonneg_left zero_le_one)
        exact (hD i A hA).trans (mul_le_mul_of_nonneg_right hDB
          (nativeChartTwoL2Mass_nonneg A i.val Metric.isOpen_ball.measurableSet))
      _ = _ := (Finset.mul_sum _ _ _).symm
  · intro A hA hd hδ
    calc
      _ ≤ ∑ i, E i * nativeCompactTwoHodgeMass b g A :=
        Finset.sum_le_sum (fun i _ ↦ hE i A hA hd hδ)
      _ = _ := (Finset.sum_mul _ _ _).symm


open Ch17CoordinateWedge
local notation "Alt₂" => NativeAlt K 2
local notation "J₂" => (K →L[ℝ] Alt₂)

/-- The 24 entries of a continuous linear two-form jet in a frozen basis. -/
def nativeTwoJetEvaluation (c : B₄) : J₂ →ₗ[ℝ] (Fin 4 → Fin 6 → ℝ) where
  toFun D i j := D (c i) (basisTuple c (Ch17HodgeFrameFour.pairEnum j))
  map_add' D E := by
    ext i j
    simp
  map_smul' r D := by
    ext i j
    simp

/-- The frame evaluation records all entries of the actual continuous
linear derivative, not only a potentially degenerate symbol seminorm. -/
theorem nativeTwoJetEvaluation_injective (c : B₄) :
    Function.Injective (nativeTwoJetEvaluation c) := by
  intro D E h
  have hc (i : Fin 4) : D (c i) = E (c i) := by
    rw [← sum_basisCovector_eval c (D (c i)), ← sum_basisCovector_eval c (E (c i))]
    apply Finset.sum_congr rfl
    intro I _
    obtain ⟨j,rfl⟩ := Ch17HodgeFrameFour.pairEnum.surjective I
    exact congrArg (fun x : ℝ ↦ x • basisCovector c (Ch17HodgeFrameFour.pairEnum j))
      (congrFun (congrFun h i) j)
  ext v w
  have e : D v = E v := by
    rw [← c.sum_repr v]
    simp only [_root_.map_sum,map_smul,hc]
  exact congrArg (fun A : Alt₂ ↦ A w) e

/-- One genuine operator norm of the derivative is uniformly controlled
by the finite frozen-frame sum of squares, for every two-form jet. -/
theorem nativeTwoJetOperatorNormSq_le (c : B₄) : ∃ W > 0, ∀ D : J₂,
    ‖D‖^2 ≤ W * ∑ i : Fin 4, ∑ j : Fin 6, (nativeTwoJetEvaluation c D i j)^2 := by
  let F := nativeTwoJetEvaluation c
  have hin : Function.Injective F := nativeTwoJetEvaluation_injective c
  letI : FiniteDimensional ℝ J₂ := FiniteDimensional.of_injective F hin
  have e : Function.Injective F ↔ ∃ a : NNReal, 0 < a ∧ AntilipschitzWith a F :=
    LinearMap.injective_iff_antilipschitz (𝕜 := ℝ) (E := J₂) (F := (Fin 4 → Fin 6 → ℝ)) F
  obtain ⟨a,ha,han⟩ := e.mp hin
  refine ⟨(a : ℝ)^2,sq_pos_of_pos (by exact_mod_cast ha),?_⟩
  intro D
  let S : ℝ := ∑ i : Fin 4, ∑ j : Fin 6, (F D i j)^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have hd : ‖D‖ ≤ (a : ℝ) * ‖F D‖ := by
    exact ZeroHomClass.bound_of_antilipschitz F han D
  have hf : ‖F D‖ ≤ Real.sqrt S := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro j
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hS,Real.norm_eq_abs,sq_abs]
    exact (Finset.single_le_sum (fun l _ ↦ sq_nonneg (F D i l)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg (fun l _ ↦ sq_nonneg (F D k l)))
        (Finset.mem_univ i))
  have hds : ‖D‖ ≤ (a : ℝ) * Real.sqrt S :=
    hd.trans (mul_le_mul_of_nonneg_left hf a.coe_nonneg)
  calc
    ‖D‖^2 ≤ ((a : ℝ) * Real.sqrt S)^2 :=
      (sq_le_sq₀ (norm_nonneg D) (mul_nonneg a.coe_nonneg (Real.sqrt_nonneg _))).mpr hds
    _ = (a : ℝ)^2 * S := by rw [mul_pow,Real.sq_sqrt hS]

omit [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M] in
/-- The coordinate-chart first-derivative operator norm is controlled by
the same jet energy appearing in native Caccioppoli. -/
theorem nativeChartDerivativeOperatorNormSq_le (c : B₄) : ∃ W > 0,
    ∀ (A : Form K M 2) (p : M) (y : K),
      ‖fderiv ℝ (Form.inChart A p) y‖^2 ≤
        W * nativeManifoldChartTwoJetEnergy c A p y := by
  obtain ⟨W,hW,h⟩ := nativeTwoJetOperatorNormSq_le c
  exact ⟨W,hW,fun A p y ↦ h (fderiv ℝ (Form.inChart A p) y)⟩


private def nativeTwoJetEntryCLM (c : B₄) (i : Fin 4) (j : Fin 6) : J₂ →L[ℝ] ℝ :=
  let v := basisTuple c (Ch17HodgeFrameFour.pairEnum j)
  let ev : Alt₂ →L[ℝ] ℝ :=
    (show Alt₂ →ₗ[ℝ] ℝ from
      { toFun := fun z ↦ z v
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }).mkContinuous (∏ l, ‖v l‖)
          (fun z ↦ (z.le_opNorm v).trans_eq (mul_comm _ _))
  ev.comp (ContinuousLinearMap.apply ℝ Alt₂ (c i))

private def nativeTwoJetSq (c : B₄) (D : J₂) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 6, (nativeTwoJetEvaluation c D i j)^2

private theorem nativeTwoJetSq_continuous (c : B₄) : Continuous (nativeTwoJetSq c) := by
  change Continuous (fun D : J₂ ↦ ∑ i : Fin 4, ∑ j : Fin 6, (nativeTwoJetEvaluation c D i j)^2)
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (nativeTwoJetEntryCLM c i j).continuous.pow 2

set_option maxHeartbeats 660000 in
set_option maxSynthPendingDepth 7 in
omit [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M] in
/-- On compact chart subsets the actual derivative square and the frozen
jet sum are continuous, hence genuinely integrable. -/
theorem nativeChartDerivative_compactIntegrable (c : B₄)
    (A : Form K M 2) (hA : A.IsSmooth) (p : M)
    {S : Set K} (hS : IsCompact S) (hSt : S ⊆ (chartAt K p).target) :
    IntegrableOn (fun y ↦ ‖fderiv ℝ (Form.inChart A p) y‖^2) S λ₄ ∧
      IntegrableOn (nativeManifoldChartTwoJetEnergy c A p) S λ₄ := by
  let e := chartAt K p
  let D : K → J₂ := fderiv ℝ (Form.inChart A p)
  have hOne : 1 ≤ (∞ : ℕ∞ω) :=
    WithTop.coe_le_coe.2 (show (1 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)
  have hDt : ContinuousOn D e.target :=
    (hA p).continuousOn_fderiv_of_isOpen e.open_target hOne
  have hD : ContinuousOn D S := hDt.mono hSt
  have hN0 : Continuous (fun L : J₂ ↦ ‖L‖) := continuous_norm
  have hNfun : Continuous (fun L : J₂ ↦ ‖L‖^2) := hN0.pow 2
  have hN : ContinuousOn (fun y ↦ ‖D y‖^2) S := hNfun.comp_continuousOn hD
  have hB : ContinuousOn (fun y ↦ nativeTwoJetSq c (D y)) S :=
    (nativeTwoJetSq_continuous c).comp_continuousOn hD
  have hS1 := hN.integrableOn_compact (μ := λ₄) hS
  have hS2 := hB.integrableOn_compact (μ := λ₄) hS
  exact ⟨hS1,hS2⟩

omit [T2Space M] [CompactSpace M] in
/-- The ordinary first derivative operator-norm square integrates on
each inner ball and is uniformly dominated by the recorded jet mass. -/
theorem NativeHodgePatch.inner_operatorJet_le (b : B₄)
    (g : RiemannianMetric K M) (p : M) (P : NativeHodgePatch b g p) :
    ∃ W > 0, ∀ A : Form K M 2, A.IsSmooth →
      (∫ y in P.inner, ‖fderiv ℝ (Form.inChart A p) y‖^2 ∂λ₄) ≤
        W * (∫ y in P.inner, nativeManifoldChartTwoJetEnergy P.frame A p y ∂λ₄) := by
  obtain ⟨W,hW,h⟩ := nativeChartDerivativeOperatorNormSq_le (M := M) P.frame
  refine ⟨W,hW,?_⟩
  intro A hA
  obtain ⟨hD,hJ⟩ :=
    nativeChartDerivative_compactIntegrable P.frame A hA p P.outer_compact P.outer_subset
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hD.mono_set P.inner_subset_outer)
    ((hJ.mono_set P.inner_subset_outer).const_mul W) Metric.isOpen_ball.measurableSet
    (fun y _ ↦ h A p y)

/-- Finite-cover ordinary (H^1) estimate, using the actual derivatives
of the original chart covectors with their operator norms. -/
theorem nativeHarmonicTwo_finiteCover_operatorEstimate (b : B₄) (ho : PositiveAtlas b M)
    (g : RiemannianMetric K M) (hg : MetricCoefficientsSmooth b g) :
    ∃ t : Finset M, ∃ P : (i : ↥t) → NativeHodgePatch b g i.val, ∃ B > 0, ∃ C ≥ 0,
      (Set.univ : Set M) ⊆ (⋃ i, nativeChartRegion i.val (P i).core) ∧
      (∀ A : Form K M 2, A.IsSmooth →
        nativeCompactTwoHodgeMass b g A ≤
          B * (∑ i, nativeChartTwoL2Mass A i.val (P i).core)) ∧
      (∀ A : Form K M 2, A.IsSmooth → A.exteriorDerivative = 0 →
        manifoldMetricCodifferential b (k := 1) (by decide) g A = 0 →
        (∑ i, (nativeChartTwoL2Mass A i.val (P i).inner +
          (∫ y in (P i).inner, ‖fderiv ℝ (Form.inChart A i.val) y‖^2 ∂λ₄))) ≤
          C * nativeCompactTwoHodgeMass b g A) := by
  classical
  obtain ⟨t,P,B,hB,C,hC,hcast,hlo,hhi⟩ :=
    nativeHarmonicTwo_finiteCover_estimate b ho g hg
  have hW (i : ↥t) := (P i).inner_operatorJet_le b g i.val
  choose E hEp hE using hW
  let V : ℝ := 1 + ∑ i, E i
  have hV1 : 1 ≤ V := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ (hEp i).le))
  have hV : 0 ≤ V := zero_le_one.trans hV1
  refine ⟨t,P,B,hB,V*C,mul_nonneg hV hC,hcast,hlo,?_⟩
  intro A hA hd hδ
  calc
    _ ≤ ∑ i, V * (nativeChartTwoL2Mass A i.val (P i).inner +
             (∫ y in (P i).inner, nativeManifoldChartTwoJetEnergy (P i).frame A i.val y ∂λ₄)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_add]
      have hE1 : E i ≤ ∑ j, E j := Finset.single_le_sum (fun j _ ↦ (hEp j).le) hi
      have hEV : E i ≤ V := hE1.trans (le_add_of_nonneg_left zero_le_one)
      have hjet : 0 ≤ ∫ y in (P i).inner,
          nativeManifoldChartTwoJetEnergy (P i).frame A i.val y ∂λ₄ :=
        setIntegral_nonneg Metric.isOpen_ball.measurableSet
          (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))
      have hl2 : 0 ≤ nativeChartTwoL2Mass A i.val (P i).inner :=
        nativeChartTwoL2Mass_nonneg A i.val Metric.isOpen_ball.measurableSet
      apply add_le_add
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hV1 hl2
      · exact (hE i A hA).trans (mul_le_mul_of_nonneg_right hEV hjet)
    _ = V * (∑ i, (nativeChartTwoL2Mass A i.val (P i).inner +
             (∫ y in (P i).inner, nativeManifoldChartTwoJetEnergy (P i).frame A i.val y ∂λ₄))) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ V * (C * nativeCompactTwoHodgeMass b g A) :=
      mul_le_mul_of_nonneg_left (hhi A hA hd hδ) hV
    _ = _ := (mul_assoc _ _ _).symm

end CannasHarness.Smooth.Ch17NativeFiniteCover
