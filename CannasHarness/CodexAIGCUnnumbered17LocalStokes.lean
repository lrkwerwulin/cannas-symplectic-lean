import CannasHarness.CodexAIGCUnnumbered17TopFormPartition
import CannasHarness.CodexAIGCCompactEuclideanStokes

/-! Euclidean Stokes in an actual chart of the smooth manifold, for native
forms supported in a compact subset of this chart. -/
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch17LocalStokes

open Ch17TopFormChartIntegral Ch17TopFormPartition Ch17HodgeOverlap
open CompactEuclideanStokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}

def zeroExtendChart (A : Form E M k) (p : M) : E → E [⋀^Fin k]→L[ℝ] ℝ :=
  (chartAt E p).target.indicator (Form.inChart A p)

theorem inChart_eq_zero (A : Form E M k) (p : M) {y : E}
    (h : A ((chartAt E p).symm y) = 0) : Form.inChart A p y = 0 := by
  unfold Form.inChart Form.pullback
  rw [h]
  rfl

theorem zeroExtendChart_eq_zero_of_notMem (A : Form E M k) (p : M) {K : Set M}
    (hz : ∀ x ∉ K, A x = 0) {y : E} (hy : y ∉ (chartAt E p) '' K) :
    zeroExtendChart A p y = 0 := by
  classical
  let e := chartAt E p
  by_cases ht : y ∈ e.target
  · rw [zeroExtendChart, indicator_of_mem ht]
    exact inChart_eq_zero A p (hz _ (fun h => hy ⟨e.symm y, h, e.right_inv ht⟩))
  · exact indicator_of_notMem ht _

theorem zeroExtendChart_tsupport_subset (A : Form E M k) (p : M) {K : Set M}
    (hc : IsCompact K) (hs : K ⊆ (chartAt E p).source) (hz : ∀ x ∉ K, A x = 0) :
    tsupport (zeroExtendChart A p) ⊆ (chartAt E p) '' K := by
  let e := chartAt E p
  have hc' : IsCompact (e '' K) := hc.image_of_continuousOn (e.continuousOn.mono hs)
  apply closure_minimal _ hc'.isClosed
  intro y hy
  by_contra hn
  exact hy (zeroExtendChart_eq_zero_of_notMem A p hz hn)

theorem zeroExtendChart_hasCompactSupport (A : Form E M k) (p : M) {K : Set M}
    (hc : IsCompact K) (hs : K ⊆ (chartAt E p).source) (hz : ∀ x ∉ K, A x = 0) :
    HasCompactSupport (zeroExtendChart A p) :=
  (hc.image_of_continuousOn ((chartAt E p).continuousOn.mono hs)).of_isClosed_subset
    isClosed_closure (zeroExtendChart_tsupport_subset A p hc hs hz)

theorem zeroExtendChart_contDiff (A : Form E M k) (hA : A.IsSmooth) (p : M) {K : Set M}
    (hc : IsCompact K) (hs : K ⊆ (chartAt E p).source) (hz : ∀ x ∉ K, A x = 0) :
    ContDiff ℝ ∞ (zeroExtendChart A p) := by
  let e := chartAt E p
  have hc' : IsCompact (e '' K) := hc.image_of_continuousOn (e.continuousOn.mono hs)
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ e.target
  · apply ((hA p y hy).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hy] with z hz'
    exact indicator_of_mem hz' (Form.inChart A p)
  · have hK : y ∉ e '' K := by
      rintro ⟨x,hx,rfl⟩
      exact hy (e.map_source (hs hx))
    apply (contDiffAt_const (c := (0 : E [⋀^Fin k]→L[ℝ] ℝ))).congr_of_eventuallyEq
    filter_upwards [hc'.isClosed.isOpen_compl.mem_nhds hK] with z hz'
    exact zeroExtendChart_eq_zero_of_notMem A p hz hz'

theorem extDeriv_zeroExtendChart_eq_zero_of_notMem (A : Form E M k) (p : M) {K : Set M}
    (hc : IsCompact K) (hs : K ⊆ (chartAt E p).source) (hz : ∀ x ∉ K, A x = 0)
    {y : E} (hy : y ∉ (chartAt E p) '' K) :
    extDeriv (zeroExtendChart A p) y = 0 := by
  let e := chartAt E p
  have hc' : IsCompact (e '' K) := hc.image_of_continuousOn (e.continuousOn.mono hs)
  have he : zeroExtendChart A p =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [hc'.isClosed.isOpen_compl.mem_nhds hy] with z hz'
    exact zeroExtendChart_eq_zero_of_notMem A p hz hz'
  rw [he.extDeriv_eq]
  ext v
  simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem extDeriv_zeroExtendChart_eqOn (A : Form E M k) (p : M) :
    EqOn (extDeriv (zeroExtendChart A p))
      (extDerivWithin (Form.inChart A p) (chartAt E p).target) (chartAt E p).target := by
  intro y hy
  have he : zeroExtendChart A p =ᶠ[𝓝 y] Form.inChart A p := by
    filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
    exact indicator_of_mem hz _
  rw [he.extDeriv_eq]
  simp [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds ((chartAt E p).open_target.mem_nhds hy)]

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem inChart_exteriorDerivative_zeroExtendChart (A : Form E M k) (hA : A.IsSmooth) (p : M) :
    EqOn (Form.inChart A.exteriorDerivative p) (extDeriv (zeroExtendChart A p))
      (chartAt E p).target :=
  (realExteriorDerivative_inChart A hA p).trans (extDeriv_zeroExtendChart_eqOn A p).symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem exteriorDerivative_eq_zero_off_closed (A : Form E M k) {K : Set M}
    (hc : IsClosed K) (hz : ∀ x ∉ K, A x = 0) {x : M} (hx : x ∉ K) :
    A.exteriorDerivative x = 0 := by
  let e := chartAt E x
  have hmem := mem_chart_source E x
  have ht : e x ∈ e.target := e.map_source hmem
  have hnt : e.symm (e x) ∉ K := by rwa [e.left_inv hmem]
  have hnear : ∀ᶠ y in 𝓝 (e x), e.symm y ∉ K :=
    (e.continuousAt_symm ht).eventually (hc.isOpen_compl.mem_nhds hnt)
  have he : Form.inChart A x =ᶠ[𝓝 (e x)] (fun _ => 0) := by
    filter_upwards [hnear] with y hy
    exact inChart_eq_zero A x (hz _ hy)
  have hd : extDerivWithin (Form.inChart A x) e.target (e x) = 0 := by
    rw [he.extDerivWithin_eq_nhds]
    ext v
    simp [extDerivWithin, fderivWithin_of_mem_nhds (e.open_target.mem_nhds ht),
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  unfold Form.exteriorDerivative
  change (extDerivWithin (Form.inChart A x) e.target (e x)).compContinuousLinearMap _ = 0
  rw [hd]
  rfl

section CoordinateStokes

variable {n : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (Coordinates n) N] [IsManifold 𝓘(ℝ, Coordinates n) ∞ N]

theorem chartIntegral_exteriorDerivative_eq_zero (A : Form (Coordinates n) N n)
    (hA : A.IsSmooth) (p : N) {K : Set N}
    (hc : IsCompact K) (hs : K ⊆ (chartAt (Coordinates n) p).source)
    (hz : ∀ x ∉ K, A x = 0) :
    topFormChartIntegral volume (Pi.basisFun ℝ (Fin (n+1))) A.exteriorDerivative p
      (chartAt (Coordinates n) p).target = 0 := by
  let e := chartAt (Coordinates n) p
  let F : Coordinates n → ℝ := fun y => extDeriv (zeroExtendChart A p) y (coordinateFrame n)
  have hF : ∀ y ∉ e.target, F y = 0 := by
    intro y hy
    have hny : y ∉ e '' K := by
      rintro ⟨x,hx,rfl⟩
      exact hy (e.map_source (hs hx))
    dsimp [F]
    rw [extDeriv_zeroExtendChart_eq_zero_of_notMem A p hc hs hz hny]
    rfl
  have he : EqOn (topFormCoefficient (Pi.basisFun ℝ (Fin (n+1))) A.exteriorDerivative p)
      F e.target := by
    intro y hy
    have h := inChart_exteriorDerivative_zeroExtendChart A hA p hy
    unfold topFormCoefficient F
    rw [h]
    congr 1
    funext i
    simp [coordinateFrame, Pi.basisFun_apply]
  unfold topFormChartIntegral
  rw [setIntegral_congr_fun e.open_target.measurableSet he,
    setIntegral_eq_integral_of_forall_compl_eq_zero hF]
  exact integral_extDeriv_eq_zero _ (zeroExtendChart_contDiff A hA p hc hs hz)
    (zeroExtendChart_hasCompactSupport A p hc hs hz)

variable [T2Space N] {ι : Type*} [Fintype ι]

theorem finiteTopIntegral_exteriorDerivative_singleChart_eq_zero
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin (n+1))) N)
    (A : Form (Coordinates n) N n) (hA : A.IsSmooth)
    (P : FiniteChartCutoffs ι (Coordinates n) N) (p : N) {K : Set N}
    (hc : IsCompact K) (hs : K ⊆ (chartAt (Coordinates n) p).source)
    (hz : ∀ x ∉ K, A x = 0) :
    finiteTopIntegral volume (Pi.basisFun ℝ (Fin (n+1))) A.exteriorDerivative P = 0 := by
  rw [finiteTopIntegral_singleChart volume _ ho _ (realExteriorDerivative_isSmooth A hA)
    P p hc hs (fun _ hx => exteriorDerivative_eq_zero_off_closed A hc.isClosed hz hx)]
  exact chartIntegral_exteriorDerivative_eq_zero A hA p hc hs hz

end CoordinateStokes

#print axioms zeroExtendChart_hasCompactSupport
#print axioms zeroExtendChart_contDiff
#print axioms extDeriv_zeroExtendChart_eq_zero_of_notMem
#print axioms inChart_exteriorDerivative_zeroExtendChart
#print axioms exteriorDerivative_eq_zero_off_closed
#print axioms chartIntegral_exteriorDerivative_eq_zero
#print axioms finiteTopIntegral_exteriorDerivative_singleChart_eq_zero

end CannasHarness.Smooth.Ch17LocalStokes
