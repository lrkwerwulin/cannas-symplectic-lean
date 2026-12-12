import CannasHarness.Chapter06CylinderIntegralScoped
import CannasHarness.Chapter27NativeSmoothClosedPullback

/-! Narrow global-smooth native homotopy chart calculus on the actual
charted domain, using two exact archived cylinder objects and genuine
point-local pullback/exterior calculus. Does not rely on the broad
historical Gray chart/time-slice closure. These are replayable support,
not a new numbered result apart from its eventual specialization. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch06CylinderCalculus Ch16LocalExteriorCalculus Ch27ActualPullback

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ×E)
local notation "IMR" => ModelWithCorners.prod IE IR
variable {k : ℕ}

def actualNativeHomotopyChartMap (H : M×ℝ→M) (p : M) (z : ℝ×E) : M :=
  H ((chartAt E p).symm z.2,z.1)

def actualNativeHomotopyChartPullback (H : M×ℝ→M) (A : Form E M (k+1)) (p : M) :
    (ℝ×E)→(ℝ×E) [⋀^Fin (k+1)]→L[ℝ] ℝ :=
  Form.pullback (actualNativeHomotopyChartMap (E:=E) H p) A

theorem actual_native_homotopy_chart_map_smooth
    (H : M×ℝ→M) (hH : ContMDiff IMR IE ∞ H) (p : M) :
    ContMDiffOn IP IE ∞ (actualNativeHomotopyChartMap (E:=E) H p)
      (univ ×ˢ (chartAt E p).target) := by
  have hInv : ContMDiffOn IP IE ∞
      (fun z : ℝ×E => (chartAt E p).symm z.2) (univ ×ˢ (chartAt E p).target) :=
    contMDiffOn_chart_symm.comp (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contMDiff.contMDiffOn
      (fun _ h => h.2)
  have hT : ContMDiffOn IP IR ∞ (Prod.fst : ℝ×E→ℝ) (univ ×ˢ (chartAt E p).target) :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contMDiff.contMDiffOn
  exact hH.comp_contMDiffOn (hInv.prodMk hT)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_native_exterior_zero_of_closed
    (A : Form E M k) (hA : A.IsClosed) (p : M) :
    Form.exteriorDerivative A p=0 := by
  let c := chartAt E p
  have hz := hA p (c p) (c.map_source (mem_chart_source E p))
  change (extDerivWithin (Form.inChart A p) c.target (c p)).compContinuousLinearMap
    (mfderiv IE IE c p)=0
  rw [hz]
  ext v
  rfl

variable [FiniteDimensional ℝ E]

/-- Actual smooth chart-space pulled tensor on all real homotopy
times and the original genuine inverse chart target. -/
theorem actual_native_homotopy_chart_pullback_smooth
    (H : M×ℝ→M) (hH : ContMDiff IMR IE ∞ H)
    (A : Form E M (k+1)) (hA : A.IsSmooth) (p : M) :
    ContDiffOn ℝ ∞ (actualNativeHomotopyChartPullback H A p)
      (univ ×ˢ (chartAt E p).target) := by
  intro z hz
  exact (actual_local_pullback_contDiffAt A hA (actualNativeHomotopyChartMap (E:=E) H p)
    (isOpen_univ.prod (chartAt E p).open_target)
    (actual_native_homotopy_chart_map_smooth H hH p) z hz).contDiffWithinAt

omit [FiniteDimensional ℝ E] in
theorem actual_native_homotopy_chart_pullback_closed
    (H : M×ℝ→M) (hH : ContMDiff IMR IE ∞ H)
    (A : Form E M (k+1)) (hA : A.IsSmooth) (hcA : A.IsClosed)
    (p : M) (r : ℝ) {y : E} (hy : y∈(chartAt E p).target) :
    extDeriv (actualNativeHomotopyChartPullback H A p) (r,y)=0 := by
  let f := actualNativeHomotopyChartMap (E:=E) H p
  have h := exteriorDerivative_pullback_onOpen f (isOpen_univ.prod (chartAt E p).open_target)
    (actual_native_homotopy_chart_map_smooth H hH p) A hA (r,y) ⟨mem_univ _,hy⟩
  rw [exteriorDerivative_model,actual_native_exterior_zero_of_closed A hcA (f (r,y))] at h
  exact h.trans (by ext v; rfl)

def actualNativeHomotopyChartPrimitive (H : M×ℝ→M) (A : Form E M (k+1)) (p : M) (y : E) :
    E [⋀^Fin k]→L[ℝ] ℝ :=
  ∫ r in (0:ℝ)..1,cylinderVertical (actualNativeHomotopyChartPullback H A p) r y

def actualCylinderVerticalRestriction (k : ℕ) :
    ((ℝ×E) [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)).comp
    ((ContinuousLinearMap.apply ℝ ((ℝ×E) [⋀^Fin k]→L[ℝ] ℝ) ((1,0):ℝ×E)).comp
      ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap)

theorem actual_native_homotopy_chart_primitive_smooth
    (H : M×ℝ→M) (hH : ContMDiff IMR IE ∞ H)
    (A : Form E M (k+1)) (hA : A.IsSmooth) (p : M) :
    ContDiffOn ℝ ∞ (actualNativeHomotopyChartPrimitive H A p) (chartAt E p).target :=
  cylinderParametricIntegral_contDiffOn (chartAt E p).open_target
    (actualCylinderVerticalRestriction k ∘ actualNativeHomotopyChartPullback H A p)
    ((actualCylinderVerticalRestriction k).contDiff.comp_contDiffOn
      (actual_native_homotopy_chart_pullback_smooth H hH A hA p)) 0 1

/-- Actual closed-cylinder homotopy identity with literal endpoints,
proved via the exact restored Euclidean engine. -/
theorem actual_native_homotopy_chart_primitive_exterior
    (H : M×ℝ→M) (hH : ContMDiff IMR IE ∞ H)
    (A : Form E M (k+1)) (hA : A.IsSmooth) (hcA : A.IsClosed)
    (p : M) {y : E} (hy : y∈(chartAt E p).target) :
    extDeriv (actualNativeHomotopyChartPrimitive H A p) y=
      cylinderHorizontal (actualNativeHomotopyChartPullback H A p) 1 y-
      cylinderHorizontal (actualNativeHomotopyChartPullback H A p) 0 y :=
  cylinder_closed_local_endpoint_difference (chartAt E p).open_target
    (actualNativeHomotopyChartPullback H A p)
    (actual_native_homotopy_chart_pullback_smooth H hH A hA p) 0 1 hy
    (fun r => actual_native_homotopy_chart_pullback_closed H hH A hA hcA p r hy)

#print axioms actual_native_homotopy_chart_map_smooth
#print axioms actual_native_homotopy_chart_primitive_smooth
#print axioms actual_native_homotopy_chart_primitive_exterior
end CannasHarness.Smooth.Ch30ActualCircleCoupling
