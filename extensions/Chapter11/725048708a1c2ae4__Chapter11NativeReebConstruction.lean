import CannasHarness.Chapter10GrayNativeAtlasRepair
import CannasHarness.CodexAIGCChapter11Unnumbered

/-!
# Native pointwise Reeb construction and its actual chart coefficients

Cannas §11.1 print63/PDF71:b004-b005. The accepted rank-one solver gives
the unique vector on each actual tangent fibre. Chart independence and
smooth coefficients are proved from the native exterior derivative.
No Reeb field, inverse operator, or smooth local selection is supplied.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11NativeReebConstruction
open Ch10GrayRankOneSolver Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- The exact normalized kernel equations at a native tangent fibre. -/
def IsReebAt (α : Form E M 1) (p : M) (r : TangentSpace IE p) : Prop :=
  Form.eval₁ α p r = 1 ∧ ∀ v : TangentSpace IE p,
    Form.eval₂ α.exteriorDerivative p r v = 0

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem smoothOn_univ (α : Form E M 1) (hα : α.IsSmooth) :
    Form.IsSmoothOn α univ := by
  intro p
  simpa only [preimage_univ,inter_univ] using hα p

omit [FiniteDimensional ℝ E] in
/-- The accepted rank-one augmentation proves uniqueness with only the
literal normalized-kernel equations, not the Moser extra equations. -/
theorem regular_reeb_unique {a : Covector E} {b : Pairing E} (h : RegularPair a b)
    {r s : E} (hr : a r = 1 ∧ ∀ v, b r v = 0)
    (hs : a s = 1 ∧ ∀ v, b s v = 0) : r = s := by
  have hA (v : E) (hv : a v = 1 ∧ ∀ w, b v w = 0) : augment a b v = a := by
    ext w
    rw [augment_apply,hv.1,hv.2 w,zero_add,one_mul]
  exact augment_injective h ((hA r hr).trans (hA s hs).symm)

/-- Actual pointwise existence on the original native tangent fibre. -/
theorem reeb_atPoint_exists (α : Form E M 1) (hα : α.IsContactForm) (p : M) :
    ∃ r : TangentSpace IE p, IsReebAt α p r := by
  let e := chartAt E p
  let y := e p
  let a := chartCovector α p y
  let b := dCoordinate (chartCovector α p) y
  have hy : y ∈ e.target := e.map_source (mem_chart_source E p)
  have hreg : RegularPair a b := chartCovector_contact_regular α hα p hy
  obtain ⟨hr,hd⟩ := reeb_solves hreg
  refine ⟨(show TangentSpace IE p from reeb (E := E) a b),?_,?_⟩
  · exact (chartCovector_eval_base α p (reeb a b)).symm.trans hr
  · intro v
    exact (chartCovector_exterior_eval_base isOpen_univ α (smoothOn_univ α hα.1) p
      (mem_univ p) (reeb a b) v).symm.trans (hd v)

omit [FiniteDimensional ℝ E] in
/-- These equations are genuinely unique on the original tangent space. -/
theorem reeb_atPoint_unique (α : Form E M 1) (hα : α.IsContactForm) (p : M)
    {r s : TangentSpace IE p} (hr : IsReebAt α p r) (hs : IsReebAt α p s) : r = s := by
  let e := chartAt E p
  let y := e p
  let a := chartCovector α p y
  let b := dCoordinate (chartCovector α p) y
  have hy : y ∈ e.target := e.map_source (mem_chart_source E p)
  have hreg : RegularPair a b := chartCovector_contact_regular α hα p hy
  have hEq (v : TangentSpace IE p) (hv : IsReebAt α p v) :
      a (show E from v) = 1 ∧ ∀ w, b (show E from v) w = 0 := by
    refine ⟨(chartCovector_eval_base α p v).trans hv.1,?_⟩
    intro w
    exact (chartCovector_exterior_eval_base isOpen_univ α (smoothOn_univ α hα.1) p
      (mem_univ p) v w).trans (hv.2 w)
  exact regular_reeb_unique hreg (hEq r hr) (hEq s hs)

/-- A uniquely determined genuine tangent section, with no prior
smoothness or chart-wise choice premise. -/
def nativeReeb (α : Form E M 1) (hα : α.IsContactForm) (p : M) : TangentSpace IE p :=
  Classical.choose (reeb_atPoint_exists α hα p)

theorem nativeReeb_solves (α : Form E M 1) (hα : α.IsContactForm) (p : M) :
    IsReebAt α p (nativeReeb α hα p) :=
  Classical.choose_spec (reeb_atPoint_exists α hα p)

/-- Actual pushed-forward coefficients in each original native chart. -/
def coefficients (α : Form E M 1) (hα : α.IsContactForm) (p : M) (y : E) : E :=
  chartDerivative p ((chartAt E p).symm y) (nativeReeb α hα ((chartAt E p).symm y))

/-- The intrinsic section agrees with the actual smooth algebraic
solver throughout each fixed chart, not merely at the centre. -/
theorem coefficients_eq_reeb (α : Form E M 1) (hα : α.IsContactForm) (p : M)
    {y : E} (hy : y ∈ (chartAt E p).target) :
    coefficients α hα p y =
      reeb (chartCovector α p y) (dCoordinate (chartCovector α p) y) := by
  let e := chartAt E p
  let x := e.symm y
  have hx : x ∈ e.source := e.map_target hy
  have hInv (z : E) : chartInverseDerivative p y (chartDerivative p x z) = z := by
    have h := chartDerivative_left_inv p hx z
    change chartInverseDerivative p (e x) (chartDerivative p x z) = z at h
    have he : e x = y := e.right_inv hy
    simpa only [he] using h
  have hreg := chartCovector_contact_regular α hα p hy
  apply regular_reeb_unique hreg _ (reeb_solves hreg)
  refine ⟨?_,?_⟩
  · rw [chartCovector_eval]
    change Form.eval₁ α x (chartInverseDerivative p y (chartDerivative p x (show E from nativeReeb α hα x))) = 1
    rw [hInv]
    exact (nativeReeb_solves α hα x).1
  · intro v
    rw [chartExterior_eval α hα.1 p hy]
    change Form.eval₂ α.exteriorDerivative x
      (chartInverseDerivative p y (chartDerivative p x (show E from nativeReeb α hα x)))
      (chartInverseDerivative p y v) = 0
    rw [hInv]
    exact (nativeReeb_solves α hα x).2 _

/-- C∞ coefficients are derived by actual continuous-linear inversion;
no tangent-section smoothness is assumed in obtaining them. -/
theorem coefficients_contDiffOn (α : Form E M 1) (hα : α.IsContactForm) (p : M) :
    ContDiffOn ℝ ∞ (coefficients α hα p) (chartAt E p).target := by
  let U := (chartAt E p).target
  let a := chartCovector α p
  let b := dCoordinate a
  have ha : ContDiffOn ℝ ∞ a U :=
    (unbundleOne (E := E)).contDiff.comp_contDiffOn (hα.1 p)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ a) U :=
    ha.fderiv_of_isOpen (chartAt E p).open_target (by simp)
  have hf : ContDiff ℝ ∞ (fun L : Pairing E => L.flip) := by
    apply contDiff_clm_apply_iff.mpr
    intro u
    apply contDiff_clm_apply_iff.mpr
    intro v
    have hv : ContDiff ℝ ∞ (fun L : Pairing E => L v) :=
      (contDiff_id : ContDiff ℝ ∞ (id : Pairing E → Pairing E)).clm_apply
        (contDiff_const (c := v))
    exact hv.clm_apply (contDiff_const (c := u))
  have hb : ContDiffOn ℝ ∞ b U := hD.sub (hf.comp_contDiffOn hD)
  have hreg : ∀ y ∈ U, RegularPair (a y) (b y) :=
    fun y hy => chartCovector_contact_regular α hα p hy
  have hR := (inverseAugment_contDiffOn a b ha hb hreg).clm_apply ha
  exact hR.congr fun y hy => coefficients_eq_reeb α hα p hy

#print axioms reeb_atPoint_exists
#print axioms coefficients_contDiffOn
end CannasHarness.Smooth.Ch11NativeReebConstruction
