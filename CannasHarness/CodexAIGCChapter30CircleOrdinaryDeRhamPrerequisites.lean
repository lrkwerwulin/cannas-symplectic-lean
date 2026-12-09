import CannasHarness.CodexAIGCChapter30CircleGlobalSignedTotalClass
import CannasHarness.CodexAIGCCohomology

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]

private theorem smooth_univ_iff {k : ℕ} (a : Form E B k) :
    a.IsSmoothOn univ ↔ a.IsSmooth := by
  simp only [Form.IsSmoothOn,Form.IsSmooth,preimage_univ,inter_univ]

private theorem chart_smul {k : ℕ} (c : ℝ) (a : Form E B k) (p : B) :
    Form.inChart (c • a) p = c • Form.inChart a p := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem nativeExteriorDerivative_smul {k : ℕ} (c : ℝ) (a : Form E B k) :
    (c • a).exteriorDerivative = c • a.exteriorDerivative := by
  funext p
  let e := chartAt E p
  have ht : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have hd := e.open_target.uniqueDiffWithinAt (𝕜 := ℝ) ht
  change (extDerivWithin (Form.inChart (c • a) p) e.target (e p)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p) = _
  rw [chart_smul, extDerivWithin_smul c _ hd]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem nativeExteriorDerivative_zero {k : ℕ} :
    (0 : Form E B k).exteriorDerivative = 0 := by
  have h := nativeExteriorDerivative_smul (0 : ℝ) (0 : Form E B k)
  simpa only [zero_smul] using h

private theorem smooth_form_zero {k : ℕ} : (0 : Form E B k).IsSmooth := by
  intro p
  have he : Form.inChart (0 : Form E B k) p = 0 := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [he]
  exact contDiffOn_const

private theorem smooth_form_add {k : ℕ} {a b : Form E B k} (ha : a.IsSmooth) (hb : b.IsSmooth) :
    (a+b).IsSmooth := by
  intro p
  have he : Form.inChart (a+b) p = Form.inChart a p + Form.inChart b p := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [he]
  exact (ha p).add (hb p)

private theorem smooth_form_smul {k : ℕ} (c : ℝ) {a : Form E B k} (ha : a.IsSmooth) :
    (c • a).IsSmooth := by
  intro p
  rw [chart_smul]
  exact contDiffOn_const.smul (ha p)

private theorem chart_differentiable_of_smooth {k : ℕ} {a : Form E B k}
    (ha : a.IsSmooth) (p : B) : ChartDifferentiableAt a p := by
  let e := chartAt E p
  have ht : e p ∈ e.target := e.map_source (mem_chart_source E p)
  exact ((ha p _ ht).contDiffAt (e.open_target.mem_nhds ht)).differentiableAt (by simp)

theorem nativeExteriorDerivative_add_smooth {k : ℕ} {a b : Form E B k}
    (ha : a.IsSmooth) (hb : b.IsSmooth) :
    (a+b).exteriorDerivative = a.exteriorDerivative + b.exteriorDerivative := by
  funext p
  exact exteriorDerivative_add_at a b p (chart_differentiable_of_smooth ha p)
    (chart_differentiable_of_smooth hb p)

/-- The harness's global cocycle span is the actual space of smooth closed forms. -/
theorem mem_globalDeRhamCocycles_iff {k : ℕ} (a : Form E B k) :
    a ∈ deRhamCocycles E B univ k ↔ a.IsSmooth ∧ a.exteriorDerivative = 0 := by
  constructor
  · intro ha
    refine Submodule.span_induction
      (p := fun a _ => a.IsSmooth ∧ a.exteriorDerivative = 0) ?_ ?_ ?_ ?_ ha
    · intro b hb
      exact ⟨(smooth_univ_iff b).mp hb.1,funext fun p => hb.2 p (mem_univ p)⟩
    · exact ⟨smooth_form_zero,nativeExteriorDerivative_zero⟩
    · rintro b d _ _ ⟨hb,hbd⟩ ⟨hd,hdd⟩
      refine ⟨smooth_form_add hb hd,?_⟩
      rw [nativeExteriorDerivative_add_smooth hb hd,hbd,hdd,add_zero]
    · rintro c b _ ⟨hb,hbd⟩
      exact ⟨smooth_form_smul c hb,by rw [nativeExteriorDerivative_smul,hbd,smul_zero]⟩
  · rintro ⟨hs,hc⟩
    exact Submodule.subset_span ⟨(smooth_univ_iff a).mpr hs, fun p _ => congrFun hc p⟩

/-- The harness's global boundary span is the actual image of smooth global primitives. -/
theorem mem_globalDeRhamBoundaries_iff {k : ℕ} (a : Form E B (k+1)) :
    a ∈ deRhamBoundaries E B univ (k+1) ↔
      ∃ b : Form E B k, b.IsSmooth ∧ a = b.exteriorDerivative := by
  constructor
  · intro ha
    refine Submodule.span_induction
      (p := fun a _ => ∃ b : Form E B k, b.IsSmooth ∧ a = b.exteriorDerivative)
      ?_ ?_ ?_ ?_ ha
    · rintro b ⟨c,hc,h⟩
      exact ⟨c,(smooth_univ_iff c).mp hc,funext fun p => h p (mem_univ p)⟩
    · exact ⟨0,smooth_form_zero,nativeExteriorDerivative_zero.symm⟩
    · rintro b d _ _ ⟨c,hc,rfl⟩ ⟨f,hf,rfl⟩
      exact ⟨c+f,smooth_form_add hc hf,(nativeExteriorDerivative_add_smooth hc hf).symm⟩
    · rintro r b _ ⟨c,hc,rfl⟩
      exact ⟨r • c,smooth_form_smul r hc,(nativeExteriorDerivative_smul r c).symm⟩
  · rintro ⟨b,hb,rfl⟩
    exact Submodule.subset_span ⟨b,(smooth_univ_iff b).mpr hb,fun _ _ => rfl⟩

variable [IsManifold 𝓘(ℝ,E) ∞ B]

/-- A genuine global de Rham primitive is a degree-one total witness on every
point cover (same primitive on each patch and zero function on each overlap). -/
theorem globalCurvatureTotal_eq_of_exact_difference
    (a b : Form E B 2) (ha : a.IsSmooth) (hb : b.IsSmooth)
    (hda : a.exteriorDerivative = 0) (hdb : b.exteriorDerivative = 0)
    (η : Form E B 1) (hη : η.IsSmooth) (h : a - b = η.exteriorDerivative) :
    globalCurvatureTotal a ha hda = globalCurvatureTotal b hb hdb := by
  let U : PointOpenCover B := ⟨fun _ => univ,fun _ => isOpen_univ,fun _ => mem_univ _⟩
  have he : (Quotient.mk (totalTwoSetoid (E := E) U.isOpen_opens)
      (curvatureTotal U.isOpen_opens a ha hda)) =
      Quotient.mk (totalTwoSetoid (E := E) U.isOpen_opens)
        (curvatureTotal U.isOpen_opens b hb hdb) := by
    apply Quotient.sound
    let w : TotalOne (E := E) U.opens :=
      ⟨fun _ => ⟨η,(smooth_univ_iff η).mpr hη⟩,fun _ _ => OverlapForm.zero⟩
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i x
      exact congrFun h x
    · intro i j x
      change (0 : Form E B 1) x - 0 = η x - η x - (0 : Form E B 0).exteriorDerivative x
      rw [nativeExteriorDerivative_zero]
      simp
    · intro i j k x
      change (0 : Form E B 0) x - 0 = (0 : Form E B 0) x - 0 + 0
      simp
  exact congrArg (globalTotalH2OfCover U) he

#print axioms mem_globalDeRhamCocycles_iff
#print axioms mem_globalDeRhamBoundaries_iff
#print axioms globalCurvatureTotal_eq_of_exact_difference
end CannasHarness.Smooth.Ch30Chern

