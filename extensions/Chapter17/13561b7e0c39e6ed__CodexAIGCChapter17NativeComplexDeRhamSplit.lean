import CannasHarness.CodexAIGCChapter17NativeComplexDeRhamCoefficients

/-! Actual real/imaginary splitting of manifold form fields and their
smooth differential, keeping both original d definitions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17CoefficientComparison

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private def coefficientLinear {k : ℕ} (g : ℂ →L[ℝ] ℝ) : ComplexForm E M k →ₗ[ℝ] Form E M k where
  toFun := complexToRealForm g
  map_add' := by
    intro A B
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    exact g.map_add (A p v) (B p v)
  map_smul' := by
    intro s A
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    exact g.map_smul s (A p v)

/-- The actual real coefficient map r ↦ i r. -/
def imaginaryCoefficient : ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I

def assembleComplexForm {k : ℕ} (ab : Form E M k × Form E M k) : ComplexForm E M k :=
  realToComplexForm Complex.ofRealCLM ab.1 + realToComplexForm imaginaryCoefficient ab.2

/-- The inverse actual coefficient formulas a+ib and (Re, Im) define
a genuine real-linear equivalence on the original form sections. -/
def realImagFormEquiv (k : ℕ) : ComplexForm E M k ≃ₗ[ℝ] (Form E M k × Form E M k) where
  toFun := (coefficientLinear Complex.reCLM).prod (coefficientLinear Complex.imCLM)
  invFun := assembleComplexForm
  left_inv := by
    intro A
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    change ((A p v).re : ℂ) + (A p v).im • Complex.I = A p v
    rw [Complex.real_smul]
    exact Complex.re_add_im _
  right_inv := by
    intro ab
    apply Prod.ext
    · funext p
      apply ContinuousAlternatingMap.ext
      intro v
      change (((ab.1 p v : ℝ) : ℂ) + (ab.2 p v) • Complex.I).re = ab.1 p v
      rw [Complex.real_smul]
      simp [Complex.mul_re]
    · funext p
      apply ContinuousAlternatingMap.ext
      intro v
      change (((ab.1 p v : ℝ) : ℂ) + (ab.2 p v) • Complex.I).im = ab.2 p v
      rw [Complex.real_smul]
      simp [Complex.mul_im]
  map_add' := ((coefficientLinear Complex.reCLM).prod (coefficientLinear Complex.imCLM)).map_add
  map_smul' := ((coefficientLinear Complex.reCLM).prod (coefficientLinear Complex.imCLM)).map_smul

theorem realImagFormEquiv_smooth_iff {k : ℕ} (A : ComplexForm E M k) :
    A.IsSmooth ↔
      ((realImagFormEquiv k A).1).IsSmooth ∧ ((realImagFormEquiv k A).2).IsSmooth := by
  constructor
  · intro hA
    exact ⟨complexToRealForm_smooth _ _ hA,complexToRealForm_smooth _ _ hA⟩
  · rintro ⟨hR,hI⟩
    let e : ComplexForm E M k ≃ₗ[ℝ] (Form E M k × Form E M k) := realImagFormEquiv k
    let X := realToComplexForm Complex.ofRealCLM (e A).1
    let Y := realToComplexForm imaginaryCoefficient (e A).2
    have hX : X.IsSmooth := realToComplexForm_smooth _ _ hR
    have hY : Y.IsSmooth := realToComplexForm_smooth _ _ hI
    have hZ : (X+Y).IsSmooth := by
      intro p
      exact (hX p).add (hY p)
    have hEq : X + Y = A := e.symm_apply_apply A
    rw [hEq] at hZ
    exact hZ

/-- The same real/imaginary map intertwines the original differential on
all genuine smooth complex forms, in every degree. -/
theorem realImagFormEquiv_exteriorDerivative {k : ℕ} (A : ComplexForm E M k)
    (hA : A.IsSmooth) : realImagFormEquiv (k+1) A.exteriorDerivative =
      (((realImagFormEquiv k A).1).exteriorDerivative,
       ((realImagFormEquiv k A).2).exteriorDerivative) :=
  Prod.ext (complexToRealForm_exteriorDerivative _ _ hA).symm
    (complexToRealForm_exteriorDerivative _ _ hA).symm

end CannasHarness.Smooth.Ch17CoefficientComparison
