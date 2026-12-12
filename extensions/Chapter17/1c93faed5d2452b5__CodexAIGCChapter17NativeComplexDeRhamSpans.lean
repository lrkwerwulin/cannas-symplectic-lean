import CannasHarness.CodexAIGCChapter17NativeComplexDeRhamSplit

/-! Exact characterizations of the original complex cocycle and boundary
spans by genuine smooth closed forms and genuine smooth primitives. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17CoefficientComparison

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private def multiplyCoefficient (c : ℂ) : ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight c).restrictScalars ℝ

private theorem complexInChart_add {k : ℕ} (A B : ComplexForm E M k) (p : M) :
    ComplexForm.inChart (A+B) p = ComplexForm.inChart A p + ComplexForm.inChart B p := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem complexInChart_scalar {k : ℕ} (c : ℂ) (A : ComplexForm E M k) (p : M) :
    ComplexForm.inChart (c • A) p =
      coefficientPostcompose k (multiplyCoefficient c) ∘ ComplexForm.inChart A p := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  let a := ComplexForm.inChart A p x v
  change c*a = a*c
  exact mul_comm _ _

theorem complexForm_smooth_add {k : ℕ} (A B : ComplexForm E M k)
    (hA : A.IsSmooth) (hB : B.IsSmooth) : (A+B).IsSmooth := by
  intro p
  rw [complexInChart_add]
  exact (hA p).add (hB p)

theorem complexForm_smooth_scalar {k : ℕ} (c : ℂ) (A : ComplexForm E M k) (hA : A.IsSmooth) :
    (c • A).IsSmooth := by
  intro p
  rw [complexInChart_scalar]
  exact (coefficientPostcompose k (multiplyCoefficient c)).contDiff.comp_contDiffOn (hA p)

theorem complexForm_smooth_zero (k : ℕ) : (0 : ComplexForm E M k).IsSmooth := by
  intro p
  have h : ComplexForm.inChart (0 : ComplexForm E M k) p = 0 := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [h]
  exact contDiffOn_const

theorem complexForm_exteriorDerivative_add {k : ℕ} (A B : ComplexForm E M k)
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (A+B).exteriorDerivative = A.exteriorDerivative + B.exteriorDerivative := by
  funext p
  let e := chartAt E p
  have hx : e p ∈ e.target := e.map_source (mem_chart_source E p)
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  change (extDerivWithin (ComplexForm.inChart (A+B) p) e.target (e p)).compContinuousLinearMap L =
    (extDerivWithin (ComplexForm.inChart A p) e.target (e p)).compContinuousLinearMap L +
    (extDerivWithin (ComplexForm.inChart B p) e.target (e p)).compContinuousLinearMap L
  rw [complexInChart_add, extDerivWithin_add (e.open_target.uniqueDiffWithinAt hx)
    ((hA p (e p) hx).differentiableWithinAt (by simp))
    ((hB p (e p) hx).differentiableWithinAt (by simp))]
  rfl

theorem complexForm_exteriorDerivative_scalar {k : ℕ} (c : ℂ) (A : ComplexForm E M k)
    (hA : A.IsSmooth) : (c • A).exteriorDerivative = c • A.exteriorDerivative := by
  funext p
  let e := chartAt E p
  have hx : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have h := coefficientPostcompose_extDerivWithin (multiplyCoefficient c)
    ((hA p (e p) hx).differentiableWithinAt (by simp)) (e.open_target.uniqueDiffWithinAt hx)
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  change (extDerivWithin (ComplexForm.inChart (c • A) p) e.target (e p)).compContinuousLinearMap L =
    c • (extDerivWithin (ComplexForm.inChart A p) e.target (e p)).compContinuousLinearMap L
  rw [complexInChart_scalar,h]
  apply ContinuousAlternatingMap.ext
  intro v
  let a :=
    (extDerivWithin (ComplexForm.inChart A p) e.target (e p))
      (fun i => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p (v i))
  change a*c = c*a
  exact mul_comm _ _

theorem complexForm_exteriorDerivative_zero (k : ℕ) :
    (0 : ComplexForm E M k).exteriorDerivative = 0 := by
  have h := complexForm_exteriorDerivative_scalar 0 (0 : ComplexForm E M k) (complexForm_smooth_zero k)
  have hzero {j : ℕ} (A : ComplexForm E M j) : (0 : ℂ) • A = 0 := by
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    change 0 * A p v = 0
    exact zero_mul _
  rw [hzero,hzero] at h
  exact h

/-- The frozen complex cocycle submodule is not merely an abstract span
of potentially nonclosed representatives. It is exactly smooth closed forms. -/
theorem mem_nativeComplexCocycles_iff {k : ℕ} (A : ComplexForm E M k) :
    A ∈ complexDeRhamCocycles (E := E) (M := M) k ↔
      A.IsSmooth ∧ A.exteriorDerivative = 0 := by
  constructor
  · intro hA
    refine Submodule.span_induction (p := fun B _ => B.IsSmooth ∧ B.exteriorDerivative = 0)
      (fun _ h => h) ⟨complexForm_smooth_zero k,complexForm_exteriorDerivative_zero k⟩ ?_ ?_ hA
    · rintro B C _ _ ⟨hB,hDB⟩ ⟨hC,hDC⟩
      refine ⟨complexForm_smooth_add B C hB hC,?_⟩
      rw [complexForm_exteriorDerivative_add B C hB hC,hDB,hDC,add_zero]
    · rintro c B _ ⟨hB,hDB⟩
      refine ⟨complexForm_smooth_scalar c B hB,?_⟩
      rw [complexForm_exteriorDerivative_scalar c B hB,hDB]
      funext p
      apply ContinuousAlternatingMap.ext
      intro v
      change c * 0 = 0
      exact mul_zero _
  · intro hA
    exact Submodule.subset_span hA

/-- In positive degree the frozen complex boundary submodule is the
actual image of smooth primitives. No closedness assumption is substituted. -/
theorem mem_nativeComplexBoundaries_iff {k : ℕ} (A : ComplexForm E M (k+1)) :
    A ∈ complexDeRhamBoundaries (E := E) (M := M) (k+1) ↔
      ∃ B : ComplexForm E M k, B.IsSmooth ∧ A = B.exteriorDerivative := by
  constructor
  · intro hA
    refine Submodule.span_induction
      (p := fun B _ => ∃ C : ComplexForm E M k, C.IsSmooth ∧ B = C.exteriorDerivative)
      (fun _ h => h) ⟨0,complexForm_smooth_zero k,(complexForm_exteriorDerivative_zero k).symm⟩
      ?_ ?_ hA
    · rintro B C _ _ ⟨D,hD,rfl⟩ ⟨F,hF,rfl⟩
      exact ⟨D+F,complexForm_smooth_add D F hD hF,
        (complexForm_exteriorDerivative_add D F hD hF).symm⟩
    · rintro c B _ ⟨D,hD,rfl⟩
      exact ⟨c•D,complexForm_smooth_scalar c D hD,
        (complexForm_exteriorDerivative_scalar c D hD).symm⟩
  · intro hA
    exact Submodule.subset_span hA

end CannasHarness.Smooth.Ch17CoefficientComparison
