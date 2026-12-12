import CannasHarness.CodexAIGCDolbeault
import CannasHarness.CodexAIGCChapter30NativeDeRhamDifferential
import Mathlib.Analysis.Complex.Basic

/-! Actual coefficient maps between the book's real and complex-valued
de Rham form models, in their original charts and with their original d.
This is independent of elliptic Hodge theory. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17CoefficientComparison

section LinearTarget
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Target postcomposition is a bounded linear operator on actual
continuous alternating coefficients. -/
def coefficientPostcompose (k : ℕ) (g : F →L[ℝ] G) :
    (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] (E [⋀^Fin k]→L[ℝ] G) :=
  ({ toFun := g.compContinuousAlternatingMap
     map_add' := by
       intro a b
       apply ContinuousAlternatingMap.ext
       intro v
       exact g.map_add (a v) (b v)
     map_smul' := by
       intro c a
       apply ContinuousAlternatingMap.ext
       intro v
       exact g.map_smul c (a v) } :
      (E [⋀^Fin k]→L[ℝ] F) →ₗ[ℝ] (E [⋀^Fin k]→L[ℝ] G)).mkContinuous
    ‖g‖ g.norm_compContinuousAlternatingMap_le

theorem coefficientPostcompose_apply {k : ℕ} (g : F →L[ℝ] G)
    (a : E [⋀^Fin k]→L[ℝ] F) (v : Fin k → E) :
    coefficientPostcompose k g a v = g (a v) := rfl

theorem coefficientPostcompose_extDerivWithin {k : ℕ} (g : F →L[ℝ] G)
    {A : E → E [⋀^Fin k]→L[ℝ] F} {U : Set E} {x : E}
    (hA : DifferentiableWithinAt ℝ A U x) (hU : UniqueDiffWithinAt ℝ U x) :
    extDerivWithin (coefficientPostcompose k g ∘ A) U x =
      coefficientPostcompose (k+1) g (extDerivWithin A U x) := by
  let P : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] (E [⋀^Fin k]→L[ℝ] G) :=
    coefficientPostcompose k g
  have hD := fderiv_comp_fderivWithin x P.differentiableAt hA hU
  rw [P.fderiv] at hD
  change extDerivWithin (P ∘ A) U x = _
  unfold extDerivWithin
  rw [hD]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [coefficientPostcompose_apply,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℤ) ^ (i : ℕ) • g ((fderivWithin ℝ A U x) (v i) (i.removeNth v)) =
    g ((-1 : ℤ) ^ (i : ℕ) • (fderivWithin ℝ A U x) (v i) (i.removeNth v))
  exact (map_zsmul g _ _).symm

end LinearTarget

section Manifold
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- These maps keep the actual real tangent spaces; only the value
is postcomposed with the indicated scalar real-linear map. -/
def complexToRealForm {k : ℕ} (g : ℂ →L[ℝ] ℝ) (A : ComplexForm E M k) : Form E M k :=
  fun p => coefficientPostcompose (E := E) k g (A p)

def realToComplexForm {k : ℕ} (g : ℝ →L[ℝ] ℂ) (A : Form E M k) : ComplexForm E M k :=
  fun p => coefficientPostcompose (E := E) k g (A p)

theorem complexToRealForm_inChart {k : ℕ} (g : ℂ →L[ℝ] ℝ) (A : ComplexForm E M k) (p : M) :
    Form.inChart (complexToRealForm g A) p =
      coefficientPostcompose k g ∘ ComplexForm.inChart A p := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem realToComplexForm_inChart {k : ℕ} (g : ℝ →L[ℝ] ℂ) (A : Form E M k) (p : M) :
    ComplexForm.inChart (realToComplexForm g A) p =
      coefficientPostcompose k g ∘ Form.inChart A p := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem complexToRealForm_smooth {k : ℕ} (g : ℂ →L[ℝ] ℝ) (A : ComplexForm E M k)
    (hA : A.IsSmooth) : (complexToRealForm g A).IsSmooth := by
  intro p
  rw [complexToRealForm_inChart]
  exact (coefficientPostcompose k g).contDiff.comp_contDiffOn (hA p)

theorem realToComplexForm_smooth {k : ℕ} (g : ℝ →L[ℝ] ℂ) (A : Form E M k)
    (hA : A.IsSmooth) : (realToComplexForm g A).IsSmooth := by
  intro p
  rw [realToComplexForm_inChart]
  exact (coefficientPostcompose k g).contDiff.comp_contDiffOn (hA p)

theorem complexToRealForm_exteriorDerivative {k : ℕ} (g : ℂ →L[ℝ] ℝ) (A : ComplexForm E M k)
    (hA : A.IsSmooth) :
    (complexToRealForm g A).exteriorDerivative = complexToRealForm g A.exteriorDerivative := by
  funext p
  let e := chartAt E p
  have hy : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have h := coefficientPostcompose_extDerivWithin g
    ((hA p (e p) hy).differentiableWithinAt (by simp)) (e.open_target.uniqueDiffWithinAt hy)
  unfold Form.exteriorDerivative complexToRealForm ComplexForm.exteriorDerivative
  change (extDerivWithin (Form.inChart (complexToRealForm g A) p) e.target (e p)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p) = _
  rw [complexToRealForm_inChart,h]
  rfl

theorem realToComplexForm_exteriorDerivative {k : ℕ} (g : ℝ →L[ℝ] ℂ) (A : Form E M k)
    (hA : A.IsSmooth) :
    (realToComplexForm g A).exteriorDerivative = realToComplexForm g A.exteriorDerivative := by
  funext p
  let e := chartAt E p
  have hy : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have h := coefficientPostcompose_extDerivWithin g
    ((hA p (e p) hy).differentiableWithinAt (by simp)) (e.open_target.uniqueDiffWithinAt hy)
  unfold ComplexForm.exteriorDerivative realToComplexForm Form.exteriorDerivative
  change (extDerivWithin (ComplexForm.inChart (realToComplexForm g A) p) e.target
    (e p)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p) = _
  rw [realToComplexForm_inChart,h]
  rfl

end Manifold
end CannasHarness.Smooth.Ch17CoefficientComparison
