import CannasHarness.CodexAIGCUnnumbered17CompactTopIntegral
import CannasHarness.CodexAIGCUnnumbered17IntegratedAdjoint

/-! Cannas da Silva §17.1: linear integration on the actual smooth top
forms and the partition decomposition of an exact form. -/
set_option autoImplicit false
noncomputable section

open Set MeasureTheory Module
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch17TopFormLinearity

open Ch17TopFormChartIntegral Ch17TopFormPartition Ch17HodgeOverlap
  Ch17CompactTopIntegral Ch17IntegratedAdjoint

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {n k : ℕ}

private theorem chartForm_add (A B : Form E M k) (p : M) :
    Form.inChart (A+B) p = Form.inChart A p + Form.inChart B p := by
  funext y
  ext u
  rfl

private theorem chartForm_smul (r : ℝ) (A : Form E M k) (p : M) :
    Form.inChart (r • A) p = r • Form.inChart A p := by
  funext y
  ext u
  rfl

private theorem chartForm_zero (p : M) :
    Form.inChart (0 : Form E M k) p = 0 := by
  funext y
  ext u
  rfl

/-- Smooth native forms comprise an honest real vector subspace of
the fields used for the text's differential forms. -/
def smoothFormSubmodule (k : ℕ) : Submodule ℝ (Form E M k) where
  carrier := {A | A.IsSmooth}
  zero_mem' := by
    intro p
    rw [chartForm_zero]
    exact contDiffOn_const
  add_mem' := by
    intro A B hA hB p
    rw [chartForm_add]
    exact (hA p).add (hB p)
  smul_mem' := by
    intro r A hA p
    rw [chartForm_smul]
    exact (hA p).const_smul r

abbrev SmoothForms (k : ℕ) := smoothFormSubmodule (E := E) (M := M) k

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Smooth scalar localization as an operation on smooth native forms. -/
def smoothWeightForm (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (A : SmoothForms (E := E) (M := M) k) : SmoothForms (E := E) (M := M) k :=
  ⟨weightForm f A.1, weightForm_isSmooth f hf A.1 A.2⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem extForm_add (A B : Form E M k) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (A+B).exteriorDerivative = A.exteriorDerivative + B.exteriorDerivative := by
  funext p
  let e := chartAt E p
  let s := e.target
  let y := e p
  let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  have hy : y ∈ s := e.map_source (mem_chart_source E p)
  have hs : UniqueDiffWithinAt ℝ s y := e.open_target.uniqueDiffOn y hy
  have h₁ := (hA p).differentiableOn (by simp) y hy
  have h₂ := (hB p).differentiableOn (by simp) y hy
  change (extDerivWithin (Form.inChart (A+B) p) s y).compContinuousLinearMap D =
    (extDerivWithin (Form.inChart A p) s y).compContinuousLinearMap D +
    (extDerivWithin (Form.inChart B p) s y).compContinuousLinearMap D
  rw [chartForm_add, extDerivWithin_add hs h₁ h₂]
  ext u
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem extForm_smul (r : ℝ) (A : Form E M k) :
    (r • A).exteriorDerivative = r • A.exteriorDerivative := by
  funext p
  let e := chartAt E p
  let s := e.target
  let y := e p
  let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  have hy : y ∈ s := e.map_source (mem_chart_source E p)
  have hs : UniqueDiffWithinAt ℝ s y := e.open_target.uniqueDiffOn y hy
  change (extDerivWithin (Form.inChart (r • A) p) s y).compContinuousLinearMap D =
    r • (extDerivWithin (Form.inChart A p) s y).compContinuousLinearMap D
  rw [chartForm_smul, extDerivWithin_smul r _ hs]
  ext u
  rfl

/-- The actual exterior derivative is linear on the smooth form
subspaces with an explicit equality of the output degree. -/
def smoothExteriorDerivative (h : k+1=n) :
    SmoothForms (E := E) (M := M) k →ₗ[ℝ] SmoothForms (E := E) (M := M) n := by
  subst n
  exact
    { toFun := fun A => ⟨A.1.exteriorDerivative, realExteriorDerivative_isSmooth A.1 A.2⟩
      map_add' := fun A B => Subtype.ext (extForm_add A.1 B.1 A.2 B.2)
      map_smul' := fun c A => Subtype.ext (extForm_smul c A.1) }

theorem smoothExteriorDerivative_val (h : k+1=n) (A : SmoothForms (E := E) (M := M) k) :
    (smoothExteriorDerivative h A).1 = regradeForm h A.1.exteriorDerivative := by
  subst n
  rfl

variable {ι : Type*} [Fintype ι]

/-- The pointwise sum of the native, localized forms is exactly the
original form; this is not a claim merely about coefficients or integrals. -/
theorem smoothWeightForm_sum (P : FiniteChartCutoffs ι E M)
    (A : SmoothForms (E := E) (M := M) k) :
    (∑ i, smoothWeightForm (P.weight i) (P.smooth i) A) = A := by
  apply Subtype.ext
  funext x
  rw [Submodule.coe_sum, Finset.sum_apply]
  change (∑ i, P.weight i x • A.1 x) = A.1 x
  rw [← Finset.sum_smul, P.total, one_smul]

/-- To prove Stokes for a partition it suffices to integrate the exact
derivatives of the localized forms `d(ρᵢη)`, not `ρᵢ⋅dη`. -/
theorem smoothExteriorDerivative_sum_weighted (h : k+1=n) (P : FiniteChartCutoffs ι E M)
    (A : SmoothForms (E := E) (M := M) k) :
    (∑ i, smoothExteriorDerivative h (smoothWeightForm (P.weight i) (P.smooth i) A)) =
      smoothExteriorDerivative h A := by
  rw [← map_sum, smoothWeightForm_sum]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem topCoeff_add (b : Basis (Fin n) ℝ E) (A B : Form E M n)
    (p : M) (y : E) :
    topFormCoefficient b (A+B) p y = topFormCoefficient b A p y + topFormCoefficient b B p y := by
  unfold topFormCoefficient
  rw [chartForm_add]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem topCoeff_smul (b : Basis (Fin n) ℝ E) (r : ℝ) (A : Form E M n)
    (p : M) (y : E) :
    topFormCoefficient b (r • A) p y = r • topFormCoefficient b A p y := by
  unfold topFormCoefficient
  rw [chartForm_smul]
  rfl

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Linearity for any particular partition, with the integrability of
all localized coefficients coming from actual smooth compact support. -/
def finiteTopIntegralLinear (b : Basis (Fin n) ℝ E) (P : FiniteChartCutoffs ι E M) :
    SmoothForms (E := E) (M := M) n →ₗ[ℝ] ℝ where
  toFun A := finiteTopIntegral μ b A.1 P
  map_add' A B := by
    unfold finiteTopIntegral topFormChartIntegral
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h₁ := weighted_fullChart_integrable μ b A.1 A.2 (P.center i) (P.weight i)
      (P.smooth i) (P.compact i) (P.subordinate i)
    have h₂ := weighted_fullChart_integrable μ b B.1 B.2 (P.center i) (P.weight i)
      (P.smooth i) (P.compact i) (P.subordinate i)
    rw [← integral_add h₁ h₂]
    congr 1
    funext y
    simp only [topFormCoefficient_weight]
    change P.weight i ((chartAt E (P.center i)).symm y) *
        topFormCoefficient b (A.1+B.1) (P.center i) y = _
    rw [topCoeff_add, mul_add]
  map_smul' r A := by
    unfold finiteTopIntegral topFormChartIntegral
    change (∑ i, ∫ y in (chartAt E (P.center i)).target,
      topFormCoefficient b (weightForm (P.weight i) (r • A.1)) (P.center i) y ∂μ) =
      r • ∑ i, ∫ y in (chartAt E (P.center i)).target,
        topFormCoefficient b (weightForm (P.weight i) A.1) (P.center i) y ∂μ
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_smul]
    congr 1
    funext y
    change topFormCoefficient b (weightForm (P.weight i) (r • A.1)) (P.center i) y =
      r • topFormCoefficient b (weightForm (P.weight i) A.1) (P.center i) y
    simp only [topFormCoefficient_weight, topCoeff_smul, smul_eq_mul]
    ring

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- The canonical compact-manifold integral, now a linear functional
on the smooth top-form subspace. -/
def compactTopIntegralLinear (b : Basis (Fin n) ℝ E) :
    SmoothForms (E := E) (M := M) n →ₗ[ℝ] ℝ :=
  finiteTopIntegralLinear μ b (compactChartCutoffs (E := E) (M := M)).2

theorem compactTopIntegralLinear_apply (b : Basis (Fin n) ℝ E)
    (A : SmoothForms (E := E) (M := M) n) :
    compactTopIntegralLinear μ b A = compactTopIntegral μ b A.1 :=
  rfl

/-- An algebraic extension permits use of the pre-existing Stokes
interface on all native fields. Only its restriction to smooth forms
is the actual integral, and only this restriction is canonical. -/
def compactTopIntegralExtension (b : Basis (Fin n) ℝ E) : TopFormIntegral E M n :=
  Classical.choose (compactTopIntegralLinear (M := M) μ b).exists_extend

theorem compactTopIntegralExtension_apply_of_smooth (b : Basis (Fin n) ℝ E)
    (A : Form E M n) (hA : A.IsSmooth) :
    compactTopIntegralExtension μ b A = compactTopIntegral μ b A := by
  have h := Classical.choose_spec (compactTopIntegralLinear (M := M) μ b).exists_extend
  exact DFunLike.congr_fun h ⟨A, hA⟩

theorem compactTopIntegral_derivative_sum_weighted (b : Basis (Fin n) ℝ E) (h : k+1=n)
    (P : FiniteChartCutoffs ι E M) (A : SmoothForms (E := E) (M := M) k) :
    compactTopIntegral μ b (regradeForm h A.1.exteriorDerivative) =
      ∑ i, compactTopIntegral μ b
        (regradeForm h (weightForm (P.weight i) A.1).exteriorDerivative) := by
  have he : compactTopIntegralLinear μ b (smoothExteriorDerivative h A) =
      ∑ i, compactTopIntegralLinear μ b (smoothExteriorDerivative h
        (smoothWeightForm (P.weight i) (P.smooth i) A)) := by
    rw [← map_sum, smoothExteriorDerivative_sum_weighted]
  simpa only [compactTopIntegralLinear_apply, smoothExteriorDerivative_val, smoothWeightForm] using he

#print axioms smoothFormSubmodule
#print axioms smoothWeightForm
#print axioms smoothExteriorDerivative
#print axioms smoothExteriorDerivative_val
#print axioms smoothWeightForm_sum
#print axioms smoothExteriorDerivative_sum_weighted
#print axioms finiteTopIntegralLinear
#print axioms compactTopIntegralLinear
#print axioms compactTopIntegralExtension_apply_of_smooth
#print axioms compactTopIntegral_derivative_sum_weighted

end CannasHarness.Smooth.Ch17TopFormLinearity
