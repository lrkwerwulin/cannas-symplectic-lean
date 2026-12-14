import CannasHarness.HW20ActualRowRestrictedRadical
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.Trace

/-! True fixed-unitary tangent maps and pointwise invariance of the
actual restricted HW20(1) form. The quotient projection is unchanged
and its genuine differential intertwines these exact tangent maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

noncomputable section
open Function Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowRestrictedInvariant

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowActionSliceJet
open CannasHarness.Smooth.HW20ActualRowOrbitWindow
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientProjection
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowRestrictedForm

theorem nativeRowTwoForm_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α β : F [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ u v : F, α ![u,v] = β ![u,v]) : α = β := by
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : (![w 0,w 1] : Fin 2 → F) = w := by
    funext i
    fin_cases i <;> rfl
  rw [← hw]
  exact h (w 0) (w 1)

theorem nativeRowTwoForm_comp_eval {F K : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (α : K [⋀^Fin 2]→L[ℝ] ℝ) (L : F →L[ℝ] K) (u v : F) :
    (α.compContinuousLinearMap L) ![u,v] = α ![L u,L v] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "G" => Matrix.unitaryGroup ι ℂ
local notation "M" => ActualRowFixedModel ι κ
local notation "R" => Matrix ι κ ℂ
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IR" => (𝓘(ℝ,R))
local notation "IQ" => (𝓘(ℝ,E))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ
local instance quotientCharted : ChartedSpace E Q := actualRowOrbitChartedSpace ι κ

/-- Genuine fixed-unitary differential in the original two native row
tangent spaces, which have the same fixed model. -/
def actualRowTranslateDifferential (g : G) (A : Z) : M →L[ℝ] M :=
  mfderiv IM IM (actualRowTranslate g : Z → Z) A

/-- Actual ambient image of the genuine fixed-unitary differential,
from differentiating the literal native inclusion/left-action square. -/
theorem actualRowTranslateDifferential_matrix (g : G) (A : Z) (v : M) :
    actualRowInclusionDifferential (actualRowTranslate g A) (actualRowTranslateDifferential g A v) =
      g.val * actualRowInclusionDifferential A v := by
  let f : Z → Z := actualRowTranslate g
  let L : R →L[ℝ] R := actualUnitaryLeftRowBilinear g.val
  have hf : MDifferentiableAt IM IM f A :=
    ((actualRowTranslate_smooth g) A).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt IM IR (Subtype.val : Z → R) (f A) :=
    (actualRowInclusion_hasMFDerivAt (f A)).mdifferentiableAt
  have hA : MDifferentiableAt IM IR (Subtype.val : Z → R) A :=
    (actualRowInclusion_hasMFDerivAt A).mdifferentiableAt
  have hEq : (Subtype.val : Z → R) ∘ f = L ∘ (Subtype.val : Z → R) := rfl
  have h1 := mfderiv_comp A hi hf
  have h2 := mfderiv_comp A L.mdifferentiableAt hA
  rw [hEq,h2,L.mfderiv_eq] at h1
  exact congrArg (fun D : M →L[ℝ] R ↦ D v) h1.symm

/-- The signed standard matrix pairing is unchanged by genuine unitary
left multiplication, by the literal trace and gᴴg=I. -/
theorem actualRectangularStandardForm_unitary_left (g : G) (U V : R) :
    actualRectangularStandardForm ι κ ![g.val * U,g.val * V] =
      actualRectangularStandardForm ι κ ![U,V] := by
  have hg : g.valᴴ * g.val = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp g.property
  rw [actualRectangularStandardForm_trace,actualRectangularStandardForm_trace]
  congr 1
  calc
    Matrix.trace ((g.val * V) * (g.val * U)ᴴ) =
      Matrix.trace (g.val * (V * Uᴴ) * g.valᴴ) := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = Matrix.trace (g.valᴴ * g.val * (V * Uᴴ)) := Matrix.trace_mul_cycle _ _ _
    _ = Matrix.trace (V * Uᴴ) := by rw [hg,Matrix.one_mul]

/-- True pointwise native pullback invariance for each fixed unitary. -/
theorem actualRowRestrictedTwoForm_translate (g : G) (A : Z) (u v : M) :
    actualRowRestrictedTwoForm (actualRowTranslate g A)
      ![actualRowTranslateDifferential g A u,actualRowTranslateDifferential g A v] =
      actualRowRestrictedTwoForm A ![u,v] := by
  rw [actualRowRestrictedTwoForm_eval,actualRowRestrictedTwoForm_eval,
    actualRowTranslateDifferential_matrix,actualRowTranslateDifferential_matrix,
    actualRectangularStandardForm_unitary_left]

/-- Bundled equality of the true pointwise alternating pullback. -/
theorem actualRowRestrictedTwoForm_translate_pullback (g : G) (A : Z) :
    (actualRowRestrictedTwoForm (actualRowTranslate g A)).compContinuousLinearMap
      (actualRowTranslateDifferential g A) = actualRowRestrictedTwoForm A := by
  apply nativeRowTwoForm_ext
  intro u v
  rw [nativeRowTwoForm_comp_eval,actualRowRestrictedTwoForm_translate]

theorem actualRowOrbitProject_translate (g : G) (A : Z) :
    actualRowOrbitProject (actualRowTranslate g A) = actualRowOrbitProject A :=
  ((actualRowOrbitProject_eq_iff A (actualRowTranslate g A)).mpr ⟨g,rfl⟩).symm

/-- Differentiate the existing actual quotient-map invariance. -/
theorem actualRowQuotientDifferential_translate (g : G) (A : Z) :
    (actualRowQuotientDifferential (actualRowTranslate g A)).comp (actualRowTranslateDifferential g A) =
      actualRowQuotientDifferential A := by
  let f : Z → Z := actualRowTranslate g
  let P : Z → Q := actualRowOrbitProject
  have hf : MDifferentiableAt IM IM f A :=
    ((actualRowTranslate_smooth g) A).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt IM IQ P (f A) :=
    (actualRowQuotientProject_smooth (f A)).mdifferentiableAt (by simp)
  have he : P ∘ f = P := funext (actualRowOrbitProject_translate g)
  calc
    _ = mfderiv IM IQ (P ∘ f) A := (mfderiv_comp A hp hf).symm
    _ = _ := by
      change mfderiv IM IQ (P ∘ f) A = mfderiv IM IQ P A
      rw [he]

#print axioms actualRowTranslateDifferential
#print axioms actualRowTranslateDifferential_matrix
#print axioms actualRectangularStandardForm_unitary_left
#print axioms actualRowRestrictedTwoForm_translate
#print axioms actualRowRestrictedTwoForm_translate_pullback
#print axioms actualRowOrbitProject_translate
#print axioms actualRowQuotientDifferential_translate
end CannasHarness.Smooth.HW20ActualRowRestrictedInvariant
