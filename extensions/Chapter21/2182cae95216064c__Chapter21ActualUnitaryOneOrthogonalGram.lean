import CannasHarness.Chapter21ActualUnitaryOneNativeCircle
import CannasHarness.Chapter21ActualOrthogonalLieGroup

/-! Cannas §21.2 p136 b003. Smooth realification from the literal complex
singleton unitary group to the positive open sheet of the actual real
orthogonal group with its independently built Gram atlas. This is not
a new chart on SO(2) transported from the circle. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Set Function Matrix Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualUnitaryOneOrthogonalGram
open CannasHarness.Chapter21ActualUnitaryOneCircle
open CannasHarness.Chapter21ActualUnitaryOneNativeCircle
open CannasHarness.Chapter21ActualOrthogonalSignSheets
open CannasHarness.Chapter21ActualOrthogonalGramChart
open CannasHarness.Chapter21ActualOrthogonalGramAtlas
open CannasHarness.Chapter21ActualOrthogonalLieGroup
open CannasHarness.Chapter29LiteralBookCylinderSphere (BookUnitPhase bookPhase_norm)
open CannasHarness.Chapter29LiteralBookSphereNativePhase
  (bookNativeUnitPhaseChartedSpace bookNativeUnitPhase_val_contMDiff)
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
  (bookUnitize bookUnitizeValue bookUnitizeValue_of_ne)
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters (bookNativeUnitize_contMDiffAt)

abbrev RealMat2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev Orthogonal2 := ↥(Matrix.orthogonalGroup (Fin 2) ℝ)
abbrev GramModel2 := GramSkew (ι := Fin 2)
local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,RealMat2)
local notation "IO" => 𝓘(ℝ,GramModel2)

attribute [local instance] unitaryOneNativeChartedSpace unitaryOne_isManifold
  nativeOrthogonalChartedSpace nativeOrthogonal_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace

/-- The determinant +1 sheet of the original O(2), with the inherited
open-submanifold charts from the already verified native O(2). -/
def positiveOrthogonalTwo : TopologicalSpace.Opens Orthogonal2 :=
  ⟨positiveSheet,positiveSheet_clopen.2⟩

def planarMatrix (z : ℂ) : RealMat2 := !![z.re, -z.im; z.im, z.re]

def planarFirstColumn (A : RealMat2) : ℂ := ⟨A 0 0,A 1 0⟩

private def planarMatrixLinear : ℂ →L[ℝ] RealMat2 :=
  (show ℂ →ₗ[ℝ] RealMat2 from
    { toFun := planarMatrix
      map_add' := by
        intro z w
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [planarMatrix,Complex.add_re,Complex.add_im]
        exact add_comm _ _
      map_smul' := by
        intro c z
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;> simp [planarMatrix] }).toContinuousLinearMap

private def planarFirstColumnLinear : RealMat2 →L[ℝ] ℂ :=
  (show RealMat2 →ₗ[ℝ] ℂ from
    { toFun := planarFirstColumn
      map_add' := fun _ _ => Complex.ext rfl rfl
      map_smul' := by
        intro a R
        apply Complex.ext <;> simp [planarFirstColumn] }).toContinuousLinearMap

/-- Use the literal special-orthogonal membership criterion, then the
actual inclusion into the full orthogonal matrix group. -/
def phaseAsPositiveOrthogonalTwo (u : BookUnitPhase) : positiveOrthogonalTwo := by
  let R : Matrix.specialOrthogonalGroup (Fin 2) ℝ := ⟨planarMatrix u.val, by
    rw [planarMatrix,Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
    refine ⟨rfl,rfl,?_⟩
    have h : Complex.normSq u.val = 1 := by
      rw [Complex.normSq_eq_norm_sq,bookPhase_norm u,one_pow]
    change u.val.re * u.val.re + u.val.im * u.val.im = 1 at h
    nlinarith⟩
  exact ⟨includeSO R,includeSO_det R⟩

def unitaryOneRealification (A : U1) : positiveOrthogonalTwo :=
  phaseAsPositiveOrthogonalTwo (actualUnitaryOneCircle A)

theorem unitaryOneRealification_matrix (A : U1) :
    (unitaryOneRealification A).val.val =
      !![(entry A.val).re, -(entry A.val).im; (entry A.val).im, (entry A.val).re] := rfl

private theorem positiveOrthogonalTwo_column_norm (R : positiveOrthogonalTwo) :
    ‖planarFirstColumn R.val.val‖ = 1 := by
  let P := toSO R.val (show R.val.val.det = 1 from R.property)
  obtain ⟨_,h₀,h₁⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp P.property
  change R.val.val 0 1 = - R.val.val 1 0 at h₀
  have hn : Complex.normSq (planarFirstColumn R.val.val) = 1 := by
    change R.val.val 0 0 * R.val.val 0 0 + R.val.val 1 0 * R.val.val 1 0 = 1
    change R.val.val 0 0 ^ 2 + R.val.val 0 1 ^ 2 = 1 at h₁
    rw [h₀] at h₁
    nlinarith only [h₁]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [← Complex.normSq_eq_norm_sq,hn,one_pow])

/-- The reverse map reads the first column of the very same real matrix. -/
def phaseOfPositiveOrthogonalTwo (R : positiveOrthogonalTwo) : BookUnitPhase :=
  ⟨planarFirstColumn R.val.val,mem_sphere_zero_iff_norm.mpr (positiveOrthogonalTwo_column_norm R)⟩

def unitaryOneRealificationInverse (R : positiveOrthogonalTwo) : U1 :=
  actualUnitaryOneCircle.symm (phaseOfPositiveOrthogonalTwo R)

theorem unitaryOneRealificationInverse_matrix (R : positiveOrthogonalTwo) :
    (unitaryOneRealificationInverse R).val =
      matrixOf ⟨R.val.val 0 0,R.val.val 1 0⟩ := rfl

private theorem phaseOfRealification (A : U1) :
    phaseOfPositiveOrthogonalTwo (unitaryOneRealification A) =
      actualUnitaryOneCircle A := Subtype.ext (Complex.ext rfl rfl)

theorem unitaryOneRealification_left_inv (A : U1) :
    unitaryOneRealificationInverse (unitaryOneRealification A) = A := by
  rw [unitaryOneRealificationInverse,phaseOfRealification,actualUnitaryOneCircle.symm_apply_apply]

private theorem planarMatrix_column_of_positive (R : positiveOrthogonalTwo) :
    planarMatrix (planarFirstColumn R.val.val) = R.val.val := by
  let P := toSO R.val (show R.val.val.det = 1 from R.property)
  obtain ⟨hD,hN,_⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp P.property
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact hN.symm
  · rfl
  · exact hD

theorem unitaryOneRealification_right_inv (R : positiveOrthogonalTwo) :
    unitaryOneRealification (unitaryOneRealificationInverse R) = R := by
  apply Subtype.ext
  apply Subtype.ext
  change planarMatrix (actualUnitaryOneCircle
    (actualUnitaryOneCircle.symm (phaseOfPositiveOrthogonalTwo R))).val = R.val.val
  rw [actualUnitaryOneCircle.apply_symm_apply]
  exact planarMatrix_column_of_positive R

/-- Forward smoothness uses the checked, nontransported O(2) atlas and
its actual ambient-corestriction theorem. Then restrict to its open sheet. -/
theorem unitaryOneRealification_contMDiff :
    ContMDiff IP IO ∞ unitaryOneRealification := by
  apply (ContMDiff.subtypeVal_comp_iff positiveOrthogonalTwo unitaryOneRealification).mp
  apply nativeOrthogonal_smooth_of_matrix IP
  change ContMDiff IP IR ∞ ((planarMatrixLinear : ℂ → RealMat2) ∘
    (Subtype.val ∘ actualUnitaryOneCircle))
  exact planarMatrixLinear.contDiff.contMDiff.comp
    (bookNativeUnitPhase_val_contMDiff.comp unitaryOneCircle_contMDiff)

/-- Reverse smoothness uses the actual Gram inclusion, linear first column
and the previously certified phase normalization restricted to norm one. -/
theorem unitaryOneRealificationInverse_contMDiff :
    ContMDiff IO IP ∞ unitaryOneRealificationInverse := by
  let c := fun R : positiveOrthogonalTwo => planarFirstColumn R.val.val
  have hO : ContMDiff IO IR ∞ (fun R : positiveOrthogonalTwo => R.val.val) :=
    nativeOrthogonal_inclusion_smooth.comp (contMDiff_subtype_val (U := positiveOrthogonalTwo))
  have hc : ContMDiff IO IC ∞ c := by
    change ContMDiff IO IC ∞ ((planarFirstColumnLinear : RealMat2 → ℂ) ∘
      (fun R : positiveOrthogonalTwo => R.val.val))
    exact planarFirstColumnLinear.contDiff.contMDiff.comp hO
  have hn (R : positiveOrthogonalTwo) : c R ≠ 0 :=
    norm_ne_zero_iff.mp ((positiveOrthogonalTwo_column_norm R).trans_ne one_ne_zero)
  have hp : ContMDiff IO IP ∞ (bookUnitize ∘ c) := fun R =>
    (bookNativeUnitize_contMDiffAt (c R) (hn R)).comp R hc.contMDiffAt
  have he : bookUnitize ∘ c = phaseOfPositiveOrthogonalTwo := by
    funext R
    apply Subtype.ext
    change bookUnitizeValue (c R) = c R
    rw [bookUnitizeValue_of_ne (hn R),positiveOrthogonalTwo_column_norm R,Complex.ofReal_one,div_one]
  exact unitaryOneCircle_inverse_contMDiff.comp (he ▸ hp)

/-- Diffeomorphism to the det+1 open sheet of the independently checked
native orthogonal group. No claim comparing older optional SO(2) atlases. -/
def unitaryOnePositiveOrthogonalDiffeomorph :
    U1 ≃ₘ⟮IP,IO⟯ positiveOrthogonalTwo where
  toEquiv :=
    { toFun := unitaryOneRealification
      invFun := unitaryOneRealificationInverse
      left_inv := unitaryOneRealification_left_inv
      right_inv := unitaryOneRealification_right_inv }
  contMDiff_toFun := unitaryOneRealification_contMDiff
  contMDiff_invFun := unitaryOneRealificationInverse_contMDiff

#print axioms unitaryOneRealification_matrix
#print axioms unitaryOneRealificationInverse_matrix
#print axioms unitaryOneRealification_left_inv
#print axioms unitaryOneRealification_right_inv
#print axioms unitaryOneRealification_contMDiff
#print axioms unitaryOneRealificationInverse_contMDiff
#print axioms unitaryOnePositiveOrthogonalDiffeomorph
end CannasHarness.Chapter21ActualUnitaryOneOrthogonalGram
