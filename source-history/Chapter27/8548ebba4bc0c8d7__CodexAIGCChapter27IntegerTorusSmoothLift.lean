import CannasHarness.CodexAIGCChapter27PeriodOneTorusLieGroup

/-! Cannas da Silva §27.1, January 2006, p.169/PDF177:b006–b007.
The original descended integer matrix is a genuine smooth torus
homomorphism in the verified preferred Lie atlases. The actual manifold
derivative at the identity is the printed real representative matrix. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace CannasHarness.Smooth.Ch27IntegerTorusSmoothLift

open Ch27IntegerTorus Ch27TorusNativeOneParameter

/-- The exact descended integer-matrix map on the multiplicatively
written actual period-one quotient groups. -/
def matrixTorusGroupHom {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    PeriodOneGroup n →* PeriodOneGroup m where
  toFun a := Multiplicative.ofAdd (matrixTorusHom A a.toAdd)
  map_one' := (matrixTorusHom A).map_zero
  map_mul' a b := (matrixTorusHom A).map_add a.toAdd b.toAdd

theorem matrixTorusGroupHom_continuous {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    Continuous (matrixTorusGroupHom A) := by
  change Continuous (matrixTorusHom A)
  exact matrixTorusHom_continuous A

/-- In the preferred charts centered at a and its actual image,
this is the ordinary coordinate expression of the original map. -/
def matrixTorusPreferredCoordinates {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (a : PeriodOneGroup n) (x : TorusVector n) : TorusVector m :=
  (torusTranslatedQuotient (matrixTorusGroupHom A a)).symm
    (matrixTorusGroupHom A (torusTranslatedQuotient a x))

/-- The true translations cancel in preferred coordinates, recovering
the earlier checked centered representative without choosing another
lift or changing the period normalization. -/
theorem matrixTorusPreferredCoordinates_eq_centered {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (a : PeriodOneGroup n) :
    matrixTorusPreferredCoordinates A a =
      fun x ↦ (centeredQuotient m).symm (matrixTorusHom A (centeredQuotient n x)) := by
  funext x
  change (centeredQuotient m).symm
      ((matrixTorusGroupHom A a)⁻¹ * matrixTorusGroupHom A (torusTranslatedQuotient a x)) =
    (centeredQuotient m).symm (matrixTorusHom A (centeredQuotient n x))
  rw [torusTranslatedQuotient_apply,map_mul,inv_mul_cancel_left]
  change ((centeredQuotient m).symm (matrixTorusHom A (quotientCoordinates x)) : TorusVector m) =
    (centeredQuotient m).symm (matrixTorusHom A (quotientCoordinates x))
  rfl

/-- In each preferred source/output chart pair, the native matrix map
agrees with the literal real matrix near the preferred origin. -/
theorem matrixTorusPreferredCoordinates_eventuallyEq {n m : ℕ}
    (A : Fin m → Fin n → ℤ) (a : PeriodOneGroup n) :
    matrixTorusPreferredCoordinates A a =ᶠ[𝓝 (0 : TorusVector n)] matrixLinearCLM A := by
  rw [matrixTorusPreferredCoordinates_eq_centered]
  exact matrixTorusHom_centered_eventuallyEq A

private theorem torusTranslatedQuotient_symm_center {n : ℕ} (a : PeriodOneGroup n) :
    (torusTranslatedQuotient a).symm a = 0 := by
  have h0 : (0 : TorusVector n) ∈ (torusTranslatedQuotient a).source := by
    rw [torusTranslatedQuotient_source]
    exact zero_mem_centeredQuotient_source n
  have h := (torusTranslatedQuotient a).left_inv h0
  rwa [torusTranslatedQuotient_zero] at h

/-- The actual integer torus group homomorphism is globally smooth
in the precise preferred source and target atlases. -/
theorem matrixTorusGroupHom_contMDiff {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorusChartedSpace m
    ContMDiff 𝓘(ℝ,TorusVector n) 𝓘(ℝ,TorusVector m) ∞ (matrixTorusGroupHom A) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorusChartedSpace m
  intro a
  refine contMDiffAt_iff.mpr ⟨(matrixTorusGroupHom_continuous A).continuousAt,?_⟩
  change ContDiffWithinAt ℝ ∞ (matrixTorusPreferredCoordinates A a)
    (range 𝓘(ℝ,TorusVector n)) ((torusTranslatedQuotient a).symm a)
  rw [torusTranslatedQuotient_symm_center]
  have h : ContDiffAt ℝ ∞ (matrixLinearCLM A) (0 : TorusVector n) :=
    (matrixLinearCLM A).contDiff.contDiffAt
  exact (h.congr_of_eventuallyEq (matrixTorusPreferredCoordinates_eventuallyEq A a)).contDiffWithinAt

/-- Actual manifold differentiation in these same preferred torus
charts, using the already checked ordinary centered matrix derivative. -/
theorem matrixTorusGroupHom_hasMFDerivAt {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (a : PeriodOneGroup n) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorusChartedSpace m
    HasMFDerivAt 𝓘(ℝ,TorusVector n) 𝓘(ℝ,TorusVector m) (matrixTorusGroupHom A) a
      (matrixLinearCLM A) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorusChartedSpace m
  refine ⟨(matrixTorusGroupHom_continuous A).continuousAt,?_⟩
  change HasFDerivWithinAt (matrixTorusPreferredCoordinates A a) (matrixLinearCLM A)
    (range 𝓘(ℝ,TorusVector n)) ((torusTranslatedQuotient a).symm a)
  rw [torusTranslatedQuotient_symm_center,matrixTorusPreferredCoordinates_eq_centered]
  exact (matrixTorusHom_centered_hasFDerivAt A).hasFDerivWithinAt

/-- The derivative at the unit used in the chapter's transpose
formula is exactly the given finite real matrix. -/
theorem matrixTorusGroupHom_mfderiv_one {n m : ℕ} (A : Fin m → Fin n → ℤ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorusChartedSpace m
    (show TorusVector n →L[ℝ] TorusVector m from
      mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,TorusVector m)
        (matrixTorusGroupHom A) (1 : PeriodOneGroup n)) = matrixLinearCLM A := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorusChartedSpace m
  exact (matrixTorusGroupHom_hasMFDerivAt A (1 : PeriodOneGroup n)).mfderiv

end CannasHarness.Smooth.Ch27IntegerTorusSmoothLift
