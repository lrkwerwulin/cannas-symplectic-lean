import CannasHarness.CodexAIGCUnnumbered15GlobalPointwise

/-! Source-only draft, Cannas §17.2. Do not use before independent Lean verification.
In total degree one only, compute the unique existing type component explicitly.
This does not replace the arbitrary-degree smooth section decomposition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch17DolbeaultOneProjection
open Ch15GlobalPointwise

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual pullback on the single complex-valued covector slot. -/
def complexJstarOne (J : AlmostComplexStructure E M) (A : ComplexForm E M 1) :
    ComplexForm E M 1 :=
  fun p => (A p).compContinuousLinearMap (J.endomorphism p)

private theorem oneTuple_eq {V : Type*} (v : Fin 1 → V) : ![v 0] = v := by
  funext i
  fin_cases i
  rfl

private theorem complexOne_apply_neg (B : E [⋀^Fin 1]→L[ℝ] ℂ) (v : E) :
    B ![-v] = -B ![v] := by
  let L : (E →L[ℝ] ℂ) ≃ₗᵢ[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)
  obtain ⟨f,rfl⟩ := L.surjective B
  exact map_neg f v

theorem complexJstarOne_apply (J : AlmostComplexStructure E M)
    (A : ComplexForm E M 1) (p : M) (u : TangentSpace 𝓘(ℝ,E) p) :
    complexJstarOne J A p ![u] = A p ![J.endomorphism p u] := by
  apply congrArg (A p)
  funext i
  fin_cases i
  rfl

theorem complexJstarOne_square (J : AlmostComplexStructure E M) (A : ComplexForm E M 1) :
    complexJstarOne J (complexJstarOne J A) = -A := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rw [← oneTuple_eq v,complexJstarOne_apply,complexJstarOne_apply,J.square_neg]
  exact complexOne_apply_neg (E := E) (A p) (v 0)

/-- The explicit (-i)-eigenprojection in total degree one. -/
def projectZeroOne (J : AlmostComplexStructure E M) (A : ComplexForm E M 1) :
    ComplexForm E M 1 :=
  (2 : ℂ)⁻¹ • (A + Complex.I • complexJstarOne J A)

/-- The explicit (+i)-eigenprojection in total degree one. -/
def projectOneZero (J : AlmostComplexStructure E M) (A : ComplexForm E M 1) :
    ComplexForm E M 1 :=
  (2 : ℂ)⁻¹ • (A - Complex.I • complexJstarOne J A)

theorem projectZeroOne_apply (J : AlmostComplexStructure E M)
    (A : ComplexForm E M 1) (p : M) (v : TangentSpace 𝓘(ℝ,E) p) :
    projectZeroOne J A p ![v] = (A p ![v] + Complex.I * A p ![J.endomorphism p v]) / 2 := by
  change (2 : ℂ)⁻¹ * (A p ![v] + Complex.I * complexJstarOne J A p ![v]) = _
  rw [complexJstarOne_apply]
  ring

theorem projectOneZero_apply (J : AlmostComplexStructure E M)
    (A : ComplexForm E M 1) (p : M) (v : TangentSpace 𝓘(ℝ,E) p) :
    projectOneZero J A p ![v] = (A p ![v] - Complex.I * A p ![J.endomorphism p v]) / 2 := by
  change (2 : ℂ)⁻¹ * (A p ![v] - Complex.I * complexJstarOne J A p ![v]) = _
  rw [complexJstarOne_apply]
  ring

private theorem complexOne_hasBidegree_of_applyJ (J : AlmostComplexStructure E M)
    (r s : ℕ) (h : r+s=1) (A : ComplexForm E M 1)
    (hA : ∀ p (u : TangentSpace 𝓘(ℝ,E) p),
      A p ![J.endomorphism p u] = Complex.I * ((r : ℂ)-(s : ℂ)) * A p ![u]) :
    A.HasBidegree J r s := by
  refine ⟨h, fun p v => ?_⟩
  rw [Fin.sum_univ_one]
  have hv : Function.update v 0 (J.endomorphism p (v 0)) = ![J.endomorphism p (v 0)] := by
    funext i
    fin_cases i
    simp
  rw [hv,hA p (v 0),oneTuple_eq v]

theorem projectZeroOne_hasBidegree (J : AlmostComplexStructure E M) (A : ComplexForm E M 1) :
    (projectZeroOne J A).HasBidegree J 0 1 := by
  apply complexOne_hasBidegree_of_applyJ J 0 1 rfl
  intro p v
  simp only [projectZeroOne_apply,J.square_neg,complexOne_apply_neg,Nat.cast_zero,
    Nat.cast_one,zero_sub]
  linear_combination ((A p ![J.endomorphism p v]) / 2) * Complex.I_mul_I

theorem projectOneZero_hasBidegree (J : AlmostComplexStructure E M) (A : ComplexForm E M 1) :
    (projectOneZero J A).HasBidegree J 1 0 := by
  apply complexOne_hasBidegree_of_applyJ J 1 0 rfl
  intro p v
  simp only [projectOneZero_apply,J.square_neg,complexOne_apply_neg,Nat.cast_zero,
    Nat.cast_one,sub_zero]
  linear_combination ((A p ![J.endomorphism p v]) / 2) * Complex.I_mul_I

theorem projectZeroOne_add_projectOneZero (J : AlmostComplexStructure E M) (A : ComplexForm E M 1) :
    projectZeroOne J A + projectOneZero J A = A := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change projectZeroOne J A p v + projectOneZero J A p v = A p v
  rw [← oneTuple_eq v,projectZeroOne_apply,projectOneZero_apply]
  ring

theorem isComponent_zeroOne_iff_eq (J : AlmostComplexStructure E M) (A B : ComplexForm E M 1) :
    A.IsComponent J (0 : Fin 2) B ↔ B = projectZeroOne J A := by
  have h : A.IsComponent J (0 : Fin 2) (projectZeroOne J A) :=
    (complexForm_twoComponents J (0 : Fin 2) (1 : Fin 2) (by decide)
      (projectZeroOne_hasBidegree J A) (projectOneZero_hasBidegree J A)
      (projectZeroOne_add_projectOneZero J A).symm).1
  exact ⟨fun hB => complexForm_isComponent_unique J hB h,fun hB => hB ▸ h⟩

/-- On zero-forms the exact pre-existing Dolbeault relation is projection
of the actual chartwise exterior derivative, not an independently defined operator. -/
theorem isDelBar_zero_iff_projectZeroOne (J : AlmostComplexStructure E M)
    (f : ComplexForm E M 0) (B : ComplexForm E M 1) :
    IsDelBar (r := 0) (s := 0) J f B ↔
      B = projectZeroOne J (ComplexForm.exteriorDerivative f) :=
  isComponent_zeroOne_iff_eq J (ComplexForm.exteriorDerivative f) B

end CannasHarness.Smooth.Ch17DolbeaultOneProjection
