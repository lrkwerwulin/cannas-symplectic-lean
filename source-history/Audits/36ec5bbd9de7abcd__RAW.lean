import CannasHarness.Chapter25ActualHW19SquareHamiltonian

/-! Independent checks of the original ambient conjugation problem and
the trace-identification distinction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator
open scoped CannasHarness.Smooth.Ch25HW19Unitary
open CannasHarness.Smooth CannasHarness.Smooth.Ch25HW19Unitary
open CannasHarness.Smooth.Ch25HW19Rectangular CannasHarness.Smooth.Ch25HW19Square

section
variable {r : Type} [Fintype r] [DecidableEq r]
local notation "M" => Matrix r r ℂ
local notation "W" => Matrix.unitaryGroup r ℂ
local notation "K" => UnitaryModel r

theorem raw_HW19_6_actual_conjugation_and_corrected_positive_trace :
    (∀ (g : W) (A : M), (actualSquareConjugation (ι := r)).action g A = (g:M)*A*(g:M)ᴴ) ∧
    (∀ (A : M) (X : K), (actualSquareConjugation (ι := r)).fundamental X A = (X:M)*A-A*(X:M)) ∧
    (actualSquareConjugation (ι := r)).IsSymplectic (rectStandardSymplectic r r) ∧
    ∃ μ : M → K,
      (∀ A : M, (μ A : M) = (-(Complex.I / 2)) • (A*Aᴴ-Aᴴ*A)) ∧
      (∀ (A : M) (X : K), (traceDual (μ A)) X = (Matrix.trace ((μ A : M)ᴴ * (X:M))).re) ∧
      IsMomentMap (actualSquareConjugation (ι := r)) (rectStandardSymplectic r r)
        (fun A => traceDual (μ A)) :=
  ⟨actualSquareConjugation_value,fun A X => actualSquareConjugation_fundamental X A,actualSquareConjugation_isSymplectic,
    correctedSquareCommutator,correctedSquareCommutator_formula,fun _ _ => rfl,
    homework19_6_corrected_positive_trace_moment⟩

theorem raw_HW19_6_printed_matrix_works_with_other_trace :
    ∃ (L : K →L[ℝ] (K →L[ℝ] ℝ)) (μ : M → K),
      Function.Bijective L ∧
      (∀ X Y : K, L X Y = (Matrix.trace ((X:M)*(Y:M))).re) ∧
      (∀ A : M, (μ A : M) = (Complex.I / 2) • (A*Aᴴ-Aᴴ*A)) ∧
      IsMomentMap (actualSquareConjugation (ι := r)) (rectStandardSymplectic r r)
        (fun A => L (μ A)) := by
  refine ⟨traceWithoutStarDual,printedSquareCommutator,?_,traceWithoutStarDual_apply,
    printedSquareCommutator_formula,homework19_6_printed_with_plain_trace_isMomentMap⟩
  constructor
  · intro X Y h
    change -traceDual X = -traceDual Y at h
    apply traceDual_bijective.1
    exact neg_injective h
  · intro y
    obtain ⟨X,hX⟩ := traceDual_bijective.2 (-y)
    refine ⟨X,?_⟩
    change -(traceDual X) = y
    rw [hX,neg_neg]
end

theorem raw_HW19_6_printed_matrix_fails_in_preceding_positive_trace :
    let M := Matrix (Fin 2) (Fin 2) ℂ
    let K := UnitaryModel (Fin 2)
    ¬ ∃ μ : M → K,
      (∀ A : M, (μ A : M) = (Complex.I / 2) • (A*Aᴴ-Aᴴ*A)) ∧
      IsMomentMap (actualSquareConjugation (ι := Fin 2))
        (rectStandardSymplectic (Fin 2) (Fin 2)) (fun A => traceDual (μ A)) := by
  dsimp only
  rintro ⟨μ,hm,h⟩
  have he : μ = printedSquareCommutator := by
    funext A
    exact Subtype.ext ((hm A).trans (printedSquareCommutator_formula A).symm)
  rw [he] at h
  exact homework19_6_printed_sign_not_moment_for_positive_trace h

#print axioms raw_HW19_6_actual_conjugation_and_corrected_positive_trace
#print axioms raw_HW19_6_printed_matrix_works_with_other_trace
#print axioms raw_HW19_6_printed_matrix_fails_in_preceding_positive_trace
