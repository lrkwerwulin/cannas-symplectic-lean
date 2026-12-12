import CannasHarness.Chapter25ActualHW19UnitaryMoment

/-! Independent literal-scope checks for HW19 (4). The failure of the
printed positive matrix sign and the corrected proof are separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator CannasHarness.Smooth.Ch25HW19Unitary
open CannasHarness.Smooth CannasHarness.Smooth.Ch25HW19Unitary
open CannasHarness.Smooth.Ch25HW19Weights

section
variable {n : Type} [Fintype n] [DecidableEq n]
local notation "S" => Matrix.unitaryGroup n ℂ
local notation "V" => (n → ℂ)
local notation "M" => Matrix n n ℂ
local notation "K" => UnitaryModel n

theorem raw_Homework19_4_native_action_and_corrected_matrix :
    LieGroup 𝓘(ℝ,K) ∞ S ∧
    (∀ (g : S) (z : V), (actualUnitaryNatural (ι := n)).action g z = (g:M) *ᵥ z) ∧
    (actualUnitaryNatural (ι := n)).IsSymplectic (actualComplexStandardSymplectic n) ∧
    ∃ μ : V → K,
      (∀ z : V, (μ z : M) = (-(Complex.I / 2)) • Matrix.vecMulVec z (star z)) ∧
      (∀ (z : V) (X : K), (traceDual (μ z)) X = (Matrix.trace ((μ z : M)ᴴ * (X:M))).re) ∧
      IsMomentMap (actualUnitaryNatural (ι := n)) (actualComplexStandardSymplectic n)
        (fun z => traceDual (μ z)) := by
  exact ⟨inferInstance,actualUnitaryNatural_action,actualUnitaryNatural_isSymplectic,
    matrixRankMoment (-(1/2)),correctedRankMoment_literal,fun _ _ => rfl,
    homework19_4_corrected_positive_trace_moment⟩

theorem raw_Homework19_4_blocks_and_generator (g : S) (z : V) (X : K) :
    vectorRe ((actualUnitaryNatural (ι := n)).action g z) =
      matrixRe (g:M) *ᵥ vectorRe z - matrixIm (g:M) *ᵥ vectorIm z ∧
    vectorIm ((actualUnitaryNatural (ι := n)).action g z) =
      matrixIm (g:M) *ᵥ vectorRe z + matrixRe (g:M) *ᵥ vectorIm z ∧
    (matrixRe (X:M))ᵀ = -matrixRe (X:M) ∧ (matrixIm (X:M))ᵀ = matrixIm (X:M) ∧
    HasDerivAt (fun t : ℝ => (actualUnitaryNatural (ι := n)).action (unitaryExp (t • X)) z)
      ((X:M) *ᵥ z) 0 ∧
    (Matrix.trace ((matrixRankMoment (-(1/2)) z : M)ᴴ * (X:M))).re =
      -(1/2 : ℝ) * (vectorRe z ⬝ᵥ (matrixIm (X:M) *ᵥ vectorRe z)) +
      (vectorIm z ⬝ᵥ (matrixRe (X:M) *ᵥ vectorRe z)) -
      (1/2 : ℝ) * (vectorIm z ⬝ᵥ (matrixIm (X:M) *ᵥ vectorIm z)) := by
  refine ⟨mulVec_real_part (g:M) z,mulVec_imag_part (g:M) z,skew_real_transpose X,
    skew_imag_transpose X,actualUnitaryExp_generates X z,?_⟩
  rw [printedHint_is_corrected_trace]
  exact printedHint_real_formula X z

omit [DecidableEq n] in
theorem raw_Homework19_4_exact_trace_identification :
    ∃ L : K ≃L[ℝ] (K →L[ℝ] ℝ), ∀ X Y : K,
      L X Y = (Matrix.trace ((X:M)ᴴ * (Y:M))).re ∧
      (Matrix.trace ((X:M)ᴴ * (Y:M))).im = 0 :=
  ⟨traceDualEquiv,fun X Y => ⟨rfl,tracePositive_is_real_on_skew X Y⟩⟩
end

/-- No literal positive-rank-one matrix formula can be a moment map for
the original positive trace pairing, already in complex dimension one. -/
theorem raw_Homework19_4_printed_literal_refuted :
    let V := Fin 1 → ℂ
    let K := UnitaryModel (Fin 1)
    let M := Matrix (Fin 1) (Fin 1) ℂ
    ¬ ∃ μ : V → K,
      (∀ z : V, (μ z : M) = (Complex.I / 2) • Matrix.vecMulVec z (star z)) ∧
      IsMomentMap (actualUnitaryNatural (ι := Fin 1)) (actualComplexStandardSymplectic (Fin 1))
        (fun z => traceDual (μ z)) := by
  dsimp only
  rintro ⟨μ,hm,h⟩
  have he : μ = matrixRankMoment (1/2) := by
    funext z
    exact Subtype.ext ((hm z).trans (printedRankMoment_literal z).symm)
  rw [he] at h
  exact homework19_4_printed_positive_sign_not_moment h

#print axioms raw_Homework19_4_native_action_and_corrected_matrix
#print axioms raw_Homework19_4_blocks_and_generator
#print axioms raw_Homework19_4_exact_trace_identification
#print axioms raw_Homework19_4_printed_literal_refuted
