import CannasHarness.Chapter25ActualSL2RMatrixKillingSigns

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CannasHarness.Smooth.Ch25SL2R
namespace CannasHarness.Independent.Ch25SL2R

private abbrev M := Matrix (Fin 2) (Fin 2) ℝ
private abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℝ
private abbrev T := ↥(LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℝ ℝ))

theorem literal_SL2R_no_positive_invariant_pairing :
    ¬ ∃ B : T →ₗ[ℝ] T →ₗ[ℝ] ℝ,
      (∀ X : T, X ≠ 0 → 0 < B X X) ∧
      (∀ (g : G) (X Y X' Y' : T),
        X'.val = g.val*X.val*(g⁻¹).val →
        Y'.val = g.val*Y.val*(g⁻¹).val →
        B X' Y' = B X Y) := by
  rintro ⟨B,hP,hI⟩
  apply no_positive_SL2R_Ad_invariant_bilinear
  exact ⟨B,hP,fun g X Y =>
    hI g X Y (realSL2MatrixAd g X) (realSL2MatrixAd g Y) rfl rfl⟩

theorem literal_scaling_matrix_witness :
    (!![2,0;0,1/2] : M)*!![0,1;0,0]*!![1/2,0;0,2] =
      (4 : ℝ) • (!![0,1;0,0] : M) := by
  have h := congrArg Subtype.val sl2Dilator_conj_expands_E
  change sl2Dilator.val * traceZeroE.val * (sl2Dilator⁻¹).val =
    (4 : ℝ) • traceZeroE.val at h
  rw [sl2Dilator_inv] at h
  exact h

theorem literal_trace_Killing_both_signs :
    let H : T := realTraceZero_fromCoords ![1,0,0]
    let J : T := realTraceZero_fromCoords ![0,1,-1]
    Matrix.trace (realTraceZeroAdMatrix H*realTraceZeroAdMatrix H) = 8 ∧
      Matrix.trace (realTraceZeroAdMatrix J*realTraceZeroAdMatrix J) = -8 :=
  ⟨realSL2KillingTrace_H_positive,realSL2KillingTrace_rotation_negative⟩

#print axioms literal_SL2R_no_positive_invariant_pairing
#print axioms literal_scaling_matrix_witness
#print axioms literal_trace_Killing_both_signs
end CannasHarness.Independent.Ch25SL2R
