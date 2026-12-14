import CannasHarness.Chapter26ActualSUIdentityNormalChart

/-! Independently spell the original determinant-one unitary subgroup,
the exact traceless skew-Hermitian model, the actual two domains and
inverse regularity. No assumed local chart occurs in these statements. -/

namespace CannasRaw.Ch26ActualSUIdentity

open Matrix Set
open scoped Matrix.Norms.Operator ContDiff
open CannasHarness.Smooth.Ch26SpecialUnitary
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "K" => ActualSU n

theorem raw_actual_SU_identity_chart (j : n) :
    ∃ e : OpenPartialHomeomorph G K,
      IsOpen e.source ∧ IsOpen e.target ∧
      (1:G) ∈ e.source ∧ e 1 = 0 ∧ (0:K) ∈ e.target ∧ e.symm 0 = 1 ∧
      (∀ Q ∈ e.source, 0 < Q.val.det.re ∧ e.symm (e Q) = Q) ∧
      (∀ X ∈ e.target, e (e.symm X) = X) := by
  let e := actualSUIdentityNormalChart j
  exact ⟨e,e.open_source,e.open_target,(actualSUIdentityNormalChart_one j).1,
    (actualSUIdentityNormalChart_one j).2,(actualSUIdentityNormalChart_zero j).1,
    (actualSUIdentityNormalChart_zero j).2,
    fun _Q hQ => ⟨actualSUIdentityNormalChart_positive j hQ,e.left_inv hQ⟩,
    fun _X hX => e.right_inv hX⟩

theorem raw_actual_SU_forward_chart_extension (j : n) :
    ∃ F : Mat → K, ContDiff ℝ ∞ F ∧
      ∀ Q ∈ (actualSUIdentityNormalChart j).source, actualSUIdentityNormalChart j Q = F Q.val :=
  ⟨suIdentityChartForwardExtension j, suIdentityChartForwardExtension_contDiff j,
    fun Q hQ => actualSUIdentityNormalChart_eq_extension j Q hQ⟩

theorem raw_actual_SU_inverse_chart_smooth (j : n) :
    ContDiffOn ℝ ∞ (fun X : K => ((actualSUIdentityNormalChart j).symm X).val)
      (actualSUIdentityNormalChart j).target ∧
    ∀ X : K, fderiv ℝ (fun Y : K => ((actualSUIdentityNormalChart j).symm Y).val) (0:K) X = X.val :=
  ⟨actualSUIdentityNormalChart_inverse_contDiffOn j,
    fun X => by rw [(actualSUIdentityNormalChart_inverse_hasFDerivAt_zero j).fderiv]; rfl⟩

theorem raw_actual_SU_corrected_ambient_identity (j : n) (X : Mat) :
    fderiv ℝ (fun A : Mat => suTangentProjectionCLM j (A-1) +
      ((1/2:ℝ) • (Aᴴ*A-1) + A.det.im • Matrix.single j j Complex.I)) (1:Mat) X = X := by
  change fderiv ℝ (suCorrectedPhi j) (1:Mat) X = X
  rw [(suCorrectedPhi_hasFDerivAt_one j).fderiv]
  rfl

#print axioms raw_actual_SU_identity_chart
#print axioms raw_actual_SU_forward_chart_extension
#print axioms raw_actual_SU_inverse_chart_smooth
#print axioms raw_actual_SU_corrected_ambient_identity

end
end CannasRaw.Ch26ActualSUIdentity
