import CannasHarness.Chapter21ActualHW16HermitianCompactOrbit
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The finite-dimensional Hermitian spectral theorem from the actual compact unitary
orbit and its commutator velocities. No spectral theorem is an input. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

omit [Fintype ι] in
theorem hw16RealDiagonal_conjTranspose (ls : ι → ℝ) :
    (Matrix.diagonal (fun i => (ls i : ℂ)))ᴴ = Matrix.diagonal (fun i => (ls i : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
      Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- The actual diagonal Hermitian matrix for the real list of eigenvalues. -/
def hw16RealDiagonal (ls : ι → ℝ) : H :=
  ⟨Matrix.diagonal (fun i => (ls i : ℂ)),
    selfAdjoint.mem_iff.mpr ((Matrix.star_eq_conjTranspose _).trans
      (hw16RealDiagonal_conjTranspose ls))⟩

theorem hw16CommuteRealDiagonal_iff (T : M) (ls : ι → ℝ) :
    Commute T (hw16RealDiagonal ls : M) ↔ ∀ i j, ls i ≠ ls j → T i j = 0 := by
  constructor
  · intro h i j hij
    have hh := congrArg (fun W : M => W i j) h.eq
    change (T * Matrix.diagonal (fun k => (ls k : ℂ))) i j =
      (Matrix.diagonal (fun k => (ls k : ℂ)) * T) i j at hh
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (T i j)] at hh
    by_contra hz
    exact hij (Complex.ofReal_injective (mul_left_cancel₀ hz hh).symm)
  · intro h
    change T * (hw16RealDiagonal ls : M) = (hw16RealDiagonal ls : M) * T
    ext i j
    change (T * Matrix.diagonal (fun k => (ls k : ℂ))) i j =
      (Matrix.diagonal (fun k => (ls k : ℂ)) * T) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : ls i = ls j
    · rw [hij,mul_comm]
    · rw [h i j hij,zero_mul,mul_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem hw16Hermitian_diag_eq_real (η : H) (i : ι) :
    ((η : M) i i).re = ((η : M) i i : ℂ) := by
  have hc := congrArg (fun V : M => V i i) (hw16SelfAdjoint_matrix_eq η)
  change star ((η : M) i i) = (η : M) i i at hc
  have hm := congrArg Complex.im hc
  simp only [Complex.star_def, Complex.conj_im] at hm
  exact Complex.ext (by simp) (by simp only [Complex.ofReal_im]; linarith)

omit [Fintype ι] in
theorem hw16Diagonal_of_offDiagonal_zero (η : H)
    (hη : ∀ i j, i ≠ j → (η : M) i j = 0) :
    η = hw16RealDiagonal (fun i => ((η : M) i i).re) := by
  apply Subtype.ext
  ext i j
  change (η : M) i j = Matrix.diagonal (fun k => (((η : M) k k).re : ℂ)) i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    exact (hw16Hermitian_diag_eq_real η i).symm
  · rw [Matrix.diagonal_apply_ne _ hij,hη i j hij]

private theorem hw16OrbitMax_commute {ξ η B : H} (hη : η ∈ MulAction.orbit U ξ)
    (hmax : IsMaxOn (fun W : H => hw16ActualTracePairing (B : M) (W : M))
      (MulAction.orbit U ξ) η) : Commute (η : M) (B : M) := by
  let F : H →L[ℝ] ℝ :=
    (hw16ActualTracePairing (B : M)).toContinuousLinearMap.comp
      (selfAdjoint.submodule ℝ M).subtypeL
  have hder (X : M) (hX : Xᴴ = -X) :
      (Matrix.trace ((B:M) * (X*(η:M)-(η:M)*X))).re = 0 := by
    let c : ℝ → H := hw16ActualHermitianOrbit X hX η
    have hc (t : ℝ) : c t ∈ MulAction.orbit U ξ := by
      rcases hη with ⟨A,hA⟩
      refine ⟨hw16UnitaryExpCurve X hX t * A,?_⟩
      change A • ξ = η at hA
      change (hw16UnitaryExpCurve X hX t * A) • ξ = c t
      rw [mul_smul,hA]
      rfl
    have hm : IsMaxOn (F ∘ c) Set.univ 0 := isMaxOn_iff.mpr fun t _ => by
      change hw16ActualTracePairing (B:M) (c t : M) ≤
        hw16ActualTracePairing (B:M) (c 0 : M)
      rw [show c 0 = η from hw16ActualHermitianOrbit_zero X hX η]
      exact isMaxOn_iff.mp hmax (c t) (hc t)
    have h₀ : IsLocalMax (F ∘ c) 0 := isLocalMaxOn_univ_iff.mp hm.localize
    have hd := F.hasFDerivAt.comp_hasDerivAt 0
      (homework16_5_actual_Hermitian_conjugation_generator X hX η)
    exact h₀.hasDerivAt_eq_zero hd
  let D : M := (η:M)*(B:M)-(B:M)*(η:M)
  have hD : Dᴴ = -D := by
    dsimp only [D]
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      hw16SelfAdjoint_matrix_eq η,hw16SelfAdjoint_matrix_eq B,neg_sub]
  have htr (X : M) :
      Matrix.trace ((B:M) * (X*(η:M)-(η:M)*X)) = Matrix.trace (D*X) := by
    dsimp only [D]
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_sub,
      Matrix.trace_mul_cycle' (B:M) X (η:M), ← Matrix.mul_assoc (B:M) (η:M) X,
      ← Matrix.mul_assoc (η:M) (B:M) X]
  let C : M := Complex.I • D
  have hC : Cᴴ = C := by
    dsimp only [C]
    rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,hD,neg_smul,smul_neg,neg_neg]
  have hD0 := hder (-D) (by rw [Matrix.conjTranspose_neg,hD])
  rw [htr] at hD0
  have hsq : C * C = D * (-D) := by
    dsimp only [C]
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_smul,one_smul,
      Matrix.mul_neg]
  have hC0 : C = 0 := (hw16ActualTracePairing_self_eq_zero_iff hC).mp (by
    change (Matrix.trace (C*C)).re = 0
    rwa [hsq])
  change (η:M)*(B:M) = (B:M)*(η:M)
  have h0 : Complex.I • D = 0 := hC0
  have hD' : D = 0 := (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
  exact sub_eq_zero.mp hD'

/-- Every actual Hermitian matrix is unitarily conjugate to a real diagonal,
without an assumed diagonalization, eigenbasis, or distinct input spectrum. -/
theorem hw16Hermitian_exists_unitary_diagonal (ξ : H) :
    ∃ ls : ι → ℝ, ∃ A : U, A • ξ = hw16RealDiagonal ls := by
  let b : ι → ℝ := fun i => ((Fintype.equivFin ι i : ℕ) : ℝ)
  have hb : Function.Injective b := by
    intro i j hij
    apply (Fintype.equivFin ι).injective
    apply Fin.ext
    change (((Fintype.equivFin ι i : ℕ) : ℝ)) = (((Fintype.equivFin ι j : ℕ) : ℝ)) at hij
    exact_mod_cast hij
  let B := hw16RealDiagonal b
  let f : H → ℝ := fun η => hw16ActualTracePairing (B : M) (η : M)
  have hf : Continuous f :=
    ((hw16ActualTracePairing (B : M)).toContinuousLinearMap.continuous).comp
      continuous_subtype_val
  obtain ⟨η,hη,hm⟩ := (hw16ActualHermitianOrbit_compact ξ).exists_isMaxOn
    ⟨ξ,⟨1,one_smul U ξ⟩⟩ hf.continuousOn
  have hc := (hw16CommuteRealDiagonal_iff (η : M) b).mp (hw16OrbitMax_commute (B:=B) hη hm)
  rcases hη with ⟨A,hA⟩
  exact ⟨_,A,hA.trans (hw16Diagonal_of_offDiagonal_zero η fun i j hij =>
    hc i j fun h => hij (hb h))⟩

#print axioms hw16RealDiagonal_conjTranspose
#print axioms hw16CommuteRealDiagonal_iff
#print axioms hw16Diagonal_of_offDiagonal_zero
#print axioms hw16Hermitian_exists_unitary_diagonal
end CannasHarness.Smooth.Ch21HW16
