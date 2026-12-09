import CannasHarness.CodexAIGCUnnumbered17FixedCovectorLeibniz

set_option autoImplicit false
noncomputable section
open Module Equiv TensorProduct
open scoped BigOperators
namespace CannasHarness.Smooth.Ch17WedgeCombinatorics
open Ch17HodgeCovector Ch17HodgeStar Ch17IntegratedAdjoint Ch17CoordinateWedge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n k l : ℕ}

/-- The full permutation form of the actual normalized wedge. -/
theorem factorial_smul_wedgeCAM_apply (b : Basis (Fin n) ℝ E)
    (A : AlternatingFiber E k) (B : AlternatingFiber E l)
    (v : Fin (k+l) → E) :
    (k.factorial * l.factorial) • wedgeCAM b A B v =
      ∑ σ : Perm (Fin k ⊕ Fin l), Perm.sign σ •
        (A (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
         B (fun i => v (finSumFinEquiv (σ (Sum.inr i))))) := by
  classical
  let F : MultilinearMap ℝ (fun _ : Fin k ⊕ Fin l => E) (ℝ ⊗[ℝ] ℝ) :=
    A.toAlternatingMap.toMultilinearMap.domCoprod B.toAlternatingMap.toMultilinearMap
  have h := congrArg (fun C : E [⋀^Fin k ⊕ Fin l]→ₗ[ℝ] (ℝ ⊗[ℝ] ℝ) =>
    (LinearMap.mul' ℝ ℝ) (C (v ∘ finSumFinEquiv)))
    (MultilinearMap.domCoprod_alternization_eq A.toAlternatingMap B.toAlternatingMap)
  rw [wedgeCAM_apply]
  have hcoe (C : AlternatingFiber E k) (z : Fin k → E) : C.toAlternatingMap.toMultilinearMap z = C z := rfl
  have hcoeB (C : AlternatingFiber E l) (z : Fin l → E) : C.toAlternatingMap.toMultilinearMap z = C z := rfl
  simpa only [F, MultilinearMap.alternatization_apply, AlternatingMap.smul_apply,
    Fintype.card_fin, map_nsmul, map_sum, LinearMap.map_smul_of_tower,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, Function.comp_apply,
    LinearMap.mul'_apply, hcoe, hcoeB] using h.symm

#print axioms factorial_smul_wedgeCAM_apply

private def blockExchange (k l : ℕ) : Perm (Fin k ⊕ Fin l) :=
  (Equiv.sumComm (Fin k) (Fin l)).trans
    (finSumFinEquiv.trans ((finCongr (Nat.add_comm l k)).trans
      (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)).symm))

/-- Exchange the two argument blocks in native wedges. This records the sign
as the permutation of actual coordinate indices, not a supplied premise. -/
theorem wedgeCAM_blockExchange_apply (b : Basis (Fin n) ℝ E)
    (A : AlternatingFiber E k) (B : AlternatingFiber E l)
    (v : Fin (k+l) → E) :
    wedgeCAM b A B v = Perm.sign (blockExchange k l) •
      wedgeCAM b B A (v ∘ finCongr (Nat.add_comm l k)) := by
  classical
  let a := (k.factorial * l.factorial)
  have ha : (a : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  apply mul_left_cancel₀ ha
  simp only [← nsmul_eq_mul]
  rw [smul_comm (a : ℕ), factorial_smul_wedgeCAM_apply]
  have hb : a = l.factorial * k.factorial := Nat.mul_comm _ _
  rw [hb, factorial_smul_wedgeCAM_apply, Finset.smul_sum]
  let f := Equiv.sumComm (Fin l) (Fin k)
  let e := (f.permCongr).trans (Equiv.mulLeft (blockExchange k l))
  refine (Fintype.sum_equiv e _ _ ?_).symm
  intro τ
  have hf (i : Fin l ⊕ Fin k) : finSumFinEquiv ((blockExchange k l) (f i)) =
      finCongr (Nat.add_comm l k) (finSumFinEquiv i) := by
    cases i <;> simp [blockExchange, f]
  have he : e τ = blockExchange k l * f.permCongr τ := rfl
  rw [he]
  simp only [map_mul, Perm.sign_permCongr, mul_smul, Perm.mul_apply,
    Equiv.permCongr_apply, Function.comp_apply]
  simp only [← hf]
  rw [mul_comm]
  rfl

#print axioms wedgeCAM_blockExchange_apply

private theorem sign_blockExchange (k l : ℕ) :
    Perm.sign (blockExchange k l) = (-1 : ℤˣ) ^ (k*l) := by
  let e := (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l))
  by_cases hk : k = 0
  · subst k
    have h : blockExchange 0 l = 1 := by
      ext i
      rcases i with i | i
      · exact i.elim0
      · apply (finSumFinEquiv : Fin 0 ⊕ Fin l ≃ Fin (0+l)).injective
        apply Fin.ext
        simp [blockExchange, finSumFinEquiv_apply_right]
        rw [finSumFinEquiv_apply_left]
        rfl
    simp [h]
  have hrot : blockExchange k l = e.symm.permCongr ((finRotate (k+l)) ^ l) := by
    have hk' : l < k + l := by omega
    let i : Fin (k+l) := ⟨l, hk'⟩
    have hi : (finRotate (k+l)) ^ l = finCycle i := by
      ext j
      rw [Perm.coe_pow, finCycle_eq_finRotate_iterate]
    rw [hi]
    ext j
    apply e.injective
    apply Fin.ext
    rcases j with j | j
    · have hj : (j : ℕ) + l < k + l := by omega
      simp [blockExchange, e, i, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.add_def]
      exact (Nat.mod_eq_of_lt hj).symm
    · have hj : (j : ℕ) < k+l := by omega
      simp only [blockExchange, e, i, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr,
        Equiv.apply_symm_apply, Equiv.symm_symm, Equiv.permCongr_apply, finCycle_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
        finCongr_apply, Fin.val_cast, Fin.add_def]
      rw [show k + (j:ℕ) + l = (j:ℕ) + (k+l) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [hrot, Perm.sign_permCongr, map_pow, sign_finRotate, ← pow_mul]
  by_cases hl : l = 0
  · simp [hl]
  have hp : (k+l-1) * l = k*l + l*(l-1) := by
    rw [show k+l-1 = k+(l-1) by omega, Nat.add_mul, Nat.mul_comm (l-1)]
  rw [hp, pow_add, (Nat.even_mul_pred_self l).neg_one_pow, mul_one]
  rfl

/-- The native wedge obeys the usual graded commutation sign in every degree. -/
theorem wedgeCAM_gradedComm_apply (b : Basis (Fin n) ℝ E)
    (A : AlternatingFiber E k) (B : AlternatingFiber E l)
    (v : Fin (k+l) → E) :
    wedgeCAM b A B v = (((-1 : ℤˣ) ^ (k*l)) •
      wedgeCAM b B A (v ∘ finCongr (Nat.add_comm l k))) := by
  rw [wedgeCAM_blockExchange_apply, sign_blockExchange]

#print axioms sign_blockExchange
#print axioms wedgeCAM_gradedComm_apply
