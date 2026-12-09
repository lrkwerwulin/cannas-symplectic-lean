import CannasHarness.CodexAIGCUnnumbered17WedgeCombinatorics

set_option autoImplicit false
noncomputable section
open Module Equiv TensorProduct
open scoped BigOperators
namespace CannasHarness.Smooth.Ch17WedgeCombinatorics
open Ch17HodgeCovector Ch17HodgeStar Ch17IntegratedAdjoint Ch17CoordinateWedge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n k l m : ℕ}

/-- Reindexing a complete signed sum by a fixed right translation
absorbs the sign of the translating permutation. -/
theorem signed_sum_right_translate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Perm ι → ℝ) (τ : Perm ι) :
    (∑ σ : Perm ι, Perm.sign σ • (Perm.sign τ • F (σ * τ))) =
      ∑ σ : Perm ι, Perm.sign σ • F σ := by
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => by
    change _ = Perm.sign (σ * τ) • F (σ * τ)
    rw [map_mul, mul_smul])

/-- The normalized permutation sum on the actual numbered tuple. -/
theorem factorial_smul_wedgeCAM_fin (b : Basis (Fin n) ℝ E)
    (A : AlternatingFiber E k) (B : AlternatingFiber E l)
    (v : Fin (k+l) → E) :
    (k.factorial * l.factorial) • wedgeCAM b A B v =
      ∑ σ : Perm (Fin (k+l)), Perm.sign σ •
        (A (fun i => v (σ (Fin.castAdd l i))) *
         B (fun i => v (σ (Fin.natAdd k i)))) := by
  classical
  rw [factorial_smul_wedgeCAM_apply]
  exact Fintype.sum_equiv finSumFinEquiv.permCongr _ _ (fun σ => by
    simp [Equiv.permCongr_apply])

private def leftPerm (τ : Perm (Fin (k+l))) : Perm (Fin ((k+l)+m)) :=
  finSumFinEquiv.permCongr (Perm.sumCongr τ (1 : Perm (Fin m)))

private def rightPerm (τ : Perm (Fin (l+m))) : Perm (Fin (k+(l+m))) :=
  finSumFinEquiv.permCongr (Perm.sumCongr (1 : Perm (Fin k)) τ)

@[simp] private theorem leftPerm_sign (τ : Perm (Fin (k+l))) :
    Perm.sign (leftPerm (m := m) τ) = Perm.sign τ := by
  simp [leftPerm, Perm.sign_sumCongr]

@[simp] private theorem rightPerm_sign (τ : Perm (Fin (l+m))) :
    Perm.sign (rightPerm (k := k) τ) = Perm.sign τ := by
  simp [rightPerm, Perm.sign_sumCongr]

@[simp] private theorem leftPerm_castAdd (τ : Perm (Fin (k+l))) (i : Fin (k+l)) :
    leftPerm (m := m) τ (Fin.castAdd m i) = Fin.castAdd m (τ i) := by
  simp [leftPerm, Equiv.permCongr_apply, ← finSumFinEquiv_apply_left]

@[simp] private theorem leftPerm_natAdd (τ : Perm (Fin (k+l))) (i : Fin m) :
    leftPerm τ (Fin.natAdd (k+l) i) = Fin.natAdd (k+l) i := by
  simp [leftPerm, Equiv.permCongr_apply, ← finSumFinEquiv_apply_right]

@[simp] private theorem rightPerm_castAdd (τ : Perm (Fin (l+m))) (i : Fin k) :
    rightPerm τ (Fin.castAdd (l+m) i) = Fin.castAdd (l+m) i := by
  simp [rightPerm, Equiv.permCongr_apply, ← finSumFinEquiv_apply_left]

@[simp] private theorem rightPerm_natAdd (τ : Perm (Fin (l+m))) (i : Fin (l+m)) :
    rightPerm (k := k) τ (Fin.natAdd k i) = Fin.natAdd k (τ i) := by
  simp [rightPerm, Equiv.permCongr_apply, ← finSumFinEquiv_apply_right]

private def tripleEvalLeft (A : AlternatingFiber E k) (B : AlternatingFiber E l)
    (C : AlternatingFiber E m) (v : Fin ((k+l)+m) → E)
    (σ : Perm (Fin ((k+l)+m))) : ℝ :=
  (A (fun i => v (σ (Fin.castAdd m (Fin.castAdd l i)))) *
   B (fun i => v (σ (Fin.castAdd m (Fin.natAdd k i))))) *
   C (fun i => v (σ (Fin.natAdd (k+l) i)))

private def tripleEvalRight (A : AlternatingFiber E k) (B : AlternatingFiber E l)
    (C : AlternatingFiber E m) (v : Fin (k+(l+m)) → E)
    (σ : Perm (Fin (k+(l+m)))) : ℝ :=
  A (fun i => v (σ (Fin.castAdd (l+m) i))) *
  (B (fun i => v (σ (Fin.natAdd k (Fin.castAdd m i)))) *
   C (fun i => v (σ (Fin.natAdd k (Fin.natAdd l i)))))

#print axioms signed_sum_right_translate
#print axioms factorial_smul_wedgeCAM_fin

private theorem scalar_perm_left (b : Basis (Fin n) ℝ E)
    (A : AlternatingFiber E k) (B : AlternatingFiber E l)
    (C : AlternatingFiber E m) (v : Fin ((k+l)+m) → E) :
    (k.factorial * l.factorial * m.factorial) • wedgeCAM b (wedgeCAM b A B) C v =
      ∑ σ : Perm (Fin ((k+l)+m)), Perm.sign σ • tripleEvalLeft A B C v σ := by
  classical
  let F := tripleEvalLeft A B C v
  let q := (k.factorial * l.factorial)
  let p := ((k+l).factorial * m.factorial)
  have hp : ((k+l).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (k+l))
  apply mul_left_cancel₀ hp
  simp only [← nsmul_eq_mul, smul_smul]
  have hm : (k+l).factorial * (q * m.factorial) = q * p := by
    dsimp [p]
    ac_rfl
  rw [hm, ← smul_smul, factorial_smul_wedgeCAM_fin]
  simp only [Finset.smul_sum, smul_comm q (Perm.sign _), nsmul_eq_mul]
  -- Expose the inner normalized wedge in each outer term.
  have hinner (σ : Perm (Fin ((k+l)+m))) :
      (q : ℝ) * wedgeCAM b A B (fun i => v (σ (Fin.castAdd m i))) *
        C (fun i => v (σ (Fin.natAdd (k+l) i))) =
        ∑ τ : Perm (Fin (k+l)), Perm.sign τ • F (σ * leftPerm (m := m) τ) := by
    rw [← nsmul_eq_mul, show q = k.factorial * l.factorial by rfl,
      factorial_smul_wedgeCAM_fin, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro τ _
    simp [F, tripleEvalLeft, Perm.mul_apply, smul_mul_assoc]
  simp_rw [← mul_assoc (q : ℝ), hinner, Finset.smul_sum]
  rw [Finset.sum_comm]
  trans ∑ _τ : Perm (Fin (k+l)), ∑ σ : Perm (Fin ((k+l)+m)), Perm.sign σ • F σ
  · apply Finset.sum_congr rfl
    intro τ _
    simpa only [leftPerm_sign] using signed_sum_right_translate F (leftPerm (m := m) τ)
  simp [F, Fintype.card_perm, nsmul_eq_mul, Finset.mul_sum]

#print axioms scalar_perm_left

private theorem scalar_perm_right (b : Basis (Fin n) ℝ E)
    (A : AlternatingFiber E k) (B : AlternatingFiber E l)
    (C : AlternatingFiber E m) (v : Fin (k+(l+m)) → E) :
    (k.factorial * l.factorial * m.factorial) • wedgeCAM b A (wedgeCAM b B C) v =
      ∑ σ : Perm (Fin (k+(l+m))), Perm.sign σ • tripleEvalRight A B C v σ := by
  classical
  let F := tripleEvalRight A B C v
  let q := (l.factorial * m.factorial)
  let p := (k.factorial * (l+m).factorial)
  have hp : ((l+m).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos (l+m))
  apply mul_left_cancel₀ hp
  simp only [← nsmul_eq_mul, smul_smul]
  have hm : (l+m).factorial * (k.factorial * l.factorial * m.factorial) = q * p := by
    dsimp [p, q]
    ac_rfl
  rw [hm, ← smul_smul, factorial_smul_wedgeCAM_fin]
  simp only [Finset.smul_sum, smul_comm q (Perm.sign _), nsmul_eq_mul]
  have hinner (σ : Perm (Fin (k+(l+m)))) :
      A (fun i => v (σ (Fin.castAdd (l+m) i))) *
        ((q : ℝ) * wedgeCAM b B C (fun i => v (σ (Fin.natAdd k i)))) =
        ∑ τ : Perm (Fin (l+m)), Perm.sign τ • F (σ * rightPerm (k := k) τ) := by
    rw [← nsmul_eq_mul, show q = l.factorial * m.factorial by rfl,
      factorial_smul_wedgeCAM_fin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    simp [F, tripleEvalRight, Perm.mul_apply, mul_smul_comm]
  simp_rw [mul_left_comm (q : ℝ), hinner, Finset.smul_sum]
  rw [Finset.sum_comm]
  trans ∑ _τ : Perm (Fin (l+m)), ∑ σ : Perm (Fin (k+(l+m))), Perm.sign σ • F σ
  · apply Finset.sum_congr rfl
    intro τ _
    simpa only [rightPerm_sign] using signed_sum_right_translate F (rightPerm (k := k) τ)
  simp [F, Fintype.card_perm, nsmul_eq_mul, Finset.mul_sum]

/-- Associativity of the native shuffle wedge, with the explicit degree reassociation. -/
theorem wedgeCAM_assoc_apply (b : Basis (Fin n) ℝ E)
    (A : AlternatingFiber E k) (B : AlternatingFiber E l)
    (C : AlternatingFiber E m) (v : Fin ((k+l)+m) → E) :
    wedgeCAM b (wedgeCAM b A B) C v =
      wedgeCAM b A (wedgeCAM b B C) (v ∘ finCongr (Nat.add_assoc k l m).symm) := by
  classical
  let q := k.factorial * l.factorial * m.factorial
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _))
  apply mul_left_cancel₀ hq
  simp only [← nsmul_eq_mul, q, scalar_perm_left, scalar_perm_right]
  let e := finCongr (Nat.add_assoc k l m)
  apply Fintype.sum_equiv e.permCongr
  intro σ
  simp only [Perm.sign_permCongr, tripleEvalLeft, tripleEvalRight, Equiv.permCongr_apply,
    Function.comp_apply]
  have ha (i : Fin k) : e.symm (Fin.castAdd (l+m) i) = Fin.castAdd m (Fin.castAdd l i) := rfl
  have hb (i : Fin l) : e.symm (Fin.natAdd k (Fin.castAdd m i)) = Fin.castAdd m (Fin.natAdd k i) := rfl
  have hc (i : Fin m) : e.symm (Fin.natAdd k (Fin.natAdd l i)) = Fin.natAdd (k+l) i := by
    apply Fin.ext
    simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    omega
  have he (z : Fin ((k+l)+m)) : finCongr (Nat.add_assoc k l m).symm (e z) = z :=
    e.symm_apply_apply z
  simp only [he, ha, hb, hc, mul_assoc]

#print axioms scalar_perm_right
#print axioms wedgeCAM_assoc_apply
