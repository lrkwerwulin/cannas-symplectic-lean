import CannasHarness.CodexAIGCUnnumbered17WedgeLeibniz
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite

set_option autoImplicit false
noncomputable section

open Module Set Equiv TensorProduct
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch17CoordinateWedge
open Ch17HodgeCovector Ch17HodgeStar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n k : ℕ}

/-- Exterior differentiation on a scalar multiple of a constant alternating covector. -/
theorem extDerivWithin_smul_const_apply (a : E → ℝ) (A : AlternatingFiber E k)
    {s : Set E} {x : E} (ha : DifferentiableWithinAt ℝ a s x)
    (hs : UniqueDiffWithinAt ℝ s x) (v : Fin (k+1) → E) :
    extDerivWithin (fun y => a y • A) s x v =
      ∑ i : Fin (k+1), (-1 : ℤ)^i.val •
        (fderivWithin ℝ a s x (v i) * A (i.removeNth v)) := by
  rw [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    fderivWithin_smul_const hs ha A]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

variable [FiniteDimensional ℝ E]


/-- The genuine continuous alternating covector is the finite expansion in the
coordinate wedges, with coefficients obtained by evaluation on basis tuples. -/
theorem sum_basisCovector_eval (b : Basis (Fin n) ℝ E) (A : AlternatingFiber E k) :
    (∑ i : Index n k, A (basisTuple b i) • basisCovector b i) = A := by
  classical
  let c := (b.exteriorPower k).map (exteriorEquivCAM b k)
  have hc (i : Index n k) : c i = basisCovector b i := by
    simpa only [c, Basis.map_apply] using exteriorEquivCAM_basis b i
  have h := c.sum_repr A
  have hcoeff (i : Index n k) : c.repr A i = A (basisTuple b i) := by
    have he := congrArg (fun z : AlternatingFiber E k => z (basisTuple b i)) h
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      hc, basisCovector_basisTuple, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at he
    exact he
  simpa only [hc, hcoeff] using h

#print axioms extDerivWithin_smul_const_apply
#print axioms sum_basisCovector_eval

/-- For a top-degree covector a single evaluation on the ordered basis suffices. -/
theorem topCovector_ext (b : Basis (Fin n) ℝ E) {A B : AlternatingFiber E n}
    (h : A b = B b) : A = B := by
  have hfull (i : Index n n) : i = fullIndex n := by
    apply Subtype.ext
    exact i.val.eq_univ_of_card (by simp)
  have ht : basisTuple b (fullIndex n) = b := by
    unfold basisTuple
    have he : Set.powersetCard.ofFinEmbEquiv.symm (fullIndex n) =
        (OrderIso.refl (Fin n)).toOrderEmbedding := by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      exact (Finset.orderEmbOfFin_unique' _ (fun _ => Finset.mem_univ _)).symm
    rw [he]
    rfl
  calc
    A = ∑ i : Index n n, A (basisTuple b i) • basisCovector b i :=
      (sum_basisCovector_eval b A).symm
    _ = ∑ i : Index n n, B (basisTuple b i) • basisCovector b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hfull i, ht, h]
    _ = B := sum_basisCovector_eval b B

#print axioms topCovector_ext


private def shuffleFin (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k+1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))

@[simp] private theorem shuffleFin_inl (j : Fin 1) : shuffleFin k (Sum.inl j) = 0 := by
  rw [Subsingleton.elim j (0 : Fin 1)]
  apply Fin.ext
  rfl

@[simp] private theorem shuffleFin_inr (j : Fin k) : shuffleFin k (Sum.inr j) = j.succ := by
  apply Fin.ext
  change 1 + j.val = j.val + 1
  omega

private def oneShuffleRep (i : Fin (k+1)) : Perm (Fin 1 ⊕ Fin k) :=
  (shuffleFin k).symm.permCongr (Fin.cycleRange i).symm

@[simp] private theorem oneShuffleRep_inl (i : Fin (k+1)) (j : Fin 1) :
    shuffleFin k (oneShuffleRep i (Sum.inl j)) = i := by
  simp [oneShuffleRep, Equiv.permCongr_apply]

@[simp] private theorem oneShuffleRep_inr (i : Fin (k+1)) (j : Fin k) :
    shuffleFin k (oneShuffleRep i (Sum.inr j)) = i.succAbove j := by
  simp [oneShuffleRep, Equiv.permCongr_apply]

private def oneShuffleIndex (k : ℕ) : Perm.ModSumCongr (Fin 1) (Fin k) → Fin (k+1) :=
  fun q => Quotient.liftOn' q (fun σ => shuffleFin k (σ (Sum.inl 0))) (by
    intro a b h
    rw [QuotientGroup.leftRel_apply] at h
    obtain ⟨⟨sl, sr⟩, h⟩ := h
    have hh : b = a * Perm.sumCongrHom _ _ (sl, sr) :=
      (inv_mul_eq_iff_eq_mul.mp h.symm)
    rw [hh]
    simp only [Perm.mul_apply, Perm.sumCongrHom_apply, Perm.sumCongr_apply, Sum.map_inl]
    rw [Subsingleton.elim (sl 0) (0 : Fin 1)])

private def oneShuffleEquiv (k : ℕ) : Perm.ModSumCongr (Fin 1) (Fin k) ≃ Fin (k+1) where
  toFun := oneShuffleIndex k
  invFun := fun i => Quotient.mk'' (oneShuffleRep i)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn' with | _ σ
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
    rintro _ ⟨j, rfl⟩
    use (0 : Fin 1)
    rw [Perm.mul_apply]
    apply Eq.symm
    apply (Perm.inv_eq_iff_eq).2
    rw [Subsingleton.elim j (0 : Fin 1)]
    apply (shuffleFin k).injective
    rw [oneShuffleRep_inl]
    rfl
  right_inv := by
    intro i
    change shuffleFin k (oneShuffleRep i (Sum.inl 0)) = i
    simp

#print axioms oneShuffleEquiv

open Ch17IntegratedAdjoint

def degreeOne (u : E →L[ℝ] ℝ) : AlternatingFiber E 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) u

/-- The genuine wedge with a one-form is the signed insertion sum. -/
theorem wedgeCAM_one_apply (b : Basis (Fin n) ℝ E) (u : E →L[ℝ] ℝ)
    (A : AlternatingFiber E k) (v : Fin (k+1) → E) :
    wedgeCAM b (degreeOne u) A (v ∘ (finCongr (Nat.add_comm 1 k))) =
      ∑ i : Fin (k+1), (-1 : ℤ)^i.val • (u (v i) * A (i.removeNth v)) := by
  classical
  rw [wedgeCAM_apply, AlternatingMap.domCoprod_apply, MultilinearMap.sum_apply, map_sum]
  refine (Fintype.sum_equiv (oneShuffleEquiv k).symm _ _ ?_).symm
  intro i
  change _ = (LinearMap.mul' ℝ ℝ) (AlternatingMap.domCoprod.summand
    (degreeOne u).toAlternatingMap A.toAlternatingMap (Quotient.mk'' (oneShuffleRep i))
      (v ∘ shuffleFin k))
  rw [AlternatingMap.domCoprod.summand_mk'']
  simp only [oneShuffleRep, Perm.sign_permCongr]
  -- Keep the representatives opaque during evaluation.
  change _ = (LinearMap.mul' ℝ ℝ)
    (Perm.sign (Fin.cycleRange i).symm •
      (MultilinearMap.domCoprod (degreeOne u).toAlternatingMap.toMultilinearMap
        A.toAlternatingMap.toMultilinearMap).domDomCongr (oneShuffleRep i) (v ∘ shuffleFin k))
  simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    
    Function.comp_apply, oneShuffleRep_inl, oneShuffleRep_inr,
    LinearMap.map_smul_of_tower, LinearMap.mul'_apply]
  have hsign : Perm.sign (Fin.cycleRange i).symm = (-1 : ℤˣ) ^ i.val := by
    change Perm.sign ((Fin.cycleRange i)⁻¹) = _
    rw [map_inv, Fin.sign_cycleRange, ← inv_pow, inv_neg, inv_one]
    rfl
  rw [hsign]
  rfl

#print axioms wedgeCAM_one_apply

/-- Coordinate coefficient differentiation is literally left wedge by its differential. -/
theorem extDerivWithin_smul_const_eq_wedge_apply (b : Basis (Fin n) ℝ E)
    (a : E → ℝ) (A : AlternatingFiber E k) {s : Set E} {x : E}
    (ha : DifferentiableWithinAt ℝ a s x) (hs : UniqueDiffWithinAt ℝ s x)
    (v : Fin (k+1) → E) :
    extDerivWithin (fun y => a y • A) s x v =
      wedgeCAM b (degreeOne (fderivWithin ℝ a s x)) A (v ∘ finCongr (Nat.add_comm 1 k)) := by
  rw [extDerivWithin_smul_const_apply a A ha hs, wedgeCAM_one_apply]

#print axioms extDerivWithin_smul_const_eq_wedge_apply
end CannasHarness.Smooth.Ch17CoordinateWedge
