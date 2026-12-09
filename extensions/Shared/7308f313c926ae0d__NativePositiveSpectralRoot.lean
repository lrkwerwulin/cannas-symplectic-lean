import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section
open scoped InnerProductSpace

namespace CannasHarness.NativeDelzant
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- On a finite real inner product space, a positive symmetric map has
a positive symmetric square root commuting with its full linear commutant.
The last assertion uses whole eigenspaces and does not assume distinct eigenvalues. -/
theorem positiveSymmetric_spectralRoot (T : V →ₗ[ℝ] V)
    (hT : T.IsSymmetric) (hp : ∀ v ≠ 0, 0 < ⟪T v, v⟫_ℝ) :
    ∃ S : V ≃ₗ[ℝ] V, (∀ v, S (S v) = T v) ∧
      S.toLinearMap.IsSymmetric ∧ (∀ v ≠ 0, 0 < ⟪S v, v⟫_ℝ) ∧
      ∀ (L : V →ₗ[ℝ] V), (∀ v, T (L v) = L (T v)) → ∀ v, S (L v) = L (S v) := by
  classical
  let n := Module.finrank ℝ V
  let e := hT.eigenvectorBasis (rfl : Module.finrank ℝ V = n)
  let b := e.toBasis
  let lam : Fin n → ℝ := hT.eigenvalues (rfl : Module.finrank ℝ V = n)
  let σ : Fin n → ℝ := fun i => Real.sqrt (lam i)
  have hTb (i : Fin n) : T (b i) = lam i • b i :=
    hT.apply_eigenvectorBasis (rfl : Module.finrank ℝ V = n) i
  have hlam (i : Fin n) : 0 < lam i := by
    have h := hp (b i) (b.ne_zero i)
    rw [hTb, real_inner_smul_left] at h
    have hbb : ⟪b i, b i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖b i‖ = 1 from e.orthonormal.1 i, one_pow]
    rwa [hbb, mul_one] at h
  have hσ (i : Fin n) : 0 < σ i := Real.sqrt_pos.2 (hlam i)
  let R : V →ₗ[ℝ] V := b.constr ℝ fun i => σ i • b i
  let U : V →ₗ[ℝ] V := b.constr ℝ fun i => (σ i)⁻¹ • b i
  have hRb (i : Fin n) : R (b i) = σ i • b i := b.constr_basis ℝ _ i
  have hUb (i : Fin n) : U (b i) = (σ i)⁻¹ • b i := b.constr_basis ℝ _ i
  have hUR : U.comp R = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, hRb, map_smul, hUb, smul_smul,
      mul_inv_cancel₀ (ne_of_gt (hσ i)), one_smul, LinearMap.id_apply]
  have hRU : R.comp U = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, hUb, map_smul, hRb, smul_smul,
      inv_mul_cancel₀ (ne_of_gt (hσ i)), one_smul, LinearMap.id_apply]
  let S : V ≃ₗ[ℝ] V :=
    { __ := R
      invFun := U
      left_inv := fun x => DFunLike.congr_fun hUR x
      right_inv := fun x => DFunLike.congr_fun hRU x }
  have hSq : R.comp R = T := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, hRb, map_smul, hRb, smul_smul, hTb]
    congr 1
    exact (Real.mul_self_sqrt (le_of_lt (hlam i)))
  have coordinate (F : V →ₗ[ℝ] V) (a : Fin n → ℝ)
      (ha : ∀ i, F (b i) = a i • b i) (v : V) (i : Fin n) :
      b.repr (F v) i = a i * b.repr v i := by
    let p : V →ₗ[ℝ] ℝ := b.coord i
    have eq : p.comp F = a i • p := by
      apply b.ext
      intro j
      simp only [LinearMap.comp_apply, ha, map_smul, smul_eq_mul, LinearMap.smul_apply]
      change a j * b.repr (b j) i = a i * b.repr (b j) i
      by_cases h : j = i
      · subst j; rfl
      · simp [h]
    exact DFunLike.congr_fun eq v
  have hReigen (v : V) (l : ℝ) (hv : T v = l • v) : R v = Real.sqrt l • v := by
    apply b.ext_elem_iff.mpr
    intro i
    rw [coordinate R σ hRb, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have eq := congrArg (fun w => b.repr w i) hv
    rw [coordinate T lam hTb, map_smul, Finsupp.smul_apply, smul_eq_mul] at eq
    by_cases hi : b.repr v i = 0
    · simp [hi]
    · have hl : lam i = l := mul_right_cancel₀ hi eq
      rw [show σ i = Real.sqrt l from congrArg Real.sqrt hl]
  have hcomm (L : V →ₗ[ℝ] V) (hL : ∀ v, T (L v) = L (T v)) :
      R.comp L = L.comp R := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, hRb, map_smul]
    exact hReigen (L (b i)) (lam i) (by rw [hL, hTb, map_smul])
  have hcoords (x : V) (i : Fin n) : ⟪b i, R x⟫_ℝ = σ i * ⟪b i, x⟫_ℝ := by
    change ⟪e i, R x⟫_ℝ = σ i * ⟪e i, x⟫_ℝ
    rw [← e.repr_apply_apply, ← e.repr_apply_apply]
    exact coordinate R σ hRb x i
  have read (x y : V) : ⟪R x, y⟫_ℝ =
      ∑ i, (σ i * ⟪b i, x⟫_ℝ) * ⟪b i, y⟫_ℝ := by
    rw [← e.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    change ⟪R x, b i⟫_ℝ * ⟪b i, y⟫_ℝ = _
    rw [real_inner_comm (b i) (R x), hcoords]
  refine ⟨S, DFunLike.congr_fun hSq, ?_, ?_, fun L hL v => DFunLike.congr_fun (hcomm L hL) v⟩
  · intro x y
    change ⟪R x, y⟫_ℝ = ⟪x, R y⟫_ℝ
    rw [real_inner_comm (R y) x, read, read]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro v hv
    change 0 < ⟪R v, v⟫_ℝ
    rw [read]
    have hval (i : Fin n) : 0 ≤ (σ i * ⟪b i, v⟫_ℝ) * ⟪b i, v⟫_ℝ := by
      rw [mul_assoc, ← sq]
      exact mul_nonneg (le_of_lt (hσ i)) (sq_nonneg _)
    have hex : ∃ i, ⟪b i, v⟫_ℝ ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hv
      calc
        v = ∑ i, ⟪e i, v⟫_ℝ • e i := (e.sum_repr' v).symm
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [show ⟪e i, v⟫_ℝ = 0 from hn i, zero_smul]
    obtain ⟨i, hi⟩ := hex
    apply Finset.sum_pos' (fun j _ => hval j)
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [mul_assoc, ← sq]
    exact mul_pos (hσ i) (sq_pos_of_ne_zero hi)

end CannasHarness.NativeDelzant
