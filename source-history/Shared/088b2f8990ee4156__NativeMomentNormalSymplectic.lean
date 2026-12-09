import CannasHarness.NativeMomentNormalQuotient

noncomputable section
open scoped BigOperators Classical

namespace CannasHarness.NativeDelzant

abbrev MomentNormalQuotient {n : ℕ} (z : Fin n → ℂ) :=
  StandardMomentKernel z ⧸ LinearMap.ker (momentNormalReadout z)

def normalCoordinateOmega {n : ℕ} {z : Fin n → ℂ}
    (v u : ZeroCoordinate z → ℂ) : ℝ :=
  ∑ i, coordinateOmega (v i) (u i)

def momentQuotientOmega {n : ℕ} {z : Fin n → ℂ}
    (v u : MomentNormalQuotient z) : ℝ :=
  normalCoordinateOmega (momentNormalQuotientEquiv z v) (momentNormalQuotientEquiv z u)

private theorem omega_zero_of_nonzero_coord {n : ℕ} {z : Fin n → ℂ}
    (v u : StandardMomentKernel z) (i : Fin n) (hi : z i ≠ 0) :
    coordinateOmega (v.val i) (u.val i) = 0 := by
  have orth (w : StandardMomentKernel z) :
      (z i).re * (w.val i).re + (z i).im * (w.val i).im = 0 := by
    have hw : fderiv ℝ standardMoment z w.val = 0 := w.property
    have h := congrFun hw i
    rw [fderiv_standardMoment_at_coordinate] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hv := orth v
  have hu := orth u
  by_cases hr : (z i).re = 0
  · have hn : (z i).im ≠ 0 := fun h => hi (Complex.ext hr h)
    simp only [hr, zero_mul, zero_add] at hv hu
    simp [coordinateOmega, (mul_eq_zero.mp hv).resolve_left hn,
      (mul_eq_zero.mp hu).resolve_left hn]
  · apply (mul_eq_zero.mp (show (z i).re * coordinateOmega (v.val i) (u.val i) = 0 by
      unfold coordinateOmega
      linear_combination (u.val i).im * hv - (v.val i).im * hu)).resolve_left hr

theorem momentQuotientOmega_alternating {n : ℕ} {z : Fin n → ℂ}
    (v : MomentNormalQuotient z) : momentQuotientOmega v v = 0 := by
  unfold momentQuotientOmega normalCoordinateOmega
  apply Finset.sum_eq_zero
  intro i _
  simp [coordinateOmega, mul_comm]

theorem normalCoordinateOmega_add_left {n : ℕ} {z : Fin n → ℂ}
    (v w u : ZeroCoordinate z → ℂ) :
    normalCoordinateOmega (v + w) u = normalCoordinateOmega v u + normalCoordinateOmega w u := by
  unfold normalCoordinateOmega
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, coordinateOmega, Complex.add_re, Complex.add_im]
  ring

theorem normalCoordinateOmega_smul_left {n : ℕ} {z : Fin n → ℂ}
    (a : ℝ) (v u : ZeroCoordinate z → ℂ) :
    normalCoordinateOmega (a • v) u = a * normalCoordinateOmega v u := by
  unfold normalCoordinateOmega
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, coordinateOmega, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem normalCoordinateOmega_swap {n : ℕ} {z : Fin n → ℂ}
    (v u : ZeroCoordinate z → ℂ) : normalCoordinateOmega v u = -normalCoordinateOmega u v := by
  unfold normalCoordinateOmega
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold coordinateOmega
  ring

def momentQuotientBilinear {n : ℕ} (z : Fin n → ℂ) :
    MomentNormalQuotient z →ₗ[ℝ] MomentNormalQuotient z →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := momentQuotientOmega v
      map_add' := fun u w => by
        simp only [momentQuotientOmega, map_add]
        rw [normalCoordinateOmega_swap, normalCoordinateOmega_add_left,
          normalCoordinateOmega_swap (momentNormalQuotientEquiv z v) (momentNormalQuotientEquiv z u),
          normalCoordinateOmega_swap (momentNormalQuotientEquiv z v) (momentNormalQuotientEquiv z w)]
        ring
      map_smul' := fun a u => by
        simp only [momentQuotientOmega, map_smul, RingHom.id_apply, smul_eq_mul]
        rw [normalCoordinateOmega_swap, normalCoordinateOmega_smul_left,
          normalCoordinateOmega_swap (momentNormalQuotientEquiv z v) (momentNormalQuotientEquiv z u)]
        ring }
  map_add' := fun v w => by
    apply LinearMap.ext
    intro u
    change momentQuotientOmega (v + w) u = momentQuotientOmega v u + momentQuotientOmega w u
    simp only [momentQuotientOmega, map_add, normalCoordinateOmega_add_left]
  map_smul' := fun a v => by
    apply LinearMap.ext
    intro u
    change momentQuotientOmega (a • v) u = a * momentQuotientOmega v u
    simp only [momentQuotientOmega, map_smul, normalCoordinateOmega_smul_left]

theorem momentQuotientOmega_mk {n : ℕ} {z : Fin n → ℂ} (v u : StandardMomentKernel z) :
    momentQuotientOmega (Submodule.Quotient.mk v) (Submodule.Quotient.mk u) =
      standardOmega v.val u.val := by
  simp only [momentQuotientOmega, momentNormalQuotientEquiv,
    LinearMap.quotKerEquivOfSurjective_apply_mk, normalCoordinateOmega, standardOmega]
  change (∑ i : ZeroCoordinate z, coordinateOmega (v.val i.val) (u.val i.val)) = _
  have hs : (∑ i ∈ Finset.univ.filter (fun i : Fin n => z i = 0),
      coordinateOmega (v.val i) (u.val i)) =
        (∑ i : ZeroCoordinate z, coordinateOmega (v.val i.val) (u.val i.val)) :=
    Finset.sum_subtype (p := fun i : Fin n => z i = 0)
    (Finset.univ.filter fun i => z i = 0) (by simp)
    (fun i => coordinateOmega (v.val i) (u.val i))
  rw [← hs]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  exact omega_zero_of_nonzero_coord v u i (by simpa using hi)

theorem normalCoordinateOmega_nondegenerate {n : ℕ} {z : Fin n → ℂ}
    (v : ZeroCoordinate z → ℂ) (h : ∀ u, normalCoordinateOmega v u = 0) : v = 0 := by
  funext i
  let u : ZeroCoordinate z → ℂ := fun j => if j = i then Complex.I * v i else 0
  have hs := h u
  unfold normalCoordinateOmega at hs
  have he : (∑ j, coordinateOmega (v j) (u j)) = coordinateOmega (v i) (u i) := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [u, hj, coordinateOmega]
    · simp
  rw [he] at hs
  simp [u, coordinateOmega, Complex.mul_re, Complex.mul_im] at hs
  have ha : (v i).re = 0 := by nlinarith [sq_nonneg (v i).im]
  have hb : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re]
  exact Complex.ext ha hb

theorem momentQuotientOmega_nondegenerate {n : ℕ} {z : Fin n → ℂ}
    (v : MomentNormalQuotient z) (h : ∀ u, momentQuotientOmega v u = 0) : v = 0 := by
  apply (momentNormalQuotientEquiv z).injective
  rw [map_zero]
  apply normalCoordinateOmega_nondegenerate
  intro u
  simpa only [momentQuotientOmega, LinearEquiv.apply_symm_apply] using
    h ((momentNormalQuotientEquiv z).symm u)

end CannasHarness.NativeDelzant
