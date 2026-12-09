import CannasHarness.NativeFreeMomentLagrangian

noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.NativeDelzant

theorem standardMoment_differentiable {n : ℕ} :
    Differentiable ℝ (standardMoment : (Fin n → ℂ) → Fin n → ℝ) := by
  intro z
  apply differentiableAt_pi.mpr
  intro i
  have he : (fun w : Fin n → ℂ => standardMoment w i) =
      fun w => Real.pi * (((w i).re * (w i).re) + ((w i).im * (w i).im)) := by
    funext w
    simp [standardMoment, Complex.normSq_apply]
  rw [he]
  have hr := Complex.reCLM.differentiableAt.comp z
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).differentiableAt
  have hi := Complex.imCLM.differentiableAt.comp z
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).differentiableAt
  exact ((hr.mul hr).add (hi.mul hi)).const_mul Real.pi

theorem fderiv_standardMoment_at_coordinate {n : ℕ} (z v : Fin n → ℂ) (i : Fin n) :
    fderiv ℝ standardMoment z v i =
      2 * Real.pi * ((z i).re * (v i).re + (z i).im * (v i).im) := by
  let l : ℝ → Fin n → ℂ := fun t => z + t • v
  have hl : HasDerivAt l v 0 := by
    simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h := (standardMoment_differentiable z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
    (by simp [l] : z = l 0)
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have hp : HasDerivAt (fun t => standardMoment (l t) i) (fderiv ℝ standardMoment z v i) 0 :=
    p.hasFDerivAt.comp_hasDerivAt 0 h
  have hc : HasDerivAt (fun t => standardMoment (l t) i)
      (2 * Real.pi * ((z i).re * (v i).re + (z i).im * (v i).im)) 0 := by
    simpa [l, standardMoment, coordinateEnergy] using coordinateEnergy_line 1 (z i) (v i)
  exact hp.unique hc

/-- The image of the actual derivative is exactly the coordinate span of
the face determined by the nonzero coordinates. -/
theorem fderiv_standardMoment_range {n : ℕ} (z : Fin n → ℂ) (b : Fin n → ℝ) :
    (∃ v, fderiv ℝ standardMoment z v = b) ↔ ∀ i, z i = 0 → b i = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ i hi
    rw [fderiv_standardMoment_at_coordinate, hi]
    simp
  · intro hb
    let v : Fin n → ℂ := fun i => (b i / (2 * Real.pi * Complex.normSq (z i))) • z i
    refine ⟨v, ?_⟩
    funext i
    rw [fderiv_standardMoment_at_coordinate]
    by_cases hz : z i = 0
    · simp [hz, hb i hz]
    · change 2 * Real.pi *
        ((z i).re * (((b i / (2 * Real.pi * Complex.normSq (z i))) • z i : ℂ).re) +
          (z i).im * (((b i / (2 * Real.pi * Complex.normSq (z i))) • z i : ℂ).im)) = b i
      rw [Complex.smul_re, Complex.smul_im]
      have hd : 2 * Real.pi * Complex.normSq (z i) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
          (fun h => hz ((Complex.normSq_eq_zero.mp h)))
      calc
        _ = (b i / (2 * Real.pi * Complex.normSq (z i))) *
            (2 * Real.pi * Complex.normSq (z i)) := by
              simp only [Complex.normSq_apply]
              ring
        _ = b i := div_mul_cancel₀ _ hd

theorem fderiv_standardMoment_surjective_iff_free {n : ℕ} (z : Fin n → ℂ) :
    Function.Surjective (fderiv ℝ standardMoment z) ↔ ∀ i, z i ≠ 0 := by
  constructor
  · intro h i hi
    obtain ⟨v, hv⟩ := h (fun _ => 1)
    exact one_ne_zero ((fderiv_standardMoment_range z (fun _ => 1)).mp ⟨v, hv⟩ i hi)
  · exact fderiv_standardMoment_surjective_of_free z

end CannasHarness.NativeDelzant
