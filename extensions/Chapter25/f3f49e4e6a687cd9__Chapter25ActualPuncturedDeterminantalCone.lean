import CannasHarness.Chapter25ActualDeterminantalLinkRetract

/-! Radial normalization gives the actual punctured determinantal cone
the product topology with its literal compact link. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch25Conifold

def matrixConePunctured : Set Mat := {m | determinant m = 0 ∧ m ≠ 0}
abbrev PositiveRay := {t : ℝ // 0 < t}

def scaleMatrix (t : ℝ) (m : Mat) : Mat :=
  (((t : ℂ)*m.1.1,(t : ℂ)*m.1.2),((t : ℂ)*m.2.1,(t : ℂ)*m.2.2))

theorem scaleMatrix_continuous : Continuous (fun x : ℝ × Mat => scaleMatrix x.1 x.2) := by
  unfold scaleMatrix
  fun_prop

theorem scaleMatrix_one (m : Mat) : scaleMatrix 1 m = m := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := m
  simp [scaleMatrix]

theorem scaleMatrix_comp (t r : ℝ) (m : Mat) :
    scaleMatrix t (scaleMatrix r m) = scaleMatrix (t*r) m := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := m
  simp [scaleMatrix,mul_assoc]

theorem determinant_scaleMatrix (t : ℝ) (m : Mat) :
    determinant (scaleMatrix t m) = (t : ℂ)^2 * determinant m := by
  unfold determinant scaleMatrix
  ring

theorem frobSquare_scaleMatrix (t : ℝ) (m : Mat) :
    frobSquare (scaleMatrix t m) = t^2 * frobSquare m := by
  simp only [frobSquare,rowSquare,scaleMatrix,Complex.normSq_mul,Complex.normSq_ofReal]
  ring

theorem frobSquare_nonneg (m : Mat) : 0 ≤ frobSquare m := by
  exact add_nonneg
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))

theorem frobSquare_eq_zero_iff (m : Mat) : frobSquare m = 0 ↔ m = 0 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := m
  constructor
  · intro h
    change (Complex.normSq a + Complex.normSq b) + (Complex.normSq c + Complex.normSq d) = 0 at h
    have ha := Complex.normSq_nonneg a
    have hb := Complex.normSq_nonneg b
    have hc := Complex.normSq_nonneg c
    have hd := Complex.normSq_nonneg d
    have a0 : a = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have b0 : b = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have c0 : c = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have d0 : d = 0 := Complex.normSq_eq_zero.mp (by linarith)
    rw [a0,b0,c0,d0]
    rfl
  · rintro h
    rw [h]
    simp [frobSquare,rowSquare,Complex.normSq_zero]

theorem matrixLink_compact : IsCompact matrixLink := by
  refine (isCompact_closedBall (0 : Mat) 1).of_isClosed_subset matrixLink_closed ?_
  intro m hm
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := m
  have h : (Complex.normSq a + Complex.normSq b) + (Complex.normSq c + Complex.normSq d) = 1 := hm.2
  have ha := Complex.normSq_nonneg a
  have hb := Complex.normSq_nonneg b
  have hc := Complex.normSq_nonneg c
  have hd := Complex.normSq_nonneg d
  have h0 (x : ℂ) (hx : Complex.normSq x ≤ 1) : ‖x‖ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq] at hx
    nlinarith [norm_nonneg x]
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Prod.norm_def,Prod.norm_def]
  exact ⟨max_le (h0 a (by linarith)) (h0 b (by linarith)),
    max_le (h0 c (by linarith)) (h0 d (by linarith))⟩

def matrixRadius (m : Mat) : ℝ := Real.sqrt (frobSquare m)

theorem matrixRadius_continuous : Continuous matrixRadius :=
  Real.continuous_sqrt.comp frobSquare_continuous

theorem matrixRadius_sq (m : Mat) : matrixRadius m ^ 2 = frobSquare m :=
  Real.sq_sqrt (frobSquare_nonneg m)

theorem matrixRadius_pos_of_nonzero {m : Mat} (hm : m ≠ 0) : 0 < matrixRadius m :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (frobSquare_nonneg m)
    (fun h => hm ((frobSquare_eq_zero_iff m).mp h.symm)))

def radialMap (p : PositiveRay × matrixLink) : matrixConePunctured := by
  refine ⟨scaleMatrix p.1.val p.2.val,?_⟩
  have hm : frobSquare p.2.val = 1 := p.2.property.2
  refine ⟨?_,?_⟩
  · rw [determinant_scaleMatrix,p.2.property.1,mul_zero]
  · have h : frobSquare (scaleMatrix p.1.val p.2.val) ≠ 0 := by
      rw [frobSquare_scaleMatrix,hm,mul_one]
      exact pow_ne_zero _ (ne_of_gt p.1.property)
    exact fun hz => h ((frobSquare_eq_zero_iff _).mpr hz)

def radialInverse (m : matrixConePunctured) : PositiveRay × matrixLink := by
  let r := matrixRadius m.val
  have hr : 0 < r := matrixRadius_pos_of_nonzero m.property.2
  refine ⟨⟨r,hr⟩,⟨scaleMatrix r⁻¹ m.val,?_⟩⟩
  refine ⟨?_,?_⟩
  · rw [determinant_scaleMatrix,m.property.1,mul_zero]
  · rw [frobSquare_scaleMatrix,← matrixRadius_sq m.val]
    change (r⁻¹)^2 * r^2 = 1
    rw [← mul_pow,inv_mul_cancel₀ (ne_of_gt hr),one_pow]

theorem radialMap_continuous : Continuous radialMap := by
  exact (scaleMatrix_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem radialInverse_continuous : Continuous radialInverse := by
  have hr := matrixRadius_continuous.comp (continuous_subtype_val :
    Continuous (Subtype.val : matrixConePunctured → Mat))
  refine (hr.subtype_mk _).prodMk ?_
  refine (scaleMatrix_continuous.comp ((hr.inv₀ ?_).prodMk continuous_subtype_val)).subtype_mk _
  intro m
  exact ne_of_gt (matrixRadius_pos_of_nonzero m.property.2)

theorem radialInverse_radialMap (p : PositiveRay × matrixLink) :
    radialInverse (radialMap p) = p := by
  have hr : matrixRadius (scaleMatrix p.1.val p.2.val) = p.1.val := by
    unfold matrixRadius
    rw [frobSquare_scaleMatrix,p.2.property.2,mul_one,Real.sqrt_sq p.1.property.le]
  apply Prod.ext
  · exact Subtype.ext hr
  · apply Subtype.ext
    change scaleMatrix (matrixRadius (scaleMatrix p.1.val p.2.val))⁻¹
      (scaleMatrix p.1.val p.2.val) = p.2.val
    rw [hr,scaleMatrix_comp,inv_mul_cancel₀ (ne_of_gt p.1.property),scaleMatrix_one]

theorem radialMap_radialInverse (m : matrixConePunctured) :
    radialMap (radialInverse m) = m := by
  apply Subtype.ext
  change scaleMatrix (matrixRadius m.val) (scaleMatrix (matrixRadius m.val)⁻¹ m.val) = m.val
  rw [scaleMatrix_comp,mul_inv_cancel₀ (ne_of_gt (matrixRadius_pos_of_nonzero m.property.2)),
    scaleMatrix_one]

def puncturedDeterminantalConeHomeomorph :
    PositiveRay × matrixLink ≃ₜ matrixConePunctured :=
  ⟨⟨radialMap,radialInverse,radialInverse_radialMap,radialMap_radialInverse⟩,
    radialMap_continuous,radialInverse_continuous⟩

#print axioms frobSquare_scaleMatrix
#print axioms frobSquare_eq_zero_iff
#print axioms matrixLink_compact
#print axioms puncturedDeterminantalConeHomeomorph
end CannasHarness.Smooth.Ch25Conifold
