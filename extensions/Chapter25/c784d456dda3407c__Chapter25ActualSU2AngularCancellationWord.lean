import CannasHarness.Chapter25ActualSU2TwoCommutatorAngularJet

/-! Opposite unit particle angular momenta cancel, but the exact matrix
word of the specified native SU(2) paths is nontrivial for every t ≠ 0.
This is not a claim about other corrected families or a slice theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
open ComplexConjugate
namespace CannasHarness.Smooth.Ch25SU2

def reciprocalPhaseScale (t : ℝ) : ℝ := ((1+t^2)^2)⁻¹

theorem reciprocalPhaseScale_pos (t : ℝ) : 0 < reciprocalPhaseScale t := by
  exact inv_pos.mpr (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)) _)

private theorem unit_norm_commScalar (t : ℝ) (u v : ℂ)
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1) :
    commutatorScalar t u v = (reciprocalPhaseScale t : ℂ) := by
  have h (w : ℂ) (hw : Complex.normSq w = 1) :
      su2CommNormalizer t w ^ 2 = (1+t^2)⁻¹ := by
    unfold su2CommNormalizer commutatorRadicand
    rw [hw,mul_one,inv_pow,Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg t))]
  have hreal : ((1+t^2)⁻¹)*((1+t^2)⁻¹) = reciprocalPhaseScale t := by
    rw [← pow_two,inv_pow]
    rfl
  unfold commutatorScalar
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,h u hu,h v hv,← Complex.ofReal_mul,hreal]

private theorem phaseI_constants :
    commutatorBeta 1 Complex.I = ⟨0,2⟩ ∧
    commutatorBeta 1 (-Complex.I) = ⟨0,-2⟩ ∧
    commutatorRemainderDiag 1 Complex.I = ⟨-2,0⟩ ∧
    commutatorRemainderDiag 1 (-Complex.I) = ⟨-2,0⟩ ∧
    commutatorGamma 1 Complex.I = ⟨2,-2⟩ ∧
    commutatorGamma 1 (-Complex.I) = ⟨2,2⟩ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply Complex.ext <;>
      norm_num [commutatorBeta,commutatorRemainderDiag,commutatorGamma,pow_two,
        Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
        Complex.sub_im,Complex.conj_re,Complex.conj_im]

def cancellationA (t : ℝ) : ℂ :=
  ⟨1-2*t^4*reciprocalPhaseScale t,2*t^2*reciprocalPhaseScale t⟩

def cancellationB (t : ℝ) : ℂ :=
  ⟨2*t^3*reciprocalPhaseScale t,-(2*t^3*reciprocalPhaseScale t)⟩

private theorem positive_I_actual_commutator (t : ℝ) :
    (su2PairCommutator (rationalSU2Path 1 t,rationalSU2Path Complex.I t)).val =
      su2Frame (cancellationA t) (cancellationB t) := by
  obtain ⟨h₁,_,h₃,_,h₅,_⟩ := phaseI_constants
  have hn : commutatorScalar t 1 Complex.I = (reciprocalPhaseScale t : ℂ) :=
    unit_norm_commScalar t _ _ Complex.normSq_one Complex.normSq_I
  rw [normalized_su2_commutator_exact]
  apply congrArg₂ su2Frame
  · rw [commutatorSecondCurve,hn,h₁,h₃]
    apply Complex.ext <;>
      simp [cancellationA,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;>
      ring
  · rw [commutatorThirdCurve,hn,h₅]
    apply Complex.ext <;>
      simp [cancellationB,pow_succ,Complex.mul_re,Complex.mul_im] <;> ring

private theorem negative_I_actual_commutator (t : ℝ) :
    (su2PairCommutator (rationalSU2Path 1 t,rationalSU2Path (-Complex.I) t)).val =
      su2Frame (conj (cancellationA t)) (conj (cancellationB t)) := by
  obtain ⟨_,h₂,_,h₄,_,h₆⟩ := phaseI_constants
  have hn : commutatorScalar t 1 (-Complex.I) = (reciprocalPhaseScale t : ℂ) :=
    unit_norm_commScalar t _ _ Complex.normSq_one (by simp [Complex.normSq_neg,Complex.normSq_I])
  rw [normalized_su2_commutator_exact]
  apply congrArg₂ su2Frame
  · rw [commutatorSecondCurve,hn,h₂,h₄]
    apply Complex.ext <;>
      simp [cancellationA,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
        Complex.conj_re,Complex.conj_im] <;>
      ring
  · rw [commutatorThirdCurve,hn,h₆]
    apply Complex.ext <;>
      simp [cancellationB,pow_succ,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;>
      ring

private theorem cancellation_frame_unit (t : ℝ) :
    cancellationA t * conj (cancellationA t) +
      cancellationB t * conj (cancellationB t) = 1 := by
  have h₀ := (su2PairCommutator
    (rationalSU2Path 1 t,rationalSU2Path Complex.I t)).property.1
  rw [positive_I_actual_commutator] at h₀
  have h := Matrix.mem_unitaryGroup_iff.mp h₀
  rw [su2Frame_star,su2Frame_mul] at h
  have he := congrArg (fun A : Matrix2 => A 0 0) h
  change cancellationA t*conj (cancellationA t) -
    cancellationB t*conj (-cancellationB t) = 1 at he
  simpa only [map_neg,mul_neg,sub_neg_eq_add] using he

def cancellationRelator (z : Circle) (t : ℝ) : SU2 :=
  genusThreeCommRelator (genusThreeCommutatorVariation z 1 Complex.I 1 (-Complex.I) t)

theorem cancellation_literal_angular_zero :
    literalTwoParticleAngular 1 Complex.I 1 (-Complex.I) = 0 := by
  norm_num [literalTwoParticleAngular,literalPairAngular,Complex.neg_re,Complex.neg_im]

theorem cancellationRelator_entry_exact (z : Circle) (t : ℝ) :
    (cancellationRelator z t).val 0 0 =
      ⟨1-8*t^6*(reciprocalPhaseScale t)^2,8*t^6*(reciprocalPhaseScale t)^2⟩ := by
  have h₀ : su2PairCommutator (stockCircleTorus z,1) = 1 := by simp [su2PairCommutator]
  change ((su2PairCommutator (stockCircleTorus z,1) *
    su2PairCommutator (rationalSU2Path 1 t,rationalSU2Path Complex.I t) *
    su2PairCommutator (rationalSU2Path 1 t,rationalSU2Path (-Complex.I) t)).val) 0 0 = _
  rw [h₀,one_mul]
  change ((su2PairCommutator (rationalSU2Path 1 t,rationalSU2Path Complex.I t)).val *
    (su2PairCommutator (rationalSU2Path 1 t,rationalSU2Path (-Complex.I) t)).val) 0 0 = _
  rw [positive_I_actual_commutator,negative_I_actual_commutator,su2Frame_mul]
  change cancellationA t*conj (cancellationA t) - cancellationB t*conj (conj (cancellationB t)) = _
  rw [Complex.conj_conj]
  calc
    _ = 1-cancellationB t*conj (cancellationB t)-cancellationB t*cancellationB t := by
      have h := cancellation_frame_unit t
      linear_combination h
    _ = _ := by
      apply Complex.ext <;>
        simp [cancellationB,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
          Complex.conj_re,Complex.conj_im] <;> ring

theorem cancellationRelator_im_pos (z : Circle) {t : ℝ} (ht : t ≠ 0) :
    0 < ((cancellationRelator z t).val 0 0).im := by
  rw [cancellationRelator_entry_exact]
  change 0 < 8*t^6*(reciprocalPhaseScale t)^2
  have ht₆ : 0 < t^6 := by
    rw [show t^6 = (t^3)^2 by ring]
    exact sq_pos_of_ne_zero (pow_ne_zero _ ht)
  exact mul_pos (mul_pos (by norm_num) ht₆) (pow_pos (reciprocalPhaseScale_pos t) _)

theorem cancellationRelator_ne_one (z : Circle) {t : ℝ} (ht : t ≠ 0) :
    cancellationRelator z t ≠ 1 := by
  intro h
  have hp := cancellationRelator_im_pos z ht
  rw [h] at hp
  have he : (((1 : SU2).val 0 0)).im = 0 := by simp
  exact (lt_irrefl (0 : ℝ)) (he ▸ hp)

theorem cancellationRelator_at_one (z : Circle) :
    (cancellationRelator z 1).val 0 0 = ⟨1/2,1/2⟩ := by
  rw [cancellationRelator_entry_exact]
  apply Complex.ext <;> norm_num [reciprocalPhaseScale]

#print axioms cancellation_literal_angular_zero
#print axioms cancellationRelator_entry_exact
#print axioms cancellationRelator_im_pos
#print axioms cancellationRelator_ne_one
#print axioms cancellationRelator_at_one
end CannasHarness.Smooth.Ch25SU2
