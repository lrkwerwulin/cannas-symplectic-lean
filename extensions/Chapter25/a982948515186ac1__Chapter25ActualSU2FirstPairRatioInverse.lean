import CannasHarness.Chapter25ActualUnitPhaseTwistedRatioInverse
import CannasHarness.Chapter25ActualSU2FirstPairRealLinearBlock

/-! The actual normalized first-pair ratio C₀₁/C₀₀, with precise inverse.
It solves the off-diagonal entry of C*K for a specified target, not the
full relation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
open Set Function ComplexConjugate
namespace CannasHarness.Smooth.Ch25SU2

private theorem normNormalizer_phase (z : Circle) (w : ℂ) :
    su2CommNormalizer 1 (fixedDiagonalPhase z*w) = su2CommNormalizer 1 w := by
  rw [su2CommNormalizer,commutatorRadicand,fixedDiagonalPhase_normSq]
  rfl

theorem nativeFirstPair_top_left_exact (z : Circle) (w : ℂ) :
    (fixedDiagonalFirstCommPath z w 1).val 0 0 =
      (su2CommNormalizer 1 w : ℂ)^2*phaseRatioDenom (z^2) (Complex.normSq w) := by
  rw [fixedDiagonalFirstCommPath_eq_product]
  change (su2Frame (su2CommNormalizer 1 (fixedDiagonalPhase z*w) : ℂ)
    ((su2CommNormalizer 1 (fixedDiagonalPhase z*w) : ℂ)*(1 : ℂ)*(fixedDiagonalPhase z*w)) *
    su2Frame (su2CommNormalizer 1 (-w) : ℂ)
      ((su2CommNormalizer 1 (-w) : ℂ)*(1 : ℂ)*(-w))) 0 0 = _
  rw [normNormalizer_phase,su2Frame_mul]
  have hn : su2CommNormalizer 1 (-w) = su2CommNormalizer 1 w := by
    simp [su2CommNormalizer,commutatorRadicand,Complex.normSq_neg]
  change (su2CommNormalizer 1 w : ℂ)*(su2CommNormalizer 1 (-w) : ℂ) -
    ((su2CommNormalizer 1 w : ℂ)*1*(fixedDiagonalPhase z*w)) *
      conj ((su2CommNormalizer 1 (-w) : ℂ)*1*(-w)) =
    (su2CommNormalizer 1 w : ℂ)^2*phaseRatioDenom (z^2) (Complex.normSq w)
  simp only [hn,map_mul,map_neg,Complex.conj_ofReal,mul_one,phaseRatioDenom,
    Circle.coe_pow,fixedDiagonalPhase,← Complex.mul_conj]
  ring

private theorem nativeNormFactor_ne_zero (w : ℂ) : (su2CommNormalizer 1 w : ℂ)^2 ≠ 0 :=
  pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero
    (ne_of_gt (Real.sqrt_pos.mpr (commutatorRadicand_pos 1 w)))))

theorem nativeFirstPair_top_left_ne_zero (z : Circle) {w : ℂ} (hw : w ∈ radialUnitDisk) :
    (fixedDiagonalFirstCommPath z w 1).val 0 0 ≠ 0 := by
  rw [nativeFirstPair_top_left_exact]
  exact mul_ne_zero (nativeNormFactor_ne_zero w)
    (phaseRatioDenom_ne_zero (z^2) (Complex.normSq_nonneg w) hw)

def nativeFirstPairRatio (z : Circle) (w : ℂ) : ℂ :=
  (fixedDiagonalFirstCommPath z w 1).val 0 1 / (fixedDiagonalFirstCommPath z w 1).val 0 0

theorem nativeFirstPairRatio_eq (z : Circle) (w : ℂ) :
    nativeFirstPairRatio z w = (fixedDiagonalPhase z-1)*complexPhaseRatio (z^2) w := by
  rw [nativeFirstPairRatio,fixedDiagonalFirstCommPath_offDiagonal_exact,nativeFirstPair_top_left_exact]
  simp only [Complex.ofReal_one,mul_one,complexPhaseRatio]
  rw [mul_div_mul_left _ _ (nativeNormFactor_ne_zero w),mul_div_assoc]

def nativeFirstPairRatioTarget (z : Circle) : Set ℂ :=
  {s | (fixedDiagonalPhase z-1)⁻¹*s ∈ phaseRatioTarget (z^2)}

theorem nativeFirstPairRatioTarget_exact (z : Circle) (s : ℂ) :
    s ∈ nativeFirstPairRatioTarget z ↔
      ‖(1+(z : ℂ)^2)*((fixedDiagonalPhase z-1)⁻¹*s)‖ < 1 := by
  change (fixedDiagonalPhase z-1)⁻¹*s ∈ phaseRatioTarget (z^2) ↔ _
  rw [phaseRatioTarget_norm,Circle.coe_pow]

private theorem linearPhaseRatioTarget_iff (z : Circle) (hz : z^2 ≠ 1) (s : ℂ) :
    s ∈ phaseRatioTarget (z^2) ↔
      fixedDiagonalFirstRealBlock z hz s ∈ nativeFirstPairRatioTarget z := by
  change s ∈ phaseRatioTarget (z^2) ↔
    (fixedDiagonalPhase z-1)⁻¹*((fixedDiagonalPhase z-1)*s) ∈ phaseRatioTarget (z^2)
  rw [←mul_assoc,inv_mul_cancel₀ (fixedDiagonalFirstBlock_scalar_ne_zero z hz),one_mul]

def nativeFirstPairRatioHomeomorph (z : Circle) (hz : z^2 ≠ 1) :
    ↥radialUnitDisk ≃ₜ ↥(nativeFirstPairRatioTarget z) :=
  (complexPhaseRatioHomeomorph (z^2)).trans
    ((fixedDiagonalFirstRealBlock z hz).toHomeomorph.subtype (linearPhaseRatioTarget_iff z hz))

theorem nativeFirstPairRatioHomeomorph_apply (z : Circle) (hz : z^2 ≠ 1) (w : ↥radialUnitDisk) :
    (nativeFirstPairRatioHomeomorph z hz w).val = nativeFirstPairRatio z w.val :=
  (nativeFirstPairRatio_eq z w.val).symm

theorem nativeFirstPairRatioHomeomorph_inv_apply (z : Circle) (hz : z^2 ≠ 1)
    (s : ↥(nativeFirstPairRatioTarget z)) :
    ((nativeFirstPairRatioHomeomorph z hz).symm s).val =
      let q := (fixedDiagonalPhase z-1)⁻¹*s.val
      q*phaseRatioDenom (z^2) (ratioInverseX (z^2) q) := rfl

theorem nativeFirstPairRatio_existsUnique (z : Circle) (hz : z^2 ≠ 1) {s : ℂ}
    (hs : s ∈ nativeFirstPairRatioTarget z) :
    ∃! w : ℂ, w ∈ radialUnitDisk ∧ nativeFirstPairRatio z w = s := by
  let E := nativeFirstPairRatioHomeomorph z hz
  let y : ↥(nativeFirstPairRatioTarget z) := ⟨s,hs⟩
  let x := E.symm y
  have hxy : E x = y := E.apply_symm_apply y
  refine ⟨x.val,⟨x.property,?_⟩,?_⟩
  · exact (nativeFirstPairRatioHomeomorph_apply z hz x).symm.trans (congrArg Subtype.val hxy)
  · intro w hw
    let a : ↥radialUnitDisk := ⟨w,hw.1⟩
    have ha : E a = y := Subtype.ext ((nativeFirstPairRatioHomeomorph_apply z hz a).trans hw.2)
    exact congrArg Subtype.val (E.injective (ha.trans hxy.symm))

theorem nativeFirstPair_mul_entry_zero_iff_ratio (z : Circle) (K : SU2) {w : ℂ}
    (hw : w ∈ radialUnitDisk) (hK : K.val 1 1 ≠ 0) :
    (fixedDiagonalFirstCommPath z w 1*K).val 0 1 = 0 ↔
      nativeFirstPairRatio z w = -K.val 0 1 / K.val 1 1 := by
  let C := (fixedDiagonalFirstCommPath z w 1).val
  have hC : C 0 0 ≠ 0 := nativeFirstPair_top_left_ne_zero z hw
  change (C*K.val) 0 1=0 ↔ C 0 1/C 0 0 = -K.val 0 1/K.val 1 1
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  have he : C 0 0*K.val 0 1+C 0 1*K.val 1 1 =
      C 0 0*(K.val 0 1+(C 0 1/C 0 0)*K.val 1 1) := by
    field_simp [hC]
  rw [he]
  constructor
  · intro h
    have hp := (mul_eq_zero.mp h).resolve_left hC
    apply (eq_div_iff hK).mpr
    linear_combination hp
  · intro h
    rw [h,div_mul_cancel₀ _ hK,add_neg_cancel,mul_zero]

theorem nativeFirstPair_mul_offDiagonal_elimination (z : Circle) (hz : z^2 ≠ 1)
    (K : SU2) (hK : K.val 1 1 ≠ 0)
    (ht : -K.val 0 1/K.val 1 1 ∈ nativeFirstPairRatioTarget z) :
    ∃! w : ℂ, w ∈ radialUnitDisk ∧ (fixedDiagonalFirstCommPath z w 1*K).val 0 1=0 := by
  obtain ⟨w,⟨hw,hr⟩,hu⟩ := nativeFirstPairRatio_existsUnique z hz ht
  refine ⟨w,⟨hw,(nativeFirstPair_mul_entry_zero_iff_ratio z K hw hK).mpr hr⟩,?_⟩
  intro v hv
  exact hu v ⟨hv.1,(nativeFirstPair_mul_entry_zero_iff_ratio z K hv.1 hK).mp hv.2⟩

#print axioms nativeFirstPair_top_left_exact
#print axioms nativeFirstPair_top_left_ne_zero
#print axioms nativeFirstPairRatioHomeomorph
#print axioms nativeFirstPairRatioHomeomorph_inv_apply
#print axioms nativeFirstPair_mul_offDiagonal_elimination
end CannasHarness.Smooth.Ch25SU2
