import CannasHarness.Chapter16ActualProjectiveVeroneseAtlasEmbedding
import CannasHarness.Chapter16ActualProjectiveUnitaryHermitianKernel
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! For the literal two Veronese graph maps the real FS pullback equals
twice the source FS. Both affine Hermitian arguments use the genuine
polynomial Fréchet differential and the exact original normalization. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
noncomputable section
open Set Function ContinuousLinearMap
open scoped BigOperators ComplexConjugate ContDiff Manifold
namespace CannasHarness.Ch16ProjectiveVeronese
open Chapter24ActualOrdinaryProjectiveAtlas Ch16ProjectiveLinearHyperplane Ch16HW12Log
local notation "V" => OrdinaryProjectiveModel
local notation "w" => veroneseWeight
local notation "P" => (actualProjectiveComplexCoordinate (0 : Fin 1))
local notation "f" => veroneseAffine
local notation "G" => (hw12FSFiniteHermitian (n := 1))
local notation "H" => (hw12FSFiniteHermitian (n := 0))
local notation "Den₂" => (hw12FSAffineDenominator (n := 1))
local notation "Den₁" => (hw12FSAffineDenominator (n := 0))
local notation "R" => fun x : V 1 => Complex.normSq (x 0)

def veroneseAffineJet (b : Bool) (z : V 1) : V 1 →L[ℂ] V 2 :=
  ContinuousLinearMap.pi (fun k => if k = veroneseLinearIndex b then w • P else (2*z 0) • P)

@[simp] theorem veroneseAffineJet_linear (b : Bool) (z u : V 1) :
    veroneseAffineJet b z u (veroneseLinearIndex b) = w * u 0 := by
  rw [veroneseAffineJet,ContinuousLinearMap.pi_apply,if_pos rfl]
  rfl

@[simp] theorem veroneseAffineJet_square (b : Bool) (z u : V 1) :
    veroneseAffineJet b z u (veroneseSquareIndex b) = 2 * z 0 * u 0 := by
  have h : veroneseSquareIndex b ≠ veroneseLinearIndex b := by cases b <;> decide
  rw [veroneseAffineJet,ContinuousLinearMap.pi_apply,if_neg h]
  rfl

theorem veroneseAffine_hasFDerivAt (b : Bool) (z : V 1) :
    HasFDerivAt (f b) (veroneseAffineJet b z) z := by
  have h₀ : HasFDerivAt (P : V 1 → ℂ) P z := ContinuousLinearMap.hasFDerivAt P
  have h₁ : HasFDerivAt (fun x : V 1 => w * x 0) (w • P) z := h₀.const_smul w
  have h₂ : HasFDerivAt (fun x : V 1 => (x 0)^2) ((2*z 0) • P) z := by
    have h₂ := h₀.pow 2
    change HasFDerivAt (fun x : V 1 => (x 0)^2) (((2 : ℕ) • (z 0)^1) • P) z at h₂
    simpa only [pow_one,nsmul_eq_mul,Nat.cast_ofNat] using h₂
  apply hasFDerivAt_pi'.mpr
  intro k
  cases b <;> fin_cases k
  · exact h₁
  · exact h₂
  · exact h₂
  · exact h₁

theorem veroneseAffine_fderiv_real (b : Bool) (z : V 1) :
    fderiv ℝ (f b) z = (veroneseAffineJet b z).restrictScalars ℝ :=
  ((veroneseAffine_hasFDerivAt b z).restrictScalars ℝ).fderiv

theorem veroneseWeight_normSq : Complex.normSq w = 2 := by
  rw [veroneseWeight,Complex.normSq_ofReal,← pow_two,Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

theorem veronese_FSFiniteHermitian_source (u v : V 1) :
    H u v = conj (u 0) * v 0 := by
  rw [hw12FSFiniteHermitian,Fin.sum_univ_one]

theorem veronese_FSFiniteHermitian_target (b : Bool) (u v : V 2) :
    G u v =
      conj (u (veroneseLinearIndex b)) * v (veroneseLinearIndex b) +
        conj (u (veroneseSquareIndex b)) * v (veroneseSquareIndex b) := by
  rw [hw12FSFiniteHermitian,Fin.sum_univ_two]
  cases b
  · rfl
  · exact add_comm _ _

theorem veronese_denominator_source (z : V 1) : Den₁ z = R z + 1 := by
  rw [hw12FSAffineDenominator,hw12OriginalAffineSquareSum,Fin.sum_univ_one]

theorem veronese_denominator_target (b : Bool) (z : V 1) : Den₂ (f b z) = (R z +1)^2 := by
  rw [hw12FSAffineDenominator,hw12OriginalAffineSquareSum,Fin.sum_univ_two]
  have hs : Complex.normSq (w * z 0) = 2 * R z := by
    rw [Complex.normSq_mul,veroneseWeight_normSq]
  have ht : Complex.normSq ((z 0)^2) = (R z)^2 := by rw [map_pow]
  cases b <;> change _ = _
  · change Complex.normSq (w*z 0)+Complex.normSq ((z 0)^2)+1 = _
    rw [hs,ht]
    ring
  · change Complex.normSq ((z 0)^2)+Complex.normSq (w*z 0)+1 = _
    rw [hs,ht]
    ring

theorem veronese_FSFiniteHermitian_jetJet (b : Bool) (z u v : V 1) :
    G (veroneseAffineJet b z u) (veroneseAffineJet b z v) =
      (↑(2+4*R z) : ℂ) * H u v := by
  rw [veronese_FSFiniteHermitian_target b,veronese_FSFiniteHermitian_source]
  simp only [veroneseAffineJet_linear,veroneseAffineJet_square,map_mul,map_ofNat,
    veroneseWeight_conj,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  calc
    _ = (w^2 + 4*(z 0 * conj (z 0))) * (conj (u 0)*v 0) := by ring
    _ = _ := by rw [veroneseWeight_sq,Complex.mul_conj]

theorem veronese_FSFiniteHermitian_RepJet (b : Bool) (z u : V 1) :
    G (f b z) (veroneseAffineJet b z u) =
      (↑(2*(R z+1)) : ℂ) * H z u := by
  rw [veronese_FSFiniteHermitian_target b,veronese_FSFiniteHermitian_source]
  simp only [veroneseAffine_linear,veroneseAffine_square,veroneseAffineJet_linear,veroneseAffineJet_square,
    map_mul,map_pow,veroneseWeight_conj,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat]
  calc
    _ = (w^2 + 2*(z 0 * conj (z 0))) * (conj (z 0)*u 0) := by ring
    _ = _ := by rw [veroneseWeight_sq,Complex.mul_conj]; ring

theorem veronese_FSFiniteHermitian_source_product (z u v : V 1) :
    H u z * H z v = (R z : ℂ) * H u v := by
  simp only [veronese_FSFiniteHermitian_source]
  calc
    _ = (z 0 * conj (z 0)) * (conj (u 0)*v 0) := by ring
    _ = _ := by rw [Complex.mul_conj]

theorem veronese_FSFiniteHermitian_target_product (b : Bool) (z u v : V 1) :
    G (veroneseAffineJet b z u) (f b z) * G (f b z) (veroneseAffineJet b z v) =
      ((4*(R z+1)^2*R z : ℝ) : ℂ) * H u v := by
  rw [hw12FSFiniteHermitian_conj_swap (veroneseAffineJet b z u) (f b z),
    veronese_FSFiniteHermitian_RepJet,veronese_FSFiniteHermitian_RepJet]
  have he : conj ((↑(2*(R z+1)) : ℂ) * H z u) = (↑(2*(R z+1)) : ℂ) * H u z := by
    rw [map_mul,Complex.conj_ofReal,← hw12FSFiniteHermitian_conj_swap u z]
  rw [he]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat]
  calc
    _ = (2*(↑(R z)+1))^2 * (H u z * H z v) := by ring
    _ = _ := by rw [veronese_FSFiniteHermitian_source_product]; ring

/-- Both written affine branches preserve the same signed normalization with
factor exactly two, on all genuine real tangent arguments. -/
theorem actualVeroneseAffine_fs_factor_two (b : Bool) (z u v : V 1) :
    hw12ActualAmbientFS (f b z) ![fderiv ℝ (f b) z u,fderiv ℝ (f b) z v] =
      2 * hw12ActualAmbientFS z ![u,v] := by
  rw [veroneseAffine_fderiv_real]
  change hw12ActualAmbientFS (f b z) ![veroneseAffineJet b z u,veroneseAffineJet b z v] =
    2 * hw12ActualAmbientFS z ![u,v]
  rw [hw12ActualAmbientFS_finiteHermitian_im,hw12ActualAmbientFS_finiteHermitian_im,
    veronese_denominator_source,veronese_denominator_target,veronese_FSFiniteHermitian_jetJet,
    veronese_FSFiniteHermitian_source_product,veronese_FSFiniteHermitian_target_product]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  have h : R z + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) zero_lt_one).ne'
  field_simp [h]
  ring

#print axioms veroneseAffine_hasFDerivAt
#print axioms veroneseAffine_fderiv_real
#print axioms veronese_denominator_target
#print axioms veronese_FSFiniteHermitian_jetJet
#print axioms veronese_FSFiniteHermitian_RepJet
#print axioms veronese_FSFiniteHermitian_target_product
#print axioms actualVeroneseAffine_fs_factor_two
end CannasHarness.Ch16ProjectiveVeronese
