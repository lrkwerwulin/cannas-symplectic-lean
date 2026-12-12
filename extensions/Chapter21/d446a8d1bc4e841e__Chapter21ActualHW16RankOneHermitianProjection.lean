import CannasHarness.Chapter21ActualHW16HermitianSpectrumManifolds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! HW16 (4): the actual projector onto a one-dimensional complex subspace. Its
formula is independent of the representative; equality of projectors recovers
the line. The hyperplane kernel uses the Hermitian dot product. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "V" => ι → ℂ
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

omit [DecidableEq ι] in
def hw16ProjectiveEnergy (v : V) : ℝ := ∑ i, Complex.normSq (v i)

omit [DecidableEq ι] in
theorem hw16ProjectiveEnergy_pos {v : V} (hv : v ≠ 0) : 0 < hw16ProjectiveEnergy v := by
  have ht : ∃ i : ι, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := ht
  have h := Finset.single_le_sum
    (s := (Finset.univ : Finset ι)) (f := fun j => Complex.normSq (v j))
    (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
  exact (lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (fun q => hi (Complex.normSq_eq_zero.mp q)))).trans_le h

omit [DecidableEq ι] in
theorem hw16ProjectiveEnergy_dot (v : V) :
    (star v ⬝ᵥ v) = (hw16ProjectiveEnergy v : ℂ) := by
  unfold hw16ProjectiveEnergy dotProduct
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  change star (v i) * v i = _
  rw [mul_comm,Complex.star_def,Complex.mul_conj]

omit [DecidableEq ι] in
theorem hw16ProjectiveEnergy_smul (c : ℂ) (v : V) :
    hw16ProjectiveEnergy (c • v) = Complex.normSq c * hw16ProjectiveEnergy v := by
  simp only [hw16ProjectiveEnergy,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Finset.mul_sum]

omit [DecidableEq ι] in
def hw16RankOneProjection (v : V) : M :=
  ((hw16ProjectiveEnergy v : ℂ)⁻¹) • Matrix.vecMulVec v (star v)

omit [DecidableEq ι] in
theorem hw16RankOneProjection_apply (v : V) (i j : ι) :
    hw16RankOneProjection v i j = (hw16ProjectiveEnergy v : ℂ)⁻¹ * (v i * star (v j)) := rfl

omit [DecidableEq ι] in
theorem hw16RankOneProjection_conjTranspose (v : V) :
    (hw16RankOneProjection v)ᴴ = hw16RankOneProjection v := by
  ext i j
  rw [Matrix.conjTranspose_apply,hw16RankOneProjection_apply,hw16RankOneProjection_apply,
    star_mul,star_mul,star_star,star_inv₀,Complex.star_def,Complex.conj_ofReal]
  ring

omit [DecidableEq ι] in
theorem hw16RankOneProjection_smul (c : ℂ) (hc : c ≠ 0) (v : V) (hv : v ≠ 0) :
    hw16RankOneProjection (c • v) = hw16RankOneProjection v := by
  have hE : (hw16ProjectiveEnergy v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hw16ProjectiveEnergy_pos hv).ne'
  have hC : (Complex.normSq c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fun h => hc (Complex.normSq_eq_zero.mp h))
  have hc' : c * star c = (Complex.normSq c : ℂ) := by rw [Complex.star_def,Complex.mul_conj]
  ext i j
  rw [hw16RankOneProjection_apply,hw16RankOneProjection_apply,
    hw16ProjectiveEnergy_smul,Complex.ofReal_mul]
  simp only [Pi.smul_apply,smul_eq_mul,star_mul]
  field_simp
  linear_combination (v i * star (v j)) * hc'

omit [DecidableEq ι] in
theorem hw16RankOneProjection_mulVec (v x : V) :
    hw16RankOneProjection v *ᵥ x = ((hw16ProjectiveEnergy v : ℂ)⁻¹ * (star v ⬝ᵥ x)) • v := by
  unfold hw16RankOneProjection
  rw [Matrix.smul_mulVec,Matrix.vecMulVec_mulVec]
  funext i
  change (hw16ProjectiveEnergy v : ℂ)⁻¹ * (v i * (star v ⬝ᵥ x)) =
    ((hw16ProjectiveEnergy v : ℂ)⁻¹ * (star v ⬝ᵥ x)) * v i
  ring

omit [DecidableEq ι] in
theorem hw16RankOneProjection_mulVec_self (v : V) (hv : v ≠ 0) :
    hw16RankOneProjection v *ᵥ v = v := by
  have hE : (hw16ProjectiveEnergy v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hw16ProjectiveEnergy_pos hv).ne'
  rw [hw16RankOneProjection_mulVec,hw16ProjectiveEnergy_dot,inv_mul_cancel₀ hE,one_smul]

omit [DecidableEq ι] in
theorem hw16RankOneProjection_idempotent (v : V) (hv : v ≠ 0) :
    hw16RankOneProjection v * hw16RankOneProjection v = hw16RankOneProjection v := by
  apply Matrix.mulVec_injective
  funext x
  calc
    (hw16RankOneProjection v * hw16RankOneProjection v) *ᵥ x =
        hw16RankOneProjection v *ᵥ (((hw16ProjectiveEnergy v : ℂ)⁻¹ * (star v ⬝ᵥ x)) • v) := by
      rw [← Matrix.mulVec_mulVec,hw16RankOneProjection_mulVec v x]
    _ = _ := by rw [Matrix.mulVec_smul,hw16RankOneProjection_mulVec_self _ hv,hw16RankOneProjection_mulVec]

omit [DecidableEq ι] in
theorem hw16RankOneProjection_trace (v : V) (hv : v ≠ 0) :
    Matrix.trace (hw16RankOneProjection v) = 1 := by
  have hE : (hw16ProjectiveEnergy v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hw16ProjectiveEnergy_pos hv).ne'
  unfold hw16RankOneProjection
  rw [Matrix.trace_smul,Matrix.trace_vecMulVec,dotProduct_comm,hw16ProjectiveEnergy_dot,
    smul_eq_mul,inv_mul_cancel₀ hE]

omit [DecidableEq ι] in
theorem hw16RankOneProjection_eq_iff_line (v w : V) (hv : v ≠ 0) (hw : w ≠ 0) :
    hw16RankOneProjection v = hw16RankOneProjection w ↔ ∃ c : ℂ, v = c • w := by
  constructor
  · intro h
    exact ⟨_, (hw16RankOneProjection_mulVec_self v hv).symm.trans
      ((congrArg (fun T : M => T *ᵥ v) h).trans (hw16RankOneProjection_mulVec w v))⟩
  · rintro ⟨c,rfl⟩
    have hc : c ≠ 0 := fun hc => hv (by simp [hc])
    exact hw16RankOneProjection_smul c hc w hw

omit [DecidableEq ι] in
theorem hw16RankOneProjection_kernel (v x : V) (hv : v ≠ 0) :
    hw16RankOneProjection v *ᵥ x = 0 ↔ (star v ⬝ᵥ x) = 0 := by
  have hE : (hw16ProjectiveEnergy v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hw16ProjectiveEnergy_pos hv).ne'
  rw [hw16RankOneProjection_mulVec,smul_eq_zero]
  simp [hE,hv]

omit [DecidableEq ι] in
def hw16RankOneHermitianProjection (v : V) : H :=
  ⟨hw16RankOneProjection v,selfAdjoint.mem_iff.mpr
    ((Matrix.star_eq_conjTranspose _).trans (hw16RankOneProjection_conjTranspose v))⟩

theorem homework16_4_constantSpectrum_eq_singleton (b : ℝ) :
    hw16HermitianFixedSpectrum (fun _ : ι => b) = {hw16RealDiagonal (fun _ : ι => b)} := by
  rw [homework16_1_fixedSpectrum_eq_actualUnitaryOrbit]
  ext ξ
  constructor
  · rintro ⟨A,hA⟩
    change A • hw16RealDiagonal (fun _ : ι => b) = ξ at hA
    have hd : (hw16RealDiagonal (fun _ : ι => b) : M) = (b : ℂ) • (1 : M) := by
      ext i j
      change Matrix.diagonal (fun _ : ι => (b:ℂ)) i j = (b:ℂ) * (1:M) i j
      by_cases h : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,mul_one]
      · rw [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h,mul_zero]
    have he : A • hw16RealDiagonal (fun _ : ι => b) = hw16RealDiagonal (fun _ : ι => b) := by
      apply Subtype.ext
      change (A:M) * (hw16RealDiagonal (fun _ : ι => b) : M) * (A:M)ᴴ = _
      have hU : (A:M) * (A:M)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp A.property
      rw [hd,Matrix.mul_smul,mul_one,Matrix.smul_mul,hU]
    exact Set.mem_singleton_iff.mpr (hA.symm.trans he)
  · rintro rfl
    exact ⟨1,one_smul U _⟩

#print axioms hw16RankOneProjection_smul
#print axioms hw16RankOneProjection_idempotent
#print axioms hw16RankOneProjection_trace
#print axioms hw16RankOneProjection_eq_iff_line
#print axioms hw16RankOneProjection_kernel
#print axioms homework16_4_constantSpectrum_eq_singleton
end CannasHarness.Smooth.Ch21HW16
