import CannasHarness.Chapter26ActualCompactSymplecticAlgebra
import Mathlib.Algebra.Star.Unitary
import Mathlib.Tactic.NormNum

/-! Ordinary Cayley in the noncommutative real Hamilton quaternion array
ring. The domain is expressed using actual two-sided ring units, not the
commutative adjugate matrix inverse. The group here is exactly unitary. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Matrix
open scoped Matrix Quaternion Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℍ[ℝ]

def spCayleyPlus (A : Mat) : Mat := (1+A) * (1-A)⁻¹ʳ

def spCayleyMinus (Q : Mat) : Mat := (Q-1) * (Q+1)⁻¹ʳ

private theorem spCayley_cancelRight {B X Y : Mat} (hB : IsUnit B) (h : X*B = Y*B) : X=Y := by
  simpa only [Ring.mul_inverse_cancel_right B _ hB] using congrArg (fun T : Mat => T*B⁻¹ʳ) h

private theorem spCayley_cancelLeft {B X Y : Mat} (hB : IsUnit B) (h : B*X = B*Y) : X=Y := by
  simpa only [Ring.inverse_mul_cancel_left B _ hB] using congrArg (fun T : Mat => B⁻¹ʳ*T) h

theorem spCayleyPlus_mul (A : Mat) (hA : IsUnit (1-A)) :
    spCayleyPlus A * (1-A) = 1+A := by
  rw [spCayleyPlus,Ring.inverse_mul_cancel_right _ _ hA]

theorem spCayleyMinus_mul (Q : Mat) (hQ : IsUnit (Q+1)) :
    spCayleyMinus Q * (Q+1) = Q-1 := by
  rw [spCayleyMinus,Ring.inverse_mul_cancel_right _ _ hQ]

theorem spCayley_two_ones_isUnit : IsUnit (1+1 : Mat) := by
  have hu : IsUnit (1+1:ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa only [map_add,map_one] using hu.map (algebraMap ℝ Mat)

private theorem spCayley_goodLeft_of_mul_two {B C : Mat} (hC : IsUnit C) (e : B*C = 1+1) :
    IsUnit B := by
  have h : B = (1+1)*C⁻¹ʳ := by rw [← e, Ring.mul_inverse_cancel_right C B hC]
  rw [h]
  exact spCayley_two_ones_isUnit.mul hC.ringInverse

theorem spCayleyPlus_add_one_mul (A : Mat) (hA : IsUnit (1-A)) :
    (spCayleyPlus A + 1)*(1-A) = 1+1 := by
  rw [add_mul,spCayleyPlus_mul A hA,one_mul]
  noncomm_ring

theorem spCayley_one_sub_minus_mul (Q : Mat) (hQ : IsUnit (Q+1)) :
    (1-spCayleyMinus Q)*(Q+1) = 1+1 := by
  rw [sub_mul,spCayleyMinus_mul Q hQ,one_mul]
  noncomm_ring

theorem spCayleyPlus_domain_to_inverse (A : Mat) (hA : IsUnit (1-A)) :
    IsUnit (spCayleyPlus A + 1) :=
  spCayley_goodLeft_of_mul_two hA (spCayleyPlus_add_one_mul A hA)

theorem spCayleyMinus_domain_to_inverse (Q : Mat) (hQ : IsUnit (Q+1)) :
    IsUnit (1-spCayleyMinus Q) :=
  spCayley_goodLeft_of_mul_two hQ (spCayley_one_sub_minus_mul Q hQ)

theorem spCayleyMinus_cayleyPlus (A : Mat) (hA : IsUnit (1-A)) :
    spCayleyMinus (spCayleyPlus A) = A := by
  apply spCayley_cancelRight (spCayleyPlus_domain_to_inverse A hA)
  rw [spCayleyMinus_mul _ (spCayleyPlus_domain_to_inverse A hA)]
  apply spCayley_cancelRight hA
  calc
    (spCayleyPlus A - 1)*(1-A) = A+A := by
      rw [sub_mul,spCayleyPlus_mul A hA,one_mul]
      noncomm_ring
    _ = A * ((spCayleyPlus A+1)*(1-A)) := by
      rw [spCayleyPlus_add_one_mul A hA, mul_add, mul_one]
    _ = (A*(spCayleyPlus A+1))*(1-A) := (mul_assoc _ _ _).symm

theorem spCayleyPlus_cayleyMinus (Q : Mat) (hQ : IsUnit (Q+1)) :
    spCayleyPlus (spCayleyMinus Q) = Q := by
  apply spCayley_cancelRight (spCayleyMinus_domain_to_inverse Q hQ)
  rw [spCayleyPlus_mul _ (spCayleyMinus_domain_to_inverse Q hQ)]
  apply spCayley_cancelRight hQ
  calc
    (1+spCayleyMinus Q)*(Q+1) = Q+Q := by
      rw [add_mul,spCayleyMinus_mul Q hQ,one_mul]
      noncomm_ring
    _ = Q * ((1-spCayleyMinus Q)*(Q+1)) := by
      rw [spCayley_one_sub_minus_mul Q hQ, mul_add, mul_one]
    _ = (Q*(1-spCayleyMinus Q))*(Q+1) := (mul_assoc _ _ _).symm

theorem spCayleyPlus_mem_unitary (A : Mat) (hA : IsUnit (1-A)) (hskew : Aᴴ = -A) :
    spCayleyPlus A ∈ unitary Mat := by
  have hAA : (1-A)ᴴ = 1+A := by
    rw [Matrix.conjTranspose_sub (α := ℍ[ℝ]),Matrix.conjTranspose_one,hskew]
    exact sub_neg_eq_add _ _
  have hBB : (1+A)ᴴ = 1-A := by
    rw [Matrix.conjTranspose_add (α := ℍ[ℝ]),Matrix.conjTranspose_one,hskew]
    exact (sub_eq_add_neg _ _).symm
  have hSA : IsUnit (1-A)ᴴ := hA.star
  have hb : IsUnit (1+A) := hAA ▸ hSA
  apply (hb.mul hA.ringInverse).mem_unitary_of_star_mul_self
  change (spCayleyPlus A)ᴴ * spCayleyPlus A = 1
  apply spCayley_cancelRight hA
  apply spCayley_cancelLeft hSA
  calc
    (1-A)ᴴ*((spCayleyPlus A)ᴴ*spCayleyPlus A*(1-A)) =
        (spCayleyPlus A*(1-A))ᴴ*(spCayleyPlus A*(1-A)) := by
      rw [Matrix.conjTranspose_mul (α := ℍ[ℝ])]
      simp only [Matrix.mul_assoc]
    _ = (1+A)ᴴ*(1+A) := by rw [spCayleyPlus_mul A hA]
    _ = (1-A)ᴴ*(1*(1-A)) := by
      rw [hAA,hBB,Matrix.one_mul]
      simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
        Matrix.mul_one,Matrix.one_mul]
      abel

theorem spCayleyMinus_is_skew (Q : Mat) (hQ : IsUnit (Q+1)) (hU : Q ∈ unitary Mat) :
    (spCayleyMinus Q)ᴴ = -(spCayleyMinus Q) := by
  have horth : Qᴴ*Q = 1 := Unitary.star_mul_self_of_mem hU
  have hSQ : IsUnit (Q+1)ᴴ := hQ.star
  apply spCayley_cancelRight hQ
  apply spCayley_cancelLeft hSQ
  have htr : (Q+1)ᴴ*(spCayleyMinus Q)ᴴ = (Q-1)ᴴ := by
    rw [← Matrix.conjTranspose_mul (α := ℍ[ℝ]),spCayleyMinus_mul Q hQ]
  calc
    (Q+1)ᴴ*((spCayleyMinus Q)ᴴ*(Q+1)) = (Q-1)ᴴ*(Q+1) := by
      rw [← Matrix.mul_assoc,htr]
    _ = Qᴴ-Q := by
      rw [Matrix.conjTranspose_sub (α := ℍ[ℝ]),Matrix.conjTranspose_one]
      simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,horth]
      noncomm_ring
    _ = -((Q+1)ᴴ*(Q-1)) := by
      rw [Matrix.conjTranspose_add (α := ℍ[ℝ]),Matrix.conjTranspose_one]
      simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,horth]
      noncomm_ring
    _ = (Q+1)ᴴ*(-spCayleyMinus Q*(Q+1)) := by
      rw [Matrix.neg_mul,Matrix.mul_neg,spCayleyMinus_mul Q hQ]

#print axioms spCayley_two_ones_isUnit
#print axioms spCayleyPlus_domain_to_inverse
#print axioms spCayleyMinus_domain_to_inverse
#print axioms spCayleyMinus_cayleyPlus
#print axioms spCayleyPlus_cayleyMinus
#print axioms spCayleyPlus_mem_unitary
#print axioms spCayleyMinus_is_skew

end
end CannasHarness.Smooth.Ch26CompactSymplectic
