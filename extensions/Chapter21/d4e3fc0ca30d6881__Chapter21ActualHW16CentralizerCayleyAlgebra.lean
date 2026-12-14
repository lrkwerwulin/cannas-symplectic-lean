import CannasHarness.Chapter21ActualHW16HermitianStabilizerVelocities
import Mathlib.Tactic.NoncommRing

/-! The two regular Cayley expressions restrict to the original unitary
stabilizer and to its printed skew-Hermitian matrix centralizer. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Matrix
open scoped Matrix Ring Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch21HW16.NativeStabilizer

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "H" => selfAdjoint Mat
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "S[" ξ "]" => (hw16HermitianStabilizer ξ : Type _)
local notation "K[" ξ "]" => (hw16HermitianStabilizerTangent ξ : Type _)

def stabilizerCayleyIn (X : Mat) : Mat := (1+X) * (1-X)⁻¹ʳ
def stabilizerCayleyOut (A : Mat) : Mat := (A-1) * (A+1)⁻¹ʳ

private theorem cancelRight {B X Y : Mat} (hB : IsUnit B) (h : X*B = Y*B) : X=Y := by
  simpa only [Ring.mul_inverse_cancel_right B _ hB] using congrArg (fun T : Mat => T*B⁻¹ʳ) h

private theorem cancelLeft {B X Y : Mat} (hB : IsUnit B) (h : B*X = B*Y) : X=Y := by
  simpa only [Ring.inverse_mul_cancel_left B _ hB] using congrArg (fun T : Mat => B⁻¹ʳ*T) h

theorem stabilizerCayleyIn_mul (X : Mat) (hX : IsUnit (1-X)) :
    stabilizerCayleyIn X * (1-X) = 1+X := by
  rw [stabilizerCayleyIn,Ring.inverse_mul_cancel_right _ _ hX]

theorem stabilizerCayleyOut_mul (A : Mat) (hA : IsUnit (A+1)) :
    stabilizerCayleyOut A * (A+1) = A-1 := by
  rw [stabilizerCayleyOut,Ring.inverse_mul_cancel_right _ _ hA]

theorem stabilizerCayley_two_isUnit : IsUnit (1+1 : Mat) := by
  have hu : IsUnit (1+1:ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa only [map_add,map_one] using hu.map (algebraMap ℝ Mat)

private theorem factorUnit {B C : Mat} (hC : IsUnit C) (e : B*C = 1+1) : IsUnit B := by
  have h : B = (1+1)*C⁻¹ʳ := by rw [← e, Ring.mul_inverse_cancel_right C B hC]
  rw [h]
  exact stabilizerCayley_two_isUnit.mul hC.ringInverse

private theorem in_add_one_mul (X : Mat) (hX : IsUnit (1-X)) :
    (stabilizerCayleyIn X + 1)*(1-X) = 1+1 := by
  rw [add_mul,stabilizerCayleyIn_mul X hX,one_mul]
  noncomm_ring

private theorem one_sub_out_mul (A : Mat) (hA : IsUnit (A+1)) :
    (1-stabilizerCayleyOut A)*(A+1) = 1+1 := by
  rw [sub_mul,stabilizerCayleyOut_mul A hA,one_mul]
  noncomm_ring

theorem stabilizerCayleyIn_denominator (X : Mat) (hX : IsUnit (1-X)) :
    IsUnit (stabilizerCayleyIn X+1) :=
  factorUnit hX (in_add_one_mul X hX)

theorem stabilizerCayleyOut_denominator (A : Mat) (hA : IsUnit (A+1)) :
    IsUnit (1-stabilizerCayleyOut A) :=
  factorUnit hA (one_sub_out_mul A hA)

theorem stabilizerCayley_out_in (X : Mat) (hX : IsUnit (1-X)) :
    stabilizerCayleyOut (stabilizerCayleyIn X) = X := by
  apply cancelRight (stabilizerCayleyIn_denominator X hX)
  rw [stabilizerCayleyOut_mul _ (stabilizerCayleyIn_denominator X hX)]
  apply cancelRight hX
  rw [mul_assoc,in_add_one_mul X hX,sub_mul,stabilizerCayleyIn_mul X hX,one_mul]
  noncomm_ring

theorem stabilizerCayley_in_out (A : Mat) (hA : IsUnit (A+1)) :
    stabilizerCayleyIn (stabilizerCayleyOut A) = A := by
  apply cancelRight (stabilizerCayleyOut_denominator A hA)
  rw [stabilizerCayleyIn_mul _ (stabilizerCayleyOut_denominator A hA)]
  apply cancelRight hA
  rw [mul_assoc,one_sub_out_mul A hA,add_mul,stabilizerCayleyOut_mul A hA,one_mul]
  noncomm_ring

private theorem commute_inverse {B C : Mat} (hB : IsUnit B) (h : Commute B C) :
    Commute B⁻¹ʳ C := by
  change B⁻¹ʳ*C = C*B⁻¹ʳ
  apply cancelRight hB
  rw [mul_assoc,← h.eq,Ring.inverse_mul_cancel_left B C hB,
    Ring.inverse_mul_cancel_right B C hB]

/-- Starting from a literal skew-Hermitian centralizer matrix, the
fractional expression lies in the same original matrix stabilizer. -/
theorem stabilizerCayleyIn_mem (ξ : H) (X : K[ξ]) (hX : IsUnit (1-X.val)) :
    ∃ A : S[ξ], A.val.val = stabilizerCayleyIn X.val := by
  have h := (hw16Mem_stabilizer_tangent_iff ξ X.val).mp X.property
  have hXc : Commute X.val ξ.val := sub_eq_zero.mp h.2
  have hc₁ : Commute (1+X.val) ξ.val := (Commute.one_left _).add_left hXc
  have hc₂ : Commute (1-X.val) ξ.val := (Commute.one_left _).sub_left hXc
  have hs₁ : (1-X.val)ᴴ = 1+X.val := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,h.1,sub_neg_eq_add]
  have hs₂ : (1+X.val)ᴴ = 1-X.val := by
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,h.1,sub_eq_add_neg]
  have hstar : IsUnit (1-X.val)ᴴ := hX.star
  have hb : IsUnit (1+X.val) := hs₁ ▸ hstar
  have hu : stabilizerCayleyIn X.val ∈ G := by
    apply (hb.mul hX.ringInverse).mem_unitary_of_star_mul_self
    change (stabilizerCayleyIn X.val)ᴴ * stabilizerCayleyIn X.val = 1
    apply cancelRight hX
    apply cancelLeft hstar
    calc
      _ = (stabilizerCayleyIn X.val*(1-X.val))ᴴ*
            (stabilizerCayleyIn X.val*(1-X.val)) := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = (1+X.val)ᴴ*(1+X.val) := by rw [stabilizerCayleyIn_mul _ hX]
      _ = _ := by rw [hs₁,hs₂,Matrix.one_mul]; noncomm_ring
  exact ⟨⟨⟨_,hu⟩,(hw16HermitianStabilizer_mem_iff ξ _).mpr
    (hc₁.mul_left (commute_inverse hX hc₂))⟩,rfl⟩

/-- The inverse fractional expression lies in the exact printed Kξ,
including its commutator condition. -/
theorem stabilizerCayleyOut_mem (ξ : H) (A : S[ξ]) (hA : IsUnit (A.val.val+1)) :
    stabilizerCayleyOut A.val.val ∈ hw16HermitianStabilizerTangent ξ := by
  let a : Mat := A.val.val
  have ha : Commute a ξ.val := (hw16HermitianStabilizer_mem_iff ξ A.val).mp A.property
  have ho : aᴴ*a = 1 := Unitary.star_mul_self_of_mem A.val.property
  have hs : IsUnit (a+1)ᴴ := hA.star
  rw [hw16Mem_stabilizer_tangent_iff]
  constructor
  · change (stabilizerCayleyOut a)ᴴ = -(stabilizerCayleyOut a)
    apply cancelRight (show IsUnit (a+1) from hA)
    apply cancelLeft hs
    have he : (a+1)ᴴ*(stabilizerCayleyOut a)ᴴ = (a-1)ᴴ := by
      rw [← Matrix.conjTranspose_mul,stabilizerCayleyOut_mul _ hA]
    calc
      _ = (a-1)ᴴ*(a+1) := by rw [← Matrix.mul_assoc,he]
      _ = aᴴ-a := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
        simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,ho]
        noncomm_ring
      _ = -((a+1)ᴴ*(a-1)) := by
        rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one]
        simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,ho]
        noncomm_ring
      _ = _ := by rw [Matrix.neg_mul,Matrix.mul_neg,stabilizerCayleyOut_mul _ hA]
  · exact sub_eq_zero.mpr ((ha.sub_left (Commute.one_left _)).mul_left
      (commute_inverse hA (ha.add_left (Commute.one_left _)))).eq

#print axioms stabilizerCayley_out_in
#print axioms stabilizerCayley_in_out
#print axioms stabilizerCayleyIn_mem
#print axioms stabilizerCayleyOut_mem

end CannasHarness.Smooth.Ch21HW16.NativeStabilizer
