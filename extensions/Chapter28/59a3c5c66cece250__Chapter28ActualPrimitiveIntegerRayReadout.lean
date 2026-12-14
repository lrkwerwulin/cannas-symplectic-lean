import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

namespace CannasHarness.Chapter28ActualPrimitiveIntegerRayReadout

variable {n : ℕ}
local notation "Z" => (Fin n → ℤ)

private theorem integer_ray_has_positive_readout (a : Z) (ha : a ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : Z, c ⬝ᵥ a = (m : ℤ) := by
  classical
  have hx : ∃ i : Fin n, a i ≠ 0 := by
    by_contra h
    apply ha
    funext i
    by_contra hi
    exact h ⟨i,hi⟩
  obtain ⟨i,hi⟩ := hx
  let r : ℤ := a i * a i
  have hr : 0 < r := mul_self_pos.mpr hi
  have hk : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr.le
  refine ⟨r.toNat,by omega,Pi.single i (a i),?_⟩
  rw [single_dotProduct,hk]

/-- Divide an actual nonzero integral ray by the least positive
integral linear combination of its coordinates. The same combination
gives a genuine row evaluating to one on the normalized vector. -/
theorem actualIntegerRay_primitive_with_readout (a : Z) (ha : a ≠ 0) :
    ∃ (d : ℤ) (z c : Z), 0 < d ∧ d • z = a ∧ c ⬝ᵥ z = 1 := by
  classical
  have hExists := integer_ray_has_positive_readout a ha
  let m : ℕ := Nat.find hExists
  let d : ℤ := m
  obtain ⟨hm,c,hc⟩ := Nat.find_spec hExists
  have hm' : 0 < m := hm
  have hd : 0 < d := by
    change (0 : ℤ) < (m : ℤ)
    exact_mod_cast hm'
  have hRow : c ⬝ᵥ a = d := hc
  have hMod (i : Fin n) : a i % d = 0 := by
    by_contra h
    let r : ℤ := a i % d
    let b : Z := Pi.single i 1 - ((a i / d) • c)
    have hr : 0 ≤ r := Int.emod_nonneg _ hd.ne'
    have hrLt : r < d := Int.emod_lt_of_pos _ hd
    have hrPos : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    have hrNat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
    have hrRead : b ⬝ᵥ a = r := by
      change (Pi.single i 1 - ((a i / d) • c)) ⬝ᵥ a = r
      rw [sub_dotProduct,single_dotProduct,one_mul,smul_dotProduct,hRow,zsmul_eq_mul]
      have hDiv := Int.ediv_mul_add_emod (a i) d
      change a i / d * d + r = a i at hDiv
      change a i - (a i / d) * d = r
      exact sub_eq_iff_eq_add.mpr (hDiv.symm.trans (add_comm _ _))
    have hNat : 0 < r.toNat := by omega
    have hMin : m ≤ r.toNat :=
      Nat.find_min' hExists ⟨hNat,b,hrRead.trans hrNat.symm⟩
    have hLtCast : (r.toNat : ℤ) < (m : ℤ) := hrNat.symm ▸ hrLt
    have hLt : r.toNat < m := by exact_mod_cast hLtCast
    exact (not_lt_of_ge hMin) hLt
  let z : Z := fun i ↦ a i / d
  have hMul : d • z = a := by
    ext i
    change d * (a i / d) = a i
    have hi := Int.ediv_mul_add_emod (a i) d
    rw [hMod i,add_zero] at hi
    exact (mul_comm _ _).trans hi
  have hcMul := congrArg (fun w : Z ↦ c ⬝ᵥ w) hMul
  change c ⬝ᵥ (d • z) = c ⬝ᵥ a at hcMul
  rw [dotProduct_smul,hRow,zsmul_eq_mul] at hcMul
  exact ⟨d,z,c,hd,hMul,mul_left_cancel₀ hd.ne' (hcMul.trans (mul_one d).symm)⟩

theorem actualIntegerRay_primitive_of_readout (z c : Z) (hc : c ⬝ᵥ z = 1) :
    z ≠ 0 ∧ ∀ m : ℤ, ∀ u : Z, m • u = z → IsUnit m := by
  refine ⟨?_,fun m u h ↦ ?_⟩
  · intro hz
    rw [hz,dotProduct_zero] at hc
    exact zero_ne_one hc
  · rw [← h,dotProduct_smul,zsmul_eq_mul] at hc
    exact IsUnit.of_mul_eq_one _ hc

#print axioms actualIntegerRay_primitive_with_readout
#print axioms actualIntegerRay_primitive_of_readout
end CannasHarness.Chapter28ActualPrimitiveIntegerRayReadout
