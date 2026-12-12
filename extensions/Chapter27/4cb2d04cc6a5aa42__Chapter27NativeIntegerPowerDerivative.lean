import CannasHarness.Chapter27NativeLieIdentityDerivative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27IntegerSubtorus
section Functions
variable {E M D G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace E M]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- Actual native inverse derivative for a map taking the genuine value1. -/
theorem actual_inverse_derivative_at_unit (f : M → G)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ f) (p : M) (hp : f p = 1) :
    (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (fun q => (f q)⁻¹) p) =
      -(show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p) := by
  have hi := actual_product_derivative_at_unit f (fun q => (f q)⁻¹) hf hf.inv p hp
    (show (f p)⁻¹ = 1 by rw [hp,inv_one])
  have he : (fun q => f q*(f q)⁻¹) = fun _ : M => (1 : G) := funext (fun q => mul_inv_cancel (f q))
  have hz := congrArg (fun F : M → G =>
    (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) F p)) he
  have hz0 := hz.trans (show (show E →L[ℝ] D from
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (fun _ : M => (1 : G)) p) = 0 from mfderiv_const)
  have hsum := hi.symm.trans hz0
  let A : E →L[ℝ] D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p
  let B : E →L[ℝ] D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (fun q => (f q)⁻¹) p
  change A+B=0 at hsum
  change B = -A
  calc
    B = -A+(A+B) := by abel
    _ = -A := by rw [hsum,add_zero]

/-- The actual native derivative of an n-th power at a unit-valued map.
All group-coordinate effects are derived, not identified by fiat. -/
theorem actual_nat_power_derivative_at_unit (f : M → G)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ f) (p : M) (hp : f p = 1) (n : ℕ) :
    (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (fun q => (f q)^n) p) =
      (n : ℝ) • (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p) := by
  induction n with
  | zero =>
    have he : (fun q => (f q)^0) = fun _ : M => (1 : G) := funext (fun q => pow_zero (f q))
    have hd := congrArg (fun F : M → G =>
      (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) F p)) he
    calc
      _ = 0 := hd.trans mfderiv_const
      _ = (0 : ℝ) • (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p) := (zero_smul ℝ (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p)).symm
      _ = ((0 : ℕ) : ℝ) • (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p) :=
        congrArg (fun c : ℝ => c • (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p)) Nat.cast_zero.symm
  | succ n ih =>
    have hi := actual_product_derivative_at_unit (fun q => (f q)^n) f (hf.pow n) hf p
      (by rw [hp,one_pow]) hp
    have he : (fun q => (f q)^(n+1)) = fun q => (f q)^n*f q := funext (fun q => pow_succ (f q) n)
    have hd := congrArg (fun F : M → G =>
      (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) F p)) he
    exact hd.trans (hi.trans (by rw [ih,Nat.cast_add,Nat.cast_one,add_smul,one_smul]))

/-- Integer powers are genuinely smooth, including negative exponents. -/
theorem actual_zpow_smooth (f : M → G)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ f) (k : ℤ) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ (fun q => (f q)^k) := by
  cases k with
  | ofNat n =>
    have he : (fun q => (f q)^(Int.ofNat n)) = fun q => (f q)^n :=
      funext (fun q => zpow_natCast (f q) n)
    exact he.symm ▸ hf.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hf.pow (n+1)).inv

/-- The actual native integer-power differential, with exact integer sign. -/
theorem actual_integer_power_derivative_at_unit (f : M → G)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ f) (p : M) (hp : f p = 1) (k : ℤ) :
    (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (fun q => (f q)^k) p) =
      (k : ℝ) • (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p) := by
  cases k with
  | ofNat n =>
    have he : (fun q => (f q)^(Int.ofNat n)) = fun q => (f q)^n :=
      funext (fun q => zpow_natCast (f q) n)
    have hd := congrArg (fun F : M → G =>
      (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) F p)) he
    exact hd.trans (actual_nat_power_derivative_at_unit f hf p hp n)
  | negSucc n =>
    have hi := actual_inverse_derivative_at_unit (fun q => (f q)^(n+1)) (hf.pow (n+1)) p (by rw [hp,one_pow])
    have he : (fun q => (f q)^(Int.negSucc n)) = fun q => ((f q)^(n+1))⁻¹ :=
      funext (fun q => zpow_negSucc (f q) n)
    have hd := congrArg (fun F : M → G =>
      (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) F p)) he
    have heq := hd.trans (hi.trans (congrArg Neg.neg (actual_nat_power_derivative_at_unit f hf p hp (n+1))))
    have hscalar : -((n+1 : ℕ) : ℝ) = (Int.negSucc n : ℝ) := by simp
    exact heq.trans ((neg_smul (((n+1 : ℕ) : ℝ))
      (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p)).symm.trans
      (congrArg (fun c : ℝ => c • (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) f p)) hscalar))

#print axioms actual_inverse_derivative_at_unit
#print axioms actual_nat_power_derivative_at_unit
#print axioms actual_zpow_smooth
#print axioms actual_integer_power_derivative_at_unit
end Functions

section Products
variable {E M D G J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace E M]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- An actual finite product of unit-valued maps has the actual SUM of
native differentials, valid for any genuine commutative native Lie group. -/
theorem actual_finite_product_derivative_at_unit (s : Finset J) (f : J → M → G)
    (hf : ∀ j, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ (f j)) (p : M) (hp : ∀ j, f j p = 1) :
    (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (fun q => ∏ j ∈ s, f j q) p) =
      ∑ j ∈ s, (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) (f j) p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty,mfderiv_const]
    rfl
  | @insert j s hjs ih =>
    have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ (fun q => ∏ k ∈ s, f k q) :=
      contMDiff_finsetProd (fun k _hk => hf k)
    have hsp : (∏ k ∈ s, f k p) = 1 := Finset.prod_eq_one (fun k _hk => hp k)
    have hi := actual_product_derivative_at_unit (f j) (fun q => ∏ k ∈ s, f k q)
      (hf j) hs p (hp j) hsp
    have he : (fun q => ∏ k ∈ insert j s, f k q) =
        fun q => f j q * ∏ k ∈ s, f k q := funext (fun q => Finset.prod_insert hjs)
    have hd := congrArg (fun F : M → G =>
      (show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) F p)) he
    exact hd.trans (hi.trans (by rw [ih,Finset.sum_insert hjs]))

#print axioms actual_finite_product_derivative_at_unit
end Products
end CannasHarness.Smooth.Ch27IntegerSubtorus
