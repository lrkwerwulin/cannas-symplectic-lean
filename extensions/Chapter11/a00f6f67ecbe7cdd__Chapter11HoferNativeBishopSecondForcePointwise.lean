import CannasHarness.Chapter11HoferNativeBishopSecondLinearizedEquation

/-! The twice-linearized source has one bounded cubic term and
three terms linear in true columnwise Hessians. This is a genuine
quadratic bound and does not assume any pointwise Hessian bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15500000
set_option synthInstance.maxHeartbeats 900000
noncomputable section
open Set Function Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem native_bishop_CR_euclidean_axis_norms : ‖domainS‖=1 ∧ ‖domainT‖=1 := by
  norm_num [domainS,domainT,Prod.norm_mk]

theorem native_bishop_CR_first_jet_norm_of_cap (f : P→F) (e z : P) (G : ℝ)
    (he : ‖e‖≤1) (hG : ‖fderiv ℝ f z‖≤G) :
    ‖nativeBishopCRJet f e z‖≤G :=
  ((fderiv ℝ f z).le_opNorm_of_le he).trans (by rw [mul_one]; exact hG)

theorem native_bishop_CR_four_term_square_bound (a b c d : ℝ) :
    (a+b+c+d)^2≤4*(a^2+b^2+c^2+d^2) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

theorem native_bishop_CR_twice_force_actual_square_bound
    (A : F→F→L[ℝ]F) (f : P→F) (e v z : P)
    (M₁ M₂ G : ℝ) (hM₁ : 0≤M₁) (hM₂ : 0≤M₂)
    (he : ‖e‖≤1) (hv : ‖v‖≤1)
    (hG : ‖fderiv ℝ f z‖≤G)
    (hD₁ : ‖fderiv ℝ A (f z)‖≤M₁) (hD₂ : ‖iteratedFDeriv ℝ 2 A (f z)‖≤M₂) :
    ‖nativeBishopCRTwiceLinearizedForce A f e v z‖^2≤
      4*((M₁*G)^2*(‖nativeBishopCRSecondJet f e domainS z‖^2+
        ‖nativeBishopCRSecondJet f e v z‖^2+‖nativeBishopCRSecondJet f domainS v z‖^2)+(M₂*G^3)^2) := by
  let D := fderiv ℝ A (f z)
  let Q := iteratedFDeriv ℝ 2 A (f z)
  let q := fun d=>nativeBishopCRJet f d z
  let h₀ := nativeBishopCRSecondJet f e domainS z
  let h₁ := nativeBishopCRSecondJet f e v z
  let h₂ := nativeBishopCRSecondJet f domainS v z
  have hg : 0≤G := (norm_nonneg _).trans hG
  have he' : ‖q e‖≤G := native_bishop_CR_first_jet_norm_of_cap f e z G he hG
  have hv' : ‖q v‖≤G := native_bishop_CR_first_jet_norm_of_cap f v z G hv hG
  have hs' : ‖q domainS‖≤G := native_bishop_CR_first_jet_norm_of_cap f domainS z G
    native_bishop_CR_euclidean_axis_norms.1.le hG
  have hOp (x y : F) : ‖D x y‖≤M₁*‖x‖*‖y‖ :=
    (D.le_opNorm₂ x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD₁ (norm_nonneg _)) (norm_nonneg _))
  have h₁' : ‖D (q v) h₀‖≤(M₁*G)*‖h₀‖ :=
    (hOp _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv' hM₁) (norm_nonneg _))
  have h₃' : ‖D h₁ (q domainS)‖≤(M₁*G)*‖h₁‖ := by
    calc
      _ ≤ M₁*‖h₁‖*‖q domainS‖ := hOp _ _
      _ ≤ M₁*‖h₁‖*G := mul_le_mul_of_nonneg_left hs' (mul_nonneg hM₁ (norm_nonneg _))
      _ = _ := by ring
  have h₄' : ‖D (q e) h₂‖≤(M₁*G)*‖h₂‖ :=
    (hOp _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' hM₁) (norm_nonneg _))
  have hQvec : ‖Q ![q v,q e]‖≤M₂*(G*G) := by
    have hP : ‖Q ![q v,q e]‖≤‖Q‖*(‖q v‖*‖q e‖) := by
      simpa [Fin.prod_univ_two] using Q.le_opNorm ![q v,q e]
    exact hP.trans (mul_le_mul hD₂ (mul_le_mul hv' he' (norm_nonneg _) hg) (by positivity) hM₂)
  have h₂' : ‖Q ![q v,q e] (q domainS)‖≤M₂*G^3 := by
    calc
      _≤‖Q ![q v,q e]‖*‖q domainS‖ := (Q ![q v,q e]).le_opNorm _
      _≤(M₂*(G*G))*G := mul_le_mul hQvec hs' (norm_nonneg _) (by positivity)
      _=_ := by ring
  have hSum : ‖nativeBishopCRTwiceLinearizedForce A f e v z‖≤
      (M₁*G)*‖h₀‖+M₂*G^3+(M₁*G)*‖h₁‖+(M₁*G)*‖h₂‖ := by
    change ‖D (q v) h₀+Q ![q v,q e] (q domainS)+D h₁ (q domainS)+D (q e) h₂‖≤_
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁' h₂')) h₃')) h₄')
  calc
    _≤((M₁*G)*‖h₀‖+M₂*G^3+(M₁*G)*‖h₁‖+(M₁*G)*‖h₂‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hSum 2
    _≤4*(((M₁*G)*‖h₀‖)^2+(M₂*G^3)^2+((M₁*G)*‖h₁‖)^2+((M₁*G)*‖h₂‖)^2) :=
      native_bishop_CR_four_term_square_bound _ _ _ _
    _=_ := by change _=4*((M₁*G)^2*(‖h₀‖^2+‖h₁‖^2+‖h₂‖^2)+(M₂*G^3)^2); ring

#print axioms native_bishop_CR_twice_force_actual_square_bound
end CannasHarness.Smooth.Ch11HoferNativeBubble
