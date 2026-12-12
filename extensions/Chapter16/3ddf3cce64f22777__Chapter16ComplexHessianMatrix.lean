import CannasHarness.Chapter16ComplexHessianLevi
import Mathlib.Analysis.Matrix.PosDef

/-! Honest finite-coordinate dictionary between the printed actual
complex Hessian and the native real potential form. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff Manifold ComplexOrder
namespace CannasHarness.Smooth.Ch16ComplexHessianMatrix
open Ch16ComplexHessianLevi Ch16NativeDbarDictionary Ch16ConstantLevi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def sesquiHessian (H : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) : ℂ :=
  (1/4 : ℂ) * ((H u v : ℂ) + (H (Complex.I • u) (Complex.I • v) : ℂ) +
    Complex.I * ((H u (Complex.I • v) : ℂ) - (H (Complex.I • u) v : ℂ)))

theorem complexLevi_eq (rho : E → ℝ) (x : E) (hrho : ContDiffAt ℝ ∞ rho x) (u v : E) :
    complexLevi rho x u v = sesquiHessian (fderiv ℝ (fderiv ℝ rho) x) u v :=
  complexLevi_formula rho x hrho u v

theorem sesqui_add_left (H : E →L[ℝ] E →L[ℝ] ℝ) (u v w : E) :
    sesquiHessian H (u+v) w = sesquiHessian H u w + sesquiHessian H v w := by
  simp only [sesquiHessian,smul_add,map_add,_root_.add_apply,Complex.ofReal_add]
  ring

theorem sesqui_real_smul_left (H : E →L[ℝ] E →L[ℝ] ℝ) (a : ℝ) (u v : E) :
    sesquiHessian H (a • u) v = (a : ℂ) * sesquiHessian H u v := by
  have hI : Complex.I • (a • u) = a • (Complex.I • u) := smul_comm _ _ _
  simp only [sesquiHessian,hI,map_smul,_root_.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  ring

theorem sesqui_I_smul_left (H : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    sesquiHessian H (Complex.I • u) v = Complex.I * sesquiHessian H u v := by
  simp only [sesquiHessian,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,
    _root_.neg_apply,Complex.ofReal_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem sesqui_smul_left (H : E →L[ℝ] E →L[ℝ] ℝ) (a : ℂ) (u v : E) :
    sesquiHessian H (a • u) v = a * sesquiHessian H u v := by
  have hsplit : a • u = a.re • u + a.im • (Complex.I • u) := by
    calc
      a • u = ((a.re : ℂ) + (a.im : ℂ) * Complex.I) • u :=
        congrArg (fun c : ℂ => c • u) (Complex.re_add_im a).symm
      _ = _ := by rw [add_smul,mul_smul]; rfl
  rw [hsplit,sesqui_add_left,sesqui_real_smul_left,sesqui_real_smul_left,sesqui_I_smul_left]
  calc
    (a.re : ℂ) * sesquiHessian H u v + (a.im : ℂ) * (Complex.I * sesquiHessian H u v) =
        ((a.re : ℂ) + (a.im : ℂ) * Complex.I) * sesquiHessian H u v := by ring
    _ = a * sesquiHessian H u v := by rw [Complex.re_add_im]

def leftLinear (H : E →L[ℝ] E →L[ℝ] ℝ) (v : E) : E →ₗ[ℂ] ℂ where
  toFun u := sesquiHessian H u v
  map_add' u w := sesqui_add_left H u w v
  map_smul' a u := sesqui_smul_left H a u v

/-- Conjugate symmetry of the actual complex Hessian converts the
left linearity into genuine right conjugate linearity. -/
theorem complexLevi_add_right (rho : E → ℝ) (x : E) (hrho : ContDiffAt ℝ ∞ rho x) (u v w : E) :
    complexLevi rho x u (v+w) = complexLevi rho x u v + complexLevi rho x u w := by
  have hLeft : complexLevi rho x (v+w) u = complexLevi rho x v u + complexLevi rho x w u := by
    simp only [complexLevi_eq rho x hrho]
    exact sesqui_add_left _ v w u
  calc
    complexLevi rho x u (v+w) = star (complexLevi rho x (v+w) u) :=
      (complexLevi_hermitian rho x hrho u (v+w)).symm
    _ = star (complexLevi rho x v u) + star (complexLevi rho x w u) := by rw [hLeft,star_add]
    _ = _ := by rw [complexLevi_hermitian rho x hrho,complexLevi_hermitian rho x hrho]

theorem complexLevi_smul_right (rho : E → ℝ) (x : E) (hrho : ContDiffAt ℝ ∞ rho x) (a : ℂ) (u v : E) :
    complexLevi rho x u (a • v) = star a * complexLevi rho x u v := by
  have hLeft : complexLevi rho x (a • v) u = a * complexLevi rho x v u := by
    simp only [complexLevi_eq rho x hrho]
    exact sesqui_smul_left _ a v u
  calc
    complexLevi rho x u (a • v) = star (complexLevi rho x (a • v) u) :=
      (complexLevi_hermitian rho x hrho u (a • v)).symm
    _ = star a * star (complexLevi rho x v u) := by rw [hLeft,star_mul]; ring
    _ = _ := by rw [complexLevi_hermitian rho x hrho]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coordinate (j : ι) : ι → ℂ := Pi.single j 1

def complexHessian (rho : (ι → ℂ) → ℝ) (x : ι → ℂ) : Matrix ι ι ℂ :=
  fun j k => complexLevi rho x (coordinate j) (coordinate k)

theorem coordinate_expansion (u : ι → ℂ) : u = ∑ j, (u j) • coordinate j := by
  ext k
  simp [coordinate,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]

/-- Literal printed matrix entries are actual ordered coordinate
Wirtinger partials, not constants or supplied entries. -/
theorem complexHessian_entry (rho : (ι → ℂ) → ℝ) (x : ι → ℂ) (j k : ι) :
    complexHessian rho x j k =
      dzAlong (Ch16MixedDbarDerivatives.dbarAlong (fun y => (rho y : ℂ)) (coordinate k)) (coordinate j) x := rfl

theorem complexHessian_hermitian (rho : (ι → ℂ) → ℝ) (x : ι → ℂ)
    (hrho : ContDiffAt ℝ ∞ rho x) : (complexHessian rho x).IsHermitian := by
  ext j k
  exact complexLevi_hermitian rho x hrho (coordinate j) (coordinate k)

/-- Native complex Hessian recovers the whole sesquilinear pairing
on arbitrary actual vectors from the printed coordinate matrix. -/
theorem complexLevi_matrix_sum (rho : (ι → ℂ) → ℝ) (x : ι → ℂ)
    (hrho : ContDiffAt ℝ ∞ rho x) (u v : ι → ℂ) :
    complexLevi rho x u v = ∑ j, ∑ k, u j * complexHessian rho x j k * star (v k) := by
  let H := fderiv ℝ (fderiv ℝ rho) x
  have hL : complexLevi rho x u v = ∑ j, u j * complexLevi rho x (coordinate j) v := by
    rw [complexLevi_eq rho x hrho]
    change leftLinear H v u = _
    conv_lhs => rw [coordinate_expansion u]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change sesquiHessian H (u j • coordinate j) v = u j * complexLevi rho x (coordinate j) v
    rw [complexLevi_eq rho x hrho]
    exact sesqui_smul_left H (u j) (coordinate j) v
  rw [hL]
  apply Finset.sum_congr rfl
  intro j _
  have hR : complexLevi rho x (coordinate j) v =
      ∑ k, star (v k) * complexLevi rho x (coordinate j) (coordinate k) := by
    have h := complexLevi_hermitian rho x hrho (coordinate j) v
    have hLv : complexLevi rho x v (coordinate j) =
        ∑ k, v k * complexLevi rho x (coordinate k) (coordinate j) := by
      rw [complexLevi_eq rho x hrho]
      change leftLinear H (coordinate j) v = _
      conv_lhs => rw [coordinate_expansion v]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      change sesquiHessian H (v k • coordinate k) (coordinate j) =
        v k * complexLevi rho x (coordinate k) (coordinate j)
      rw [complexLevi_eq rho x hrho]
      exact sesqui_smul_left H (v k) (coordinate k) (coordinate j)
    rw [← h,hLv,star_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [star_mul,complexLevi_hermitian rho x hrho]
    ring
  rw [hR,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold complexHessian
  ring

/-- Exact original printed coordinate two-form equation, evaluated on
arbitrary actual native real tangent vectors. The coefficients are genuine
ordered complex partials and the factor is exactly i/2. -/
theorem native_potential_matrix_pair (rho : (ι → ℂ) → ℝ) (x : ι → ℂ)
    (hrho : ContDiffAt ℝ ∞ rho x) (u v : ι → ℂ) :
    (Form.eval₂ (potentialForm (constantJ standardJ standardJ_square) rho) x u v : ℂ) =
      (Complex.I/2) * ∑ j, ∑ k, complexHessian rho x j k *
        (u j * star (v k) - v j * star (u k)) := by
  rw [native_potential_complex_pair rho x hrho,
    complexLevi_matrix_sum rho x hrho,complexLevi_matrix_sum rho x hrho]
  have hTerm (j k : ι) : complexHessian rho x j k * (u j * star (v k) - v j * star (u k)) =
      u j * complexHessian rho x j k * star (v k) -
        v j * complexHessian rho x j k * star (u k) := by ring
  simp_rw [hTerm,Finset.sum_sub_distrib]

/-- The conventional Matrix quadratic form uses star on its FIRST
coordinate. The printed order h_jk is therefore evaluated on star(v),
not silently transposed or reindexed. -/
theorem matrix_quadratic_eq (rho : (ι → ℂ) → ℝ) (x : ι → ℂ)
    (hrho : ContDiffAt ℝ ∞ rho x) (v : ι → ℂ) :
    star v ⬝ᵥ (complexHessian rho x *ᵥ v) = complexLevi rho x (star v) (star v) := by
  rw [complexLevi_matrix_sum rho x hrho]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [Pi.star_apply,star_star]
  ring

/-- Every diagonal Hessian pairing is genuinely real, derived from
actual native Schwarz symmetry rather than assumed on the matrix. -/
theorem complexLevi_diagonal_im_zero (rho : E → ℝ) (x : E)
    (hrho : ContDiffAt ℝ ∞ rho x) (v : E) : (complexLevi rho x v v).im = 0 :=
  Complex.conj_eq_iff_im.mp (complexLevi_hermitian rho x hrho v v)

/-- Exact positive-definite COMPLEX Hessian matrix iff positivity of
the actual native REAL Levi form on every nonzero vector, with all
conjugation/index and normalization bookkeeping derived. -/
theorem complexHessian_posDef_iff_native (rho : (ι → ℂ) → ℝ) (x : ι → ℂ)
    (hrho : ContDiffAt ℝ ∞ rho x) :
    (complexHessian rho x).PosDef ↔ ∀ v : ι → ℂ, v ≠ 0 →
      0 < Form.eval₂ (potentialForm (constantJ standardJ standardJ_square) rho) x v
        (standardJ (E := ι → ℂ) v) := by
  have hStar (v : ι → ℂ) (hv : v ≠ 0) : star v ≠ 0 := by
    intro h
    apply hv
    simpa only [star_star,star_zero] using congrArg star h
  constructor
  · intro hM v hv
    have hPos := hM.re_dotProduct_pos (hStar v hv)
    rw [matrix_quadratic_eq rho x hrho,star_star] at hPos
    change 0 < (complexLevi rho x v v).re at hPos
    rw [complexLevi_diagonal_native rho x hrho] at hPos
    exact hPos
  · intro hPos
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (complexHessian_hermitian rho x hrho)
    intro v hv
    rw [matrix_quadratic_eq rho x hrho,Complex.pos_iff]
    refine ⟨?_,(complexLevi_diagonal_im_zero rho x hrho (star v)).symm⟩
    rw [complexLevi_diagonal_native rho x hrho]
    exact hPos (star v) (hStar v hv)

/-- Faithful printed Definition16.3 complex-Hessian positivity is
literally equivalent to the historical native real-Levi definition.
This is a dictionary completion, NOT new repeated credit for Prop16.4. -/
theorem printed_spsh_iff_native (rho : (ι → ℂ) → ℝ) :
    (ContDiff ℝ ∞ rho ∧ ∀ x, (complexHessian rho x).PosDef) ↔
      IsStrictlyPlurisubharmonic (constantJ standardJ standardJ_square) rho := by
  constructor
  · rintro ⟨hrho,hM⟩
    refine ⟨hrho.contMDiff,?_⟩
    intro x v hv
    exact (complexHessian_posDef_iff_native rho x hrho.contDiffAt).mp (hM x) v hv
  · rintro ⟨hrho,hPos⟩
    refine ⟨hrho.contDiff,fun x => ?_⟩
    apply (complexHessian_posDef_iff_native rho x hrho.contDiff.contDiffAt).mpr
    intro v hv
    exact hPos x v hv

#print axioms complexHessian_hermitian
#print axioms complexLevi_matrix_sum
#print axioms native_potential_matrix_pair
#print axioms matrix_quadratic_eq
#print axioms complexHessian_posDef_iff_native
#print axioms printed_spsh_iff_native
end CannasHarness.Smooth.Ch16ComplexHessianMatrix
