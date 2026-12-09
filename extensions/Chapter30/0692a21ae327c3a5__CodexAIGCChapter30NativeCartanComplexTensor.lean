import CannasHarness.CodexAIGCChapter30NativeCartanLeibnizRealChain
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Genuine complex polynomial tensor and coefficient descriptions of the
Cartan differential. The scalar factor is written first to retain the
standard complex module instance on extension of scalars. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

noncomputable section

open scoped TensorProduct Polynomial Manifold
open TensorProduct

namespace CannasHarness.Smooth.Ch30CartanPrincipal

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The literal `ℂ[X] ⊗ Ω` tensor (the book's order is equivalent by tensor
symmetry), with its complex-linear finite-coefficient description. -/
def complexPolynomialFormEquiv :
    (Polynomial ℂ ⊗[ℝ] V) ≃ₗ[ℂ] PolyCoeff (ℂ ⊗[ℝ] V) :=
  (AlgebraTensorModule.congr (Polynomial.toFinsuppIsoLinear ℂ)
    (LinearEquiv.refl ℝ V)).trans (TensorProduct.finsuppLeft ℝ ℂ ℂ V ℕ)

theorem complexPolynomialFormEquiv_tmul (p : Polynomial ℂ) (v : V) (n : ℕ) :
    complexPolynomialFormEquiv (p ⊗ₜ[ℝ] v) n = p.coeff n ⊗ₜ[ℝ] v := by
  change TensorProduct.finsuppLeft ℝ ℂ ℂ V ℕ
    (AlgebraTensorModule.congr (Polynomial.toFinsuppIsoLinear ℂ)
      (LinearEquiv.refl ℝ V) (p ⊗ₜ[ℝ] v)) n = _
  rw [AlgebraTensorModule.congr_tmul]
  let J : ℕ →₀ ℂ := p.toFinsupp
  change TensorProduct.finsuppLeft ℝ ℂ ℂ V ℕ (J ⊗ₜ[ℝ] v) n = _
  rw [TensorProduct.finsuppLeft_apply_tmul_apply]
  rfl

def complexPolynomialXL : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
  LinearMap.mul ℂ (Polynomial ℂ) Polynomial.X

def actualComplexCartanTensorD (d ι : V →ₗ[ℝ] V) :
    (Polynomial ℂ ⊗[ℝ] V) →ₗ[ℂ] Polynomial ℂ ⊗[ℝ] V :=
  AlgebraTensorModule.map LinearMap.id d -
    AlgebraTensorModule.map complexPolynomialXL ι

theorem actualComplexCartanTensorD_tmul (d ι : V →ₗ[ℝ] V) (p : Polynomial ℂ) (v : V) :
    actualComplexCartanTensorD d ι (p ⊗ₜ[ℝ] v) =
      p ⊗ₜ[ℝ] d v - (Polynomial.X*p) ⊗ₜ[ℝ] ι v := by
  simp only [actualComplexCartanTensorD, LinearMap.sub_apply, AlgebraTensorModule.map_tmul,
    LinearMap.id_apply]
  rfl

def actualComplexCartanCoeffD (d ι : V →ₗ[ℝ] V) :
    PolyCoeff (ℂ ⊗[ℝ] V) →ₗ[ℂ] PolyCoeff (ℂ ⊗[ℝ] V) :=
  coeffMap (d.baseChange ℂ) - mulXL.comp (coeffMap (ι.baseChange ℂ))

/-- Actual complex tensor Cartan d−Xι and coefficient Cartan d−Xι agree
on the whole tensor, including genuine sums of elementary tensors. -/
theorem complexPolynomialFormEquiv_chain (d ι : V →ₗ[ℝ] V)
    (x : Polynomial ℂ ⊗[ℝ] V) :
    complexPolynomialFormEquiv (actualComplexCartanTensorD d ι x) =
      actualComplexCartanCoeffD d ι (complexPolynomialFormEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | tmul p v =>
    apply Finsupp.ext
    intro n
    rw [actualComplexCartanTensorD_tmul, map_sub, Finsupp.sub_apply,
      complexPolynomialFormEquiv_tmul, complexPolynomialFormEquiv_tmul]
    change p.coeff n ⊗ₜ[ℝ] d v - (Polynomial.X*p).coeff n ⊗ₜ[ℝ] ι v =
      coeffMap (d.baseChange ℂ) (complexPolynomialFormEquiv (p ⊗ₜ[ℝ] v)) n -
        mulXL (R := ℂ) (coeffMap (ι.baseChange ℂ) (complexPolynomialFormEquiv (p ⊗ₜ[ℝ] v))) n
    rw [coeffMap_apply_point, complexPolynomialFormEquiv_tmul, LinearMap.baseChange_tmul]
    cases n with
    | zero =>
      rw [mulXL_apply_zero, Polynomial.coeff_X_mul_zero, zero_tmul]
    | succ n =>
      rw [mulXL_apply_succ, coeffMap_apply_point, complexPolynomialFormEquiv_tmul,
        LinearMap.baseChange_tmul, Polynomial.coeff_X_mul]

/-- The literal book tensor is exactly the complexification of real
finite polynomial cochains, with no completion. -/
def complexCartanBaseChangeEquiv :
    (ℂ ⊗[ℝ] PolyCoeff V) ≃ₗ[ℂ] (Polynomial ℂ ⊗[ℝ] V) :=
  (TensorProduct.finsuppRight ℝ ℂ ℂ V ℕ).trans complexPolynomialFormEquiv.symm

def realPolynomialCartanD (d ins : V →ₗ[ℝ] V) : PolyCoeff V →ₗ[ℝ] PolyCoeff V :=
  coeffMap d - mulXL.comp (coeffMap ins)

theorem complexCartan_finsuppRight_chain (d ins : V →ₗ[ℝ] V) (q : ℂ ⊗[ℝ] PolyCoeff V) :
    TensorProduct.finsuppRight ℝ ℂ ℂ V ℕ ((realPolynomialCartanD d ins).baseChange ℂ q) =
      actualComplexCartanCoeffD d ins (TensorProduct.finsuppRight ℝ ℂ ℂ V ℕ q) := by
  induction q using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | tmul c f =>
    rw [LinearMap.baseChange_tmul]
    apply Finsupp.ext
    intro n
    rw [TensorProduct.finsuppRight_apply_tmul_apply]
    change c ⊗ₜ[ℝ] (((coeffMap d) f - (mulXL (R := ℝ)) ((coeffMap ins) f)) n) =
      coeffMap (d.baseChange ℂ) (TensorProduct.finsuppRight ℝ ℂ ℂ V ℕ (c ⊗ₜ[ℝ] f)) n -
        mulXL (R := ℂ) (coeffMap (ins.baseChange ℂ)
          (TensorProduct.finsuppRight ℝ ℂ ℂ V ℕ (c ⊗ₜ[ℝ] f))) n
    rw [Finsupp.sub_apply, tmul_sub, coeffMap_apply_point, coeffMap_apply_point,
      TensorProduct.finsuppRight_apply_tmul_apply, LinearMap.baseChange_tmul]
    cases n with
    | zero => rw [mulXL_apply_zero, mulXL_apply_zero, tmul_zero]
    | succ n => rw [mulXL_apply_succ, mulXL_apply_succ, coeffMap_apply_point,
        coeffMap_apply_point, TensorProduct.finsuppRight_apply_tmul_apply, LinearMap.baseChange_tmul]

/-- The genuine complex tensor differential is exactly the base change
of the genuine real polynomial differential. -/
theorem complexCartanBaseChange_chain (d ins : V →ₗ[ℝ] V) (q : ℂ ⊗[ℝ] PolyCoeff V) :
    actualComplexCartanTensorD d ins (complexCartanBaseChangeEquiv q) =
      complexCartanBaseChangeEquiv ((realPolynomialCartanD d ins).baseChange ℂ q) := by
  apply complexPolynomialFormEquiv.injective
  rw [complexPolynomialFormEquiv_chain]
  change actualComplexCartanCoeffD d ins
    (complexPolynomialFormEquiv (complexPolynomialFormEquiv.symm
      (TensorProduct.finsuppRight ℝ ℂ ℂ V ℕ q))) =
     complexPolynomialFormEquiv (complexPolynomialFormEquiv.symm
      (TensorProduct.finsuppRight ℝ ℂ ℂ V ℕ ((realPolynomialCartanD d ins).baseChange ℂ q)))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact (complexCartan_finsuppRight_chain d ins q).symm

theorem complexCartanBaseChange_mono (c : ℂ) (n : ℕ) (v : V) :
    complexCartanBaseChangeEquiv (c ⊗ₜ[ℝ] Finsupp.single n v) =
      Polynomial.monomial n c ⊗ₜ[ℝ] v := by
  apply complexPolynomialFormEquiv.injective
  apply Finsupp.ext
  intro j
  change complexPolynomialFormEquiv (complexPolynomialFormEquiv.symm
    (TensorProduct.finsuppRight ℝ ℂ ℂ V ℕ (c ⊗ₜ[ℝ] Finsupp.single n v))) j = _
  rw [LinearEquiv.apply_symm_apply, TensorProduct.finsuppRight_apply_tmul_apply,
    complexPolynomialFormEquiv_tmul, Polynomial.coeff_monomial]
  by_cases h : n=j
  · subst j
    simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm h), h]

end Algebra

end CannasHarness.Smooth.Ch30CartanPrincipal
