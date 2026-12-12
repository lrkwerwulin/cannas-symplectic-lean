import CannasHarness.Chapter25ActualHW19UnitaryMoment

/-! The original k-by-n complex matrix space is equipped with the genuine
standard symplectic form, expressed as the sum over actual columns. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator BigOperators
open Set ContinuousLinearMap ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch25HW19Rectangular
open Ch25HW19Weights Ch25HW19Unitary Ch16LocalExteriorCalculus

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "Aₘ" => Matrix ι κ ℂ
local notation "V" => (ι → ℂ)
local notation "M" => Matrix ι ι ℂ

theorem matrixRectFiniteReal : FiniteDimensional ℝ Aₘ := by
  change FiniteDimensional ℝ (ι → κ → ℂ)
  infer_instance

attribute [local instance] matrixRectFiniteReal

/-- Genuine continuous linear extraction of one column from the matrix
phase space, without making the columns independent abstract variables. -/
def rectColumn (j : κ) : Aₘ →L[ℝ] V := by
  let L : Aₘ →ₗ[ℝ] V :=
    { toFun := fun A i => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap

@[simp] theorem rectColumn_apply (X : Aₘ) (j : κ) (i : ι) :
    rectColumn j X i = X i j := rfl

theorem rectColumn_mul (G : M) (X : Aₘ) (j : κ) :
    rectColumn j (G*X) = G *ᵥ rectColumn j X := rfl

def rectStandardTwoForm (ι κ : Type) [Fintype ι] [Fintype κ] :
    Form (Matrix ι κ ℂ) (Matrix ι κ ℂ) 2 :=
  fun _ => ∑ j : κ, ((actualComplexStandardSymplectic ι).form (0 : ι → ℂ)).compContinuousLinearMap
    (rectColumn j)

theorem rectStandardTwoForm_eval_column (p u v : Aₘ) :
    Form.eval₂ (rectStandardTwoForm ι κ) p u v =
      ∑ j : κ, Form.eval₂ (actualComplexStandardSymplectic ι).form (rectColumn j p)
        (rectColumn j u) (rectColumn j v) := by
  change
    (∑ j : κ, ((actualComplexStandardSymplectic ι).form (0:V)).compContinuousLinearMap
      (rectColumn j)) ![u,v] = _
  rw [ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have h : (rectColumn j : Aₘ → V) ∘ ![u,v] = ![rectColumn j u,rectColumn j v] := by
    funext i
    fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  let W : V [⋀^Fin 2]→L[ℝ] ℝ := (actualComplexStandardSymplectic ι).form 0
  change W ((rectColumn j : Aₘ → V) ∘ ![u,v]) = W ![rectColumn j u,rectColumn j v]
  exact congrArg W h

theorem rectStandardTwoForm_eval_coordinates (p u v : Aₘ) :
    Form.eval₂ (rectStandardTwoForm ι κ) p u v =
      ∑ j : κ, ∑ i : ι, ((u i j).re * (v i j).im - (v i j).re * (u i j).im) := by
  simp only [rectStandardTwoForm_eval_column,actualComplexStandardSymplectic_eval,rectColumn_apply]

/-- Native two-form on the actual matrix vector manifold: constant,
smooth and closed, and nondegenerate on the entire matrix phase space. -/
def rectStandardSymplectic (ι κ : Type) [Fintype ι] [Fintype κ] :
    SymplecticForm (Matrix ι κ ℂ) (Matrix ι κ ℂ) := by
  let T := Matrix ι κ ℂ
  let W : T [⋀^Fin 2]→L[ℝ] ℝ := ∑ j : κ,
    ((actualComplexStandardSymplectic ι).form (0 : ι → ℂ)).compContinuousLinearMap (rectColumn j)
  refine ⟨rectStandardTwoForm ι κ,?_,?_,?_⟩
  · intro p
    rw [inChart_model]
    exact (contDiff_const : ContDiff ℝ ∞ (fun _ : T => W)).contDiffOn
  · intro p y _
    rw [inChart_model]
    change extDerivWithin (Function.const T W) _ y = 0
    rw [extDerivWithin, fderivWithin_const]
    exact map_zero (alternatizeUncurryFinCLM ℝ T ℝ)
  · intro p u hu
    let v : T := fun i j => Complex.I * u i j
    have hv := hu v
    rw [rectStandardTwoForm_eval_coordinates] at hv
    have h : (∑ j : κ, ∑ i : ι, Complex.normSq (u i j)) = 0 := by
      convert hv using 1
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      simp only [v,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
        Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,zero_add]
      ring
    change (show T from u) = (0:T)
    ext i j
    have hj : (∑ i : ι, Complex.normSq (u i j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (u i j)))).mp h j
          (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (u i j))).mp hj i
        (Finset.mem_univ i))

theorem rectStandardSymplectic_eval_column (p u v : Aₘ) :
    Form.eval₂ (rectStandardSymplectic ι κ).form p u v =
      ∑ j : κ, Form.eval₂ (actualComplexStandardSymplectic ι).form (rectColumn j p)
        (rectColumn j u) (rectColumn j v) :=
  rectStandardTwoForm_eval_column p u v

theorem rectStandardSymplectic_eval_coordinates (p u v : Aₘ) :
    Form.eval₂ (rectStandardSymplectic ι κ).form p u v =
      ∑ j : κ, ∑ i : ι, ((u i j).re * (v i j).im - (v i j).re * (u i j).im) :=
  rectStandardTwoForm_eval_coordinates p u v

#print axioms rectColumn
#print axioms rectColumn_mul
#print axioms rectStandardTwoForm_eval_column
#print axioms rectStandardSymplectic
#print axioms rectStandardSymplectic_eval_coordinates
end CannasHarness.Smooth.Ch25HW19Rectangular
