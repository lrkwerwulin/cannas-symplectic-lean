import CannasHarness.Chapter25ActualHW19RectangularForm

/-! The actual left U(k)-action on complex k-by-n matrices is jointly
smooth and preserves the original whole symplectic form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator BigOperators
open ContinuousLinearMap ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch25HW19Rectangular
open Ch25HW19Unitary
open scoped CannasHarness.Smooth.Ch25HW19Unitary
attribute [local instance] matrixRectFiniteReal

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "Aₘ" => Matrix ι κ ℂ
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "K" => UnitaryModel ι
local notation "IK" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,M)
local notation "IA" => 𝓘(ℝ,Aₘ)

/-- Left multiplication as a genuine continuous real bilinear map
between the original square and rectangular matrix vector spaces. -/
def rectLeftBilin : M →L[ℝ] Aₘ →L[ℝ] Aₘ := by
  let L : M →ₗ[ℝ] Aₘ →ₗ[ℝ] Aₘ :=
    { toFun := fun G =>
        { toFun := fun A => G*A
          map_add' := fun A B => Matrix.mul_add G A B
          map_smul' := fun c A => Matrix.mul_smul G c A }
      map_add' := fun G H => LinearMap.ext (fun A => Matrix.add_mul G H A)
      map_smul' := fun c G => LinearMap.ext (fun A => Matrix.smul_mul c G A) }
  exact ((LinearMap.toContinuousLinearMap : (Aₘ →ₗ[ℝ] Aₘ) ≃ₗ[ℝ] (Aₘ →L[ℝ] Aₘ)).toLinearMap.comp
    L).toContinuousLinearMap

@[simp] theorem rectLeftBilin_apply (G : M) (A : Aₘ) : rectLeftBilin G A = G*A := rfl

variable [DecidableEq ι]

def actualRectangularUnitaryAction : SmoothAction K U Aₘ Aₘ where
  action g A := (g:M)*A
  one A := Matrix.one_mul A
  mul g h A := Matrix.mul_assoc (g:M) (h:M) A
  smooth := by
    have hi : ContMDiff (ModelWithCorners.prod IK IA) IM ∞ (fun p : U × Aₘ => (p.1:M)) :=
      unitaryIncl_smooth.comp contMDiff_fst
    have hL : ContMDiff IM 𝓘(ℝ,Aₘ →L[ℝ] Aₘ) ∞ (rectLeftBilin (ι := ι) (κ := κ)) :=
      (rectLeftBilin (ι := ι) (κ := κ)).contDiff.contMDiff
    exact (hL.comp hi).clm_apply contMDiff_snd

theorem actualRectangularUnitaryAction_value (g : U) (A : Aₘ) :
    (actualRectangularUnitaryAction (ι := ι) (κ := κ)).action g A = (g:M)*A := rfl

theorem rectForm_leftInvariant (g : U) (p u v : Aₘ) :
    Form.eval₂ (rectStandardSymplectic ι κ).form ((g:M)*p) ((g:M)*u) ((g:M)*v) =
      Form.eval₂ (rectStandardSymplectic ι κ).form p u v := by
  rw [rectStandardSymplectic_eval_column,rectStandardSymplectic_eval_column]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rectColumn_mul,standardForm_unitary_invariant]

theorem actualRectangularUnitaryAction_isSymplectic :
    (actualRectangularUnitaryAction (ι := ι) (κ := κ)).IsSymplectic (rectStandardSymplectic ι κ) := by
  intro g
  let f : Aₘ →L[ℝ] Aₘ := rectLeftBilin (g:M)
  let W := (rectStandardSymplectic ι κ).form
  have heval (p u v : Aₘ) : Form.eval₂ W (f p) (f u) (f v) = Form.eval₂ W p u v :=
    rectForm_leftInvariant g p u v
  funext p
  have hd : mfderiv IA IA f p = f := f.hasFDerivAt.hasMFDerivAt.mfderiv
  change (W (f p)).compContinuousLinearMap (mfderiv IA IA f p) = W p
  erw [hd]
  ext vs
  have hv (w : Fin 2 → Aₘ) : ![w 0,w 1] = w := by
    funext i
    fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact (congrArg (W (f p)) (hv (f ∘ vs))).symm.trans
    ((heval p (vs 0) (vs 1)).trans (congrArg (W p) (hv vs)))

/-- The actual group derivative gives the printed left matrix
multiplication at every column, with no supplied infinitesimal action. -/
theorem actualRectangularUnitaryAction_fundamental (X : K) (A : Aₘ) :
    (actualRectangularUnitaryAction (ι := ι) (κ := κ)).fundamental X A = (X:M)*A := by
  let L : M →L[ℝ] Aₘ := rectLeftBilin.flip A
  let J : U → M := unitaryIncl ι
  have hJ : MDifferentiableAt IK IM J (1 : U) :=
    unitaryIncl_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h := (L.hasFDerivAt (x := J 1)).hasMFDerivAt.comp (1 : U) hJ.hasMFDerivAt
  change mfderiv IK IA (L ∘ J) (1 : U) X = _
  rw [h.mfderiv]
  change L (mfderiv IK IM (unitaryIncl ι) (1 : U) X) = _
  rw [unitaryIncl_derivative_at_one]
  rfl

#print axioms actualRectangularUnitaryAction
#print axioms rectForm_leftInvariant
#print axioms actualRectangularUnitaryAction_isSymplectic
#print axioms actualRectangularUnitaryAction_fundamental
end CannasHarness.Smooth.Ch25HW19Rectangular
