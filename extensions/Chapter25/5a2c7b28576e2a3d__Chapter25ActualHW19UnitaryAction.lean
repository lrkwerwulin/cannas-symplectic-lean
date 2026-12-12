import CannasHarness.Chapter25ActualHW19UnitaryManifold
import CannasHarness.Chapter25ActualHW19UnitaryLinear

/-! Genuine joint smooth natural action, full symplectic invariance, and
its actual native fundamental field on the original complex vectors. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator BigOperators
open ContinuousLinearMap ContinuousAlternatingMap NormedSpace
namespace CannasHarness.Smooth.Ch25HW19Unitary
open Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch25HW19Unitary

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "V" => (ι → ℂ)
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "K" => UnitaryModel ι
local notation "IK" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,M)
local notation "IV" => 𝓘(ℝ,V)

def actualUnitaryNatural : SmoothAction K U V V where
  action A z := (A:M) *ᵥ z
  one z := Matrix.one_mulVec z
  mul A B z := (Matrix.mulVec_mulVec z (A:M) (B:M)).symm
  smooth := by
    have hA : ContMDiff (ModelWithCorners.prod IK IV) IM ∞ (fun p : U × V => (p.1:M)) :=
      unitaryIncl_smooth.comp contMDiff_fst
    have hL : ContMDiff IM 𝓘(ℝ,V →L[ℝ] V) ∞ (matVecBilin (ι := ι)) :=
      (matVecBilin (ι := ι)).contDiff.contMDiff
    exact (hL.comp hA).clm_apply contMDiff_snd

theorem actualUnitaryNatural_action (g : U) (z : V) :
    (actualUnitaryNatural (ι := ι)).action g z = (g:M) *ᵥ z := rfl

theorem actualUnitaryNatural_isSymplectic :
    (actualUnitaryNatural (ι := ι)).IsSymplectic (actualComplexStandardSymplectic ι) := by
  intro g
  let f : V →L[ℝ] V := matVecBilin (g:M)
  let W := actualComplexStandardTwoForm ι
  have heval (p u v : V) : Form.eval₂ W (f p) (f u) (f v) = Form.eval₂ W p u v :=
    standardForm_unitary_invariant g p u v
  funext p
  have hd : mfderiv IV IV f p = f := f.hasFDerivAt.hasMFDerivAt.mfderiv
  change (W (f p)).compContinuousLinearMap (mfderiv IV IV f p) = W p
  erw [hd]
  ext vs
  have hv (w : Fin 2 → V) : ![w 0,w 1] = w := by
    funext i
    fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact (congrArg (W (f p)) (hv (f ∘ vs))).symm.trans
    ((heval p (vs 0) (vs 1)).trans (congrArg (W p) (hv vs)))

/-- Literal native tangent, evaluated in the same original vector coordinates. -/
theorem actualUnitaryNatural_fundamental (X : K) (z : V) :
    (actualUnitaryNatural (ι := ι)).fundamental X z = (X:M) *ᵥ z := by
  let L : M →L[ℝ] V := matVecBilin.flip z
  let J : U → M := unitaryIncl ι
  have hJ : MDifferentiableAt IK IM J (1 : U) :=
    unitaryIncl_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h := (L.hasFDerivAt (x := J 1)).hasMFDerivAt.comp (1 : U) hJ.hasMFDerivAt
  change mfderiv IK IV (L ∘ J) (1 : U) X = _
  rw [h.mfderiv]
  change L (mfderiv IK IM (unitaryIncl ι) (1 : U) X) = _
  rw [unitaryIncl_derivative_at_one]
  rfl

theorem actualUnitaryExp_hom_add (X : K) (s t : ℝ) :
    unitaryExp ((s+t) • X) = unitaryExp (s • X) * unitaryExp (t • X) := by
  apply Subtype.ext
  change exp ((s+t) • (X:M)) = exp (s • (X:M)) * exp (t • (X:M))
  rw [add_smul,exp_add_of_commute (((Commute.refl (X:M)).smul_left s).smul_right t)]

theorem actualUnitaryExp_generates (X : K) (z : V) :
    HasDerivAt (fun t : ℝ => (actualUnitaryNatural (ι := ι)).action (unitaryExp (t • X)) z)
      ((X:M) *ᵥ z) 0 := by
  let L : M →L[ℝ] V := matVecBilin.flip z
  exact L.hasFDerivAt.comp_hasDerivAt 0 (unitaryExp_ambientDerivAt_zero X)

#print axioms actualUnitaryNatural
#print axioms actualUnitaryNatural_isSymplectic
#print axioms actualUnitaryNatural_fundamental
#print axioms actualUnitaryExp_hom_add
#print axioms actualUnitaryExp_generates
end CannasHarness.Smooth.Ch25HW19Unitary
