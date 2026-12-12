import CannasHarness.Chapter22ActualHW17LiePoissonLeibniz
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cannas HW17 (8), directly on smooth functions: differentiate the actual
bracket once, apply symmetry of the actual Hessians, and cancel the remaining
nested brackets by the source Lie algebra's Jacobi identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff
namespace CannasHarness.Smooth.Ch22HW17
open scoped CannasHarness.Smooth.Ch22HW17

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
local notation "D" => Hw17LieDual L

theorem hw17DifferentialVector_derivative_pairing {f : D → ℝ} (hf : ContDiff ℝ ∞ f) (ξ v w : D) :
    w (fderiv ℝ (hw17DifferentialVector L f) ξ v) = fderiv ℝ (fderiv ℝ f) ξ v w := by
  let B := (hw17ActualBidualEvaluation L).symm.toContinuousLinearMap
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd := (B.hasFDerivAt.comp ξ ((hf'.differentiable (by simp) ξ).hasFDerivAt)).fderiv
  change fderiv ℝ (hw17DifferentialVector L f) ξ =
    B.comp (fderiv ℝ (fderiv ℝ f) ξ) at hd
  rw [hd,ContinuousLinearMap.comp_apply]
  exact hw17ActualBidualEvaluation_symm_apply L _ _

theorem hw17DifferentialVector_derivative_symm {f : D → ℝ} (hf : ContDiff ℝ ∞ f) (ξ v w : D) :
    w (fderiv ℝ (hw17DifferentialVector L f) ξ v) =
      v (fderiv ℝ (hw17DifferentialVector L f) ξ w) := by
  rw [hw17DifferentialVector_derivative_pairing L hf,hw17DifferentialVector_derivative_pairing L hf]
  have hs : IsSymmSndFDerivAt ℝ f ξ := hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    change ((2:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  exact hs.eq v w

theorem hw17LiePoissonBracket_fderiv_apply {f g : D → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (ξ v : D) :
    fderiv ℝ (hw17LiePoissonBracket L f g) ξ v =
      v ⁅hw17DifferentialVector L f ξ,hw17DifferentialVector L g ξ⁆ +
      ξ ⁅fderiv ℝ (hw17DifferentialVector L f) ξ v,hw17DifferentialVector L g ξ⁆ +
      ξ ⁅hw17DifferentialVector L f ξ,fderiv ℝ (hw17DifferentialVector L g) ξ v⁆ := by
  let F := hw17DifferentialVector L f
  let G := hw17DifferentialVector L g
  let B := hw17ActualLieContinuousBracket L
  have hf' : HasFDerivAt F (fderiv ℝ F ξ) ξ :=
    ((hw17DifferentialVector_smooth L hf).differentiable (by simp) ξ).hasFDerivAt
  have hg' : HasFDerivAt G (fderiv ℝ G ξ) ξ :=
    ((hw17DifferentialVector_smooth L hg).differentiable (by simp) ξ).hasFDerivAt
  have hB := (B.hasFDerivAt.comp ξ hf').clm_apply hg'
  have h := ((hasFDerivAt_id (𝕜:=ℝ) ξ).clm_apply hB).fderiv
  have hh := congrArg (fun K : D →L[ℝ] ℝ => K v) h
  change fderiv ℝ (hw17LiePoissonBracket L f g) ξ v = _ at hh
  rw [hh]
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.id_apply]
  change ξ (⁅F ξ,fderiv ℝ G ξ v⁆ + ⁅fderiv ℝ F ξ v,G ξ⁆) + v ⁅F ξ,G ξ⁆ = _
  rw [map_add]
  change ξ ⁅F ξ,fderiv ℝ G ξ v⁆ + ξ ⁅fderiv ℝ F ξ v,G ξ⁆ + v ⁅F ξ,G ξ⁆ =
    v ⁅F ξ,G ξ⁆ + ξ ⁅fderiv ℝ F ξ v,G ξ⁆ + ξ ⁅F ξ,fderiv ℝ G ξ v⁆
  ring

/-- The precise first variation of a nested bracket. The two last terms are
the Hessian contractions with opposite signs. -/
theorem hw17LiePoissonBracket_nested {f g h : D → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (ξ : D) :
    hw17LiePoissonBracket L (hw17LiePoissonBracket L f g) h ξ =
      ξ ⁅⁅hw17DifferentialVector L f ξ,hw17DifferentialVector L g ξ⁆,hw17DifferentialVector L h ξ⁆ +
      (hw17CoadjointDirection L ξ (hw17DifferentialVector L g ξ))
        (fderiv ℝ (hw17DifferentialVector L f) ξ
          (hw17CoadjointDirection L ξ (hw17DifferentialVector L h ξ))) -
      (hw17CoadjointDirection L ξ (hw17DifferentialVector L f ξ))
        (fderiv ℝ (hw17DifferentialVector L g) ξ
          (hw17CoadjointDirection L ξ (hw17DifferentialVector L h ξ))) := by
  rw [hw17LiePoissonBracket_as_directionalDifferential,hw17LiePoissonBracket_fderiv_apply L hf hg]
  simp only [hw17CoadjointDirection_apply]
  let T := fderiv ℝ (hw17DifferentialVector L g) ξ
    (hw17CoadjointDirection L ξ (hw17DifferentialVector L h ξ))
  have hs : ξ ⁅hw17DifferentialVector L f ξ,T⁆ =
      - ξ ⁅T,hw17DifferentialVector L f ξ⁆ := by rw [← map_neg,lie_skew]
  change _ + _ + ξ ⁅hw17DifferentialVector L f ξ,T⁆ =
    _ + _ - ξ ⁅T,hw17DifferentialVector L f ξ⁆
  rw [hs,sub_eq_add_neg]

def hw17LiePoissonJacobiator (f g h : D → ℝ) : D → ℝ :=
  hw17LiePoissonBracket L (hw17LiePoissonBracket L f g) h +
  hw17LiePoissonBracket L (hw17LiePoissonBracket L g h) f +
  hw17LiePoissonBracket L (hw17LiePoissonBracket L h f) g

omit [LieAlgebra ℝ L] [FiniteDimensional ℝ L] in
private theorem hw17LeftNestedLieJacobi (a b c : L) :
    ⁅⁅a,b⁆,c⁆ + ⁅⁅b,c⁆,a⁆ + ⁅⁅c,a⁆,b⁆ = 0 := by
  rw [← lie_skew ⁅a,b⁆ c, ← lie_skew ⁅b,c⁆ a, ← lie_skew ⁅c,a⁆ b]
  have hj : -(⁅a,⁅b,c⁆⁆ + ⁅b,⁅c,a⁆⁆ + ⁅c,⁅a,b⁆⁆) = 0 := by rw [lie_jacobi,neg_zero]
  convert hj using 1
  abel

/-- Actual Jacobi identity for all smooth real functions on the full finite
Lie dual, not only a check on linear coordinates. -/
theorem homework17_8_actual_liePoisson_jacobi {f g h : D → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    hw17LiePoissonJacobiator L f g h = 0 := by
  funext ξ
  change hw17LiePoissonBracket L (hw17LiePoissonBracket L f g) h ξ +
    hw17LiePoissonBracket L (hw17LiePoissonBracket L g h) f ξ +
    hw17LiePoissonBracket L (hw17LiePoissonBracket L h f) g ξ = 0
  rw [hw17LiePoissonBracket_nested L hf hg,hw17LiePoissonBracket_nested L hg hh,
    hw17LiePoissonBracket_nested L hh hf]
  let a := hw17DifferentialVector L f ξ
  let b := hw17DifferentialVector L g ξ
  let c := hw17DifferentialVector L h ξ
  let A := hw17CoadjointDirection L ξ a
  let B := hw17CoadjointDirection L ξ b
  let C := hw17CoadjointDirection L ξ c
  let F := fderiv ℝ (hw17DifferentialVector L f) ξ
  let G := fderiv ℝ (hw17DifferentialVector L g) ξ
  let H := fderiv ℝ (hw17DifferentialVector L h) ξ
  change (ξ ⁅⁅a,b⁆,c⁆ + B (F C) - A (G C)) +
    (ξ ⁅⁅b,c⁆,a⁆ + C (G A) - B (H A)) +
    (ξ ⁅⁅c,a⁆,b⁆ + A (H B) - C (F B)) = 0
  have hJ : ξ ⁅⁅a,b⁆,c⁆ + ξ ⁅⁅b,c⁆,a⁆ + ξ ⁅⁅c,a⁆,b⁆ = 0 := by
    rw [← map_add,← map_add,hw17LeftNestedLieJacobi L a b c,map_zero]
  have hF : B (F C) = C (F B) := hw17DifferentialVector_derivative_symm L hf ξ C B
  have hG : C (G A) = A (G C) := hw17DifferentialVector_derivative_symm L hg ξ A C
  have hH : A (H B) = B (H A) := hw17DifferentialVector_derivative_symm L hh ξ B A
  linarith only [hJ,hF,hG,hH]

#print axioms hw17DifferentialVector_derivative_pairing
#print axioms hw17DifferentialVector_derivative_symm
#print axioms hw17LiePoissonBracket_fderiv_apply
#print axioms hw17LiePoissonBracket_nested
#print axioms homework17_8_actual_liePoisson_jacobi
end CannasHarness.Smooth.Ch22HW17
