import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Conjugation by an arbitrary element of the original Lie group
preserves the actual native bracket. No connectedness, action paths,
averaging or compactness enter the argument. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function VectorField
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26OrbitDescent

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "TG" => GroupLieAlgebra ID G

private def conj (g h : G) : G := g*h*g⁻¹

private theorem conj_smooth (g : G) : ContMDiff ID ID ∞ (conj g) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

omit [TopologicalSpace G] in
private theorem conj_inv_comp (g : G) : conj g⁻¹ ∘ conj g = id := by
  funext x
  simp [conj, mul_assoc]

private theorem conj_diff_inverse (g p : G) :
    (show D →L[ℝ] D from mfderiv ID ID (conj g) p).IsInvertible := by
  let f := conj g
  let h := conj g⁻¹
  let A : D →L[ℝ] D := mfderiv ID ID f p
  let C : D →L[ℝ] D := mfderiv ID ID h (f p)
  have he : h ∘ f = id := conj_inv_comp g
  have he' : f ∘ h = id := by simpa [f,h,inv_inv] using conj_inv_comp g⁻¹
  have hc := mfderiv_comp (x := p) ((conj_smooth (D := D) g⁻¹).mdifferentiableAt (x := f p) (by simp))
    ((conj_smooth (D := D) g).mdifferentiableAt (by simp))
  have ha := mfderiv_comp (x := f p) ((conj_smooth (D := D) g).mdifferentiableAt (x := h (f p)) (by simp))
    ((conj_smooth (D := D) g⁻¹).mdifferentiableAt (by simp))
  have hpt : h (f p) = p := congrFun he p
  rw [he,mfderiv_id] at hc
  rw [he',mfderiv_id,hpt] at ha
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (show A.comp C = ContinuousLinearMap.id ℝ D from ha.symm)
    (show C.comp A = ContinuousLinearMap.id ℝ D from hc.symm)

omit [LieGroup ID ∞ G] in
def ch26AdjointLinear (g : G) : TG →L[ℝ] TG :=
  mfderiv ID ID (conj g) 1

omit [LieGroup ID ∞ G] in
theorem ch26_adjointLinear_apply (g : G) (X : TG) :
    ch26AdjointLinear (D := D) g X = adjointAtOne (D := D) g X := rfl

private theorem conj_left_field (g p : G) (v : TG) :
    mfderiv ID ID (conj g) p (mulInvariantVectorField v p) =
      mulInvariantVectorField (ch26AdjointLinear (D := D) g v) (conj g p) := by
  let f := conj g
  let L : G → G := fun h => p*h
  let R : G → G := fun h => f p*h
  have hf := conj_smooth (D := D) g
  have hL : ContMDiff ID ID ∞ L := contMDiff_const.mul contMDiff_id
  have hR : ContMDiff ID ID ∞ R := contMDiff_const.mul contMDiff_id
  have he : f ∘ L = R ∘ f := by
    funext x
    change conj g (p*x) = conj g p * conj g x
    simp [conj, mul_assoc]
  have h1 : f 1 = 1 := by simp [f,conj]
  have hl := mfderiv_comp (x := (1 : G)) (hf.mdifferentiableAt (x := L 1) (by simp))
    (hL.mdifferentiableAt (by simp))
  have hr := mfderiv_comp (x := (1 : G)) (hR.mdifferentiableAt (x := f 1) (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [he, hr, h1, show L 1 = p from mul_one p] at hl
  exact (DFunLike.congr_fun hl v).symm

private theorem conj_mpullback (g : G) (v : TG) :
    mpullback ID ID (conj g) (mulInvariantVectorField (ch26AdjointLinear (D := D) g v)) =
      mulInvariantVectorField v := by
  funext p
  rw [mpullback_apply,←conj_left_field g p v]
  exact (conj_diff_inverse (D := D) g p).inverse_apply_self _

/-- The literal adjoint on tangent vectors at the group unit is a bracket
homomorphism on all components of the group. -/
theorem ch26_actual_adjoint_preserves_bracket [CompleteSpace D] (g : G) (X Y : TG) :
    ch26AdjointLinear (D := D) g ⁅X,Y⁆ =
      ⁅ch26AdjointLinear (D := D) g X,ch26AdjointLinear (D := D) g Y⁆ := by
  let A := ch26AdjointLinear (D := D) g
  letI : LieGroup ID (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  have hn : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by rw [minSmoothness_of_isRCLikeNormedField]
  have hs : ContMDiff ID ID 2 (conj g) := (conj_smooth (D := D) g).of_le
    (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have h := mpullback_mlieBracket (n := 2) (I := ID) (I' := ID) (f := conj g) (x₀ := (1 : G))
    (mdifferentiableAt_mulInvariantVectorField (A X)) (mdifferentiableAt_mulInvariantVectorField (A Y))
    hs.contMDiffAt hn
  rw [conj_mpullback g X,conj_mpullback g Y,mpullback_apply] at h
  have he : conj g 1 = 1 := by simp [conj]
  rw [he] at h
  have hi : A.IsInvertible := conj_diff_inverse (D := D) g 1
  exact (hi.inverse_apply_eq.mp (show A.inverse ⁅A X,A Y⁆ = ⁅X,Y⁆ from h)).symm

#print axioms ch26_actual_adjoint_preserves_bracket
end CannasHarness.Smooth.Ch26OrbitDescent
