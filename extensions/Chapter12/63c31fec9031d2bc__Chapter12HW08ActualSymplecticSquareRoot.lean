import CannasHarness.Chapter12HW08ActualSymplecticAction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Tactic.NoncommRing

/-! The genuine local square root in the symplectic self-adjoint
operator space. It is constructed on an explicit Banach ball by
the quantitative inverse-function theorem, not assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
open Set Function Topology Metric
open scoped NNReal
namespace CannasHarness.Smooth.Ch12HW08SymplecticTopology
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualSymplecticSelfAdjoint (B : SympBilin E) : Submodule ℝ (SympEnd E) where
  carrier := {T | ∀ x y : E, B (T x) y=B x (T y)}
  zero_mem' := by
    intro x y
    simp
  add_mem' := by
    intro A D hA hD x y
    change B (A x+D x) y=B x (A y+D y)
    rw [map_add,add_apply,map_add,hA x y,hD x y]
  smul_mem' := by
    intro a A hA x y
    change B (a • A x) y=B x (a • A y)
    rw [map_smul,smul_apply,map_smul,hA x y]

instance actualSymplecticSelfAdjointNormed (B : SympBilin E) :
    NormedAddCommGroup (actualSymplecticSelfAdjoint B) :=
  (actualSymplecticSelfAdjoint B).normedAddCommGroup

instance actualSymplecticSelfAdjointNormedSpace (B : SympBilin E) :
    NormedSpace ℝ (actualSymplecticSelfAdjoint B) :=
  Submodule.normedSpace (𝕜:=ℝ) (R:=ℝ) (actualSymplecticSelfAdjoint B)

theorem actual_symplectic_self_adjoint_is_closed (B : SympBilin E) :
    IsClosed (actualSymplecticSelfAdjoint B : Set (SympEnd E)) := by
  have h (x y : E) : IsClosed {T : SympEnd E | B (T x) y=B x (T y)} := by
    have hE (z : E) : Continuous (fun T : SympEnd E => T z) :=
      continuous_id.clm_apply continuous_const
    exact isClosed_eq ((B.continuous.comp (hE x)).clm_apply continuous_const)
      ((B x).continuous.comp (hE y))
  have e : (actualSymplecticSelfAdjoint B : Set (SympEnd E)) =
      ⋂ x : E, ⋂ y : E, {T : SympEnd E | B (T x) y=B x (T y)} := by
    ext T
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    rfl
  rw [e]
  exact isClosed_iInter (fun x => isClosed_iInter (h x))

instance actualSymplecticSelfAdjointComplete [CompleteSpace E] (B : SympBilin E) :
    CompleteSpace (actualSymplecticSelfAdjoint B) :=
  completeSpace_coe_iff_isComplete.2 (actual_symplectic_self_adjoint_is_closed B).isComplete

def actualSymplecticAdjointSquare (B : SympBilin E)
    (T : actualSymplecticSelfAdjoint B) : actualSymplecticSelfAdjoint B :=
  ⟨(T:SympEnd E)*(T:SympEnd E),by
    intro x y
    change B (T.1 (T.1 x)) y=B x (T.1 (T.1 y))
    exact (T.2 (T.1 x) y).trans (T.2 x (T.1 y))⟩

def actualSymplecticSquareCorrection (B : SympBilin E)
    (T : actualSymplecticSelfAdjoint B) : actualSymplecticSelfAdjoint B :=
  (2:ℝ) • T + actualSymplecticAdjointSquare B T

theorem actual_symplectic_square_correction_zero (B : SympBilin E) :
    actualSymplecticSquareCorrection B 0=0 := by
  apply Subtype.ext
  change (2:ℝ) • (0:SympEnd E)+0*0=0
  simp

def actualSymplecticDilationTwo (B : SympBilin E) :
    actualSymplecticSelfAdjoint B ≃L[ℝ] actualSymplecticSelfAdjoint B where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ _ 2 (by norm_num)
  continuous_toFun := continuous_const_smul (2:ℝ)
  continuous_invFun := continuous_const_smul (2:ℝ)⁻¹

theorem actual_symplectic_dilation_inverse_bound (B : SympBilin E) :
    ‖((actualSymplecticDilationTwo B).symm :
      actualSymplecticSelfAdjoint B →L[ℝ] actualSymplecticSelfAdjoint B)‖ ≤ 1/2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun T => ?_)
  change ‖(2:ℝ)⁻¹ • T‖ ≤ (1/2:ℝ)*‖T‖
  rw [norm_smul]
  norm_num [Real.norm_eq_abs]

theorem actual_symplectic_square_approximates_two_on_quarter_ball (B : SympBilin E) :
    ApproximatesLinearOn (𝕜:=ℝ) (actualSymplecticSquareCorrection B)
      (actualSymplecticDilationTwo B).toContinuousLinearMap (ball 0 (1/4)) (1/2) := by
  intro X hX Y hY
  have hx : ‖X.1‖ < 1/4 := by
    change dist X 0 < 1/4 at hX
    rw [dist_zero_right] at hX
    exact hX
  have hy : ‖Y.1‖ < 1/4 := by
    change dist Y 0 < 1/4 at hY
    rw [dist_zero_right] at hY
    exact hY
  change ‖(2:ℝ) • X.1+X.1*X.1-((2:ℝ) • Y.1+Y.1*Y.1)-
    (2:ℝ) • (X.1-Y.1)‖ ≤ ((1/2:ℝ≥0):ℝ)*‖X.1-Y.1‖
  have e : (2:ℝ) • X.1+X.1*X.1-((2:ℝ) • Y.1+Y.1*Y.1)-(2:ℝ) • (X.1-Y.1)
      = X.1*X.1-Y.1*Y.1 := by
    rw [smul_sub]
    abel_nf
  rw [e,show X.1*X.1-Y.1*Y.1=X.1*(X.1-Y.1)+(X.1-Y.1)*Y.1 by noncomm_ring]
  calc
    _ ≤ ‖X.1‖*‖X.1-Y.1‖+‖X.1-Y.1‖*‖Y.1‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = (‖X.1‖+‖Y.1‖)*‖X.1-Y.1‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      change ‖X.1‖+‖Y.1‖≤((1/2:ℝ≥0):ℝ)
      norm_num at hx hy ⊢
      linarith only [hx,hy]) (norm_nonneg _)

theorem actual_symplectic_square_approximation_small (B : SympBilin E) :
    Subsingleton (actualSymplecticSelfAdjoint B) ∨
      (1/2:ℝ≥0) < ‖((actualSymplecticDilationTwo B).symm :
        actualSymplecticSelfAdjoint B →L[ℝ] actualSymplecticSelfAdjoint B)‖₊⁻¹ := by
  obtain h | h := (actualSymplecticDilationTwo B).subsingleton_or_nnnorm_symm_pos
  · exact Or.inl h
  · right
    let L : actualSymplecticSelfAdjoint B →L[ℝ] actualSymplecticSelfAdjoint B :=
      (actualSymplecticDilationTwo B).symm
    have hN : 0 < ‖L‖ := by exact_mod_cast h
    have hL : ‖L‖ ≤ 1/2 := actual_symplectic_dilation_inverse_bound B
    apply NNReal.coe_lt_coe.mp
    change ((1/2:ℝ≥0):ℝ) < ((‖L‖₊⁻¹:ℝ≥0):ℝ)
    rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_two,NNReal.coe_inv,coe_nnnorm,← one_div]
    exact (lt_div_iff₀ hN).2 (by linarith only [hL])

def actualSymplecticSquareOpenPartial [CompleteSpace E] (B : SympBilin E) :
    OpenPartialHomeomorph (actualSymplecticSelfAdjoint B) (actualSymplecticSelfAdjoint B) :=
  (actual_symplectic_square_approximates_two_on_quarter_ball B).toOpenPartialHomeomorph
    (actualSymplecticSquareCorrection B) (ball 0 (1/4))
    (actual_symplectic_square_approximation_small B) isOpen_ball

theorem actual_symplectic_square_open_partial_source [CompleteSpace E] (B : SympBilin E) :
    (actualSymplecticSquareOpenPartial B).source=ball 0 (1/4) := rfl

theorem actual_symplectic_square_open_partial_zero [CompleteSpace E] (B : SympBilin E) :
    (0:actualSymplecticSelfAdjoint B) ∈ (actualSymplecticSquareOpenPartial B).target := by
  have hs : (0:actualSymplecticSelfAdjoint B) ∈ (actualSymplecticSquareOpenPartial B).source :=
    by rw [actual_symplectic_square_open_partial_source]; exact Metric.mem_ball_self (by norm_num)
  have ht := (actualSymplecticSquareOpenPartial B).map_source hs
  have h0 : actualSymplecticSquareOpenPartial B 0=0 := actual_symplectic_square_correction_zero B
  rwa [h0] at ht

theorem actual_symplectic_square_root_exact [CompleteSpace E] (B : SympBilin E)
    (Y : actualSymplecticSelfAdjoint B) (hY : Y∈(actualSymplecticSquareOpenPartial B).target) :
    let T := (actualSymplecticSquareOpenPartial B).symm Y
    ‖T.1‖<1/4 ∧
      (1+T.1)*(1+T.1) = (1:SympEnd E)+Y.1 := by
  let e := actualSymplecticSquareOpenPartial B
  let T := e.symm Y
  have ht : T ∈ e.source := e.map_target hY
  have hT : ‖T.1‖ < 1/4 := by
    change T∈(actualSymplecticSquareOpenPartial B).source at ht
    rw [actual_symplectic_square_open_partial_source] at ht
    change dist T 0<1/4 at ht
    rw [dist_zero_right] at ht
    exact ht
  have h := congrArg (fun Z : actualSymplecticSelfAdjoint B => Z.1) (e.right_inv hY)
  change (2:ℝ) • T.1+T.1*T.1=Y.1 at h
  refine ⟨hT,?_⟩
  rw [← h,two_smul]
  noncomm_ring

#print axioms actual_symplectic_self_adjoint_is_closed
#print axioms actual_symplectic_dilation_inverse_bound
#print axioms actual_symplectic_square_approximates_two_on_quarter_ball
#print axioms actual_symplectic_square_approximation_small
#print axioms actual_symplectic_square_open_partial_zero
#print axioms actual_symplectic_square_root_exact
end CannasHarness.Smooth.Ch12HW08SymplecticTopology
