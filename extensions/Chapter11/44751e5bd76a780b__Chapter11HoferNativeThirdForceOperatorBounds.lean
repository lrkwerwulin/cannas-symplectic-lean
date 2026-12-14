import CannasHarness.Chapter11HoferNativeThirdForceFiniteL2Sum

/-! Exact operator-norm bounds for the actual nested operator slots
and continuity of the same first/second/third coefficient
derivatives on their true smooth domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19100000
set_option synthInstance.maxHeartbeats 1210000
set_option synthInstance.maxSize 768
noncomputable section
open Set Filter Function Metric Manifold MeasureTheory Topology
open scoped BigOperators ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/- Fix the canonical instances at each nested level to avoid repeated
instance-search expansion; these are local aliases, not new structures. -/
local notation "L₁" => F→L[ℝ]F
local notation "L₂" => F→L[ℝ]L₁
local notation "L₃" => F→L[ℝ]L₂
local notation "L₄" => F→L[ℝ]L₃
local instance : NormedAddCommGroup L₁ := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ L₁ := inferInstance
local instance : NormedAddCommGroup L₂ := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ L₂ := inferInstance
local instance : NormedAddCommGroup L₃ := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ L₃ := inferInstance
local instance : NormedAddCommGroup L₄ := ContinuousLinearMap.toNormedAddCommGroup


theorem native_bishop_CR_two_slot_opNorm
    (A : F→L[ℝ](F→L[ℝ]F)) (u v : F) :
    ‖A u v‖≤‖A‖*(‖u‖*‖v‖) := by
  calc
    _≤‖A u‖*‖v‖ := (A u).le_opNorm _
    _≤(‖A‖*‖u‖)*‖v‖ := mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
    _=_ := mul_assoc _ _ _

theorem native_bishop_CR_three_slot_opNorm
    (A : F→L[ℝ](F→L[ℝ](F→L[ℝ]F))) (u v w : F) :
    ‖A u v w‖≤‖A‖*(‖u‖*‖v‖*‖w‖) := by
  calc
    _≤‖A u‖*(‖v‖*‖w‖) := native_bishop_CR_two_slot_opNorm _ _ _
    _≤(‖A‖*‖u‖)*(‖v‖*‖w‖) :=
      mul_le_mul_of_nonneg_right (A.le_opNorm _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _=_ := by ring

theorem native_bishop_CR_four_slot_opNorm
    (A : F→L[ℝ](F→L[ℝ](F→L[ℝ](F→L[ℝ]F)))) (u v w y : F) :
    ‖A u v w y‖≤‖A‖*(‖u‖*‖v‖*‖w‖*‖y‖) := by
  calc
    _≤‖A u‖*(‖v‖*‖w‖*‖y‖) := native_bishop_CR_three_slot_opNorm _ _ _ _
    _≤(‖A‖*‖u‖)*(‖v‖*‖w‖*‖y‖) :=
      mul_le_mul_of_nonneg_right (A.le_opNorm _) (by positivity)
    _=_ := by ring

theorem native_bishop_CR_nested_operator_derivatives_continuousAt
    (A : F→F→L[ℝ]F) (y : F) (hA : ContDiffAt ℝ ∞ A y) :
    ContinuousAt (fderiv ℝ A) y ∧ ContinuousAt (fderiv ℝ (fderiv ℝ A)) y ∧
      ContinuousAt (fderiv ℝ (fderiv ℝ (fderiv ℝ A))) y := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ A) y := hA.fderiv_right (m:=∞) (by simp)
  have h2 := ContDiffAt.fderiv_right (f:=fderiv ℝ A) (m:=1) h1
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  exact ⟨h1.continuousAt,h2.continuousAt,h2.continuousAt_fderiv one_ne_zero⟩

theorem native_bishop_CR_two_slot_cap (A : L₂) (u v : F) (M U V : ℝ)
    (hM : ‖A‖≤M) (hu : ‖u‖≤U) (hv : ‖v‖≤V) :
    ‖A u v‖≤M*(U*V) :=
  (native_bishop_CR_two_slot_opNorm A u v).trans <|
    mul_le_mul hM (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
      (by positivity) ((norm_nonneg _).trans hM)

theorem native_bishop_CR_three_slot_cap (A : L₃) (u v w : F) (M U V W : ℝ)
    (hM : ‖A‖≤M) (hu : ‖u‖≤U) (hv : ‖v‖≤V) (hw : ‖w‖≤W) :
    ‖A u v w‖≤M*(U*V*W) :=
  (native_bishop_CR_three_slot_opNorm A u v w).trans <|
    mul_le_mul hM (mul_le_mul (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
      hw (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hu) ((norm_nonneg _).trans hv)))
      (by positivity) ((norm_nonneg _).trans hM)

theorem native_bishop_CR_four_slot_cap (A : L₄) (u v w y : F) (M G : ℝ)
    (hM : ‖A‖≤M) (hu : ‖u‖≤G) (hv : ‖v‖≤G) (hw : ‖w‖≤G) (hy : ‖y‖≤G) :
    ‖A u v w y‖≤M*G^4 := by
  have hG := (norm_nonneg _).trans hu
  calc
    _≤‖A‖*(‖u‖*‖v‖*‖w‖*‖y‖) := native_bishop_CR_four_slot_opNorm _ _ _ _ _
    _≤M*(G*G*G*G) := mul_le_mul hM (mul_le_mul
      (mul_le_mul (mul_le_mul hu hv (norm_nonneg _) hG) hw (norm_nonneg _) (mul_nonneg hG hG))
      hy (norm_nonneg _) (mul_nonneg (mul_nonneg hG hG) hG)) (by positivity) ((norm_nonneg _).trans hM)
    _=_ := by ring

#print axioms native_bishop_CR_two_slot_opNorm
#print axioms native_bishop_CR_three_slot_opNorm
#print axioms native_bishop_CR_four_slot_opNorm
#print axioms native_bishop_CR_nested_operator_derivatives_continuousAt
end CannasHarness.Smooth.Ch11HoferNativeBubble
