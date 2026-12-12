import CannasHarness.Chapter11HoferNativeCRLocalDistributionPlateau
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Actual scalar C¹ tests, their genuine real Lp(2) image, and an
exact norm computation from the basic eLpNorm definition. No
new Hilbert structure on Lp or representation theorem is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13900000
set_option synthInstance.maxHeartbeats 690000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel

abbrev NativeHoferCRRealLpTwo (μ : Measure P) := Lp ℝ (2:ℝ≥0∞) μ

theorem native_hofer_real_Lp_two_norm_toLp
    (μ : Measure P) (u : P→ℝ) (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖=Real.sqrt (∫ z,u z^2 ∂μ) := by
  have hExp : (2:ℝ≥0∞).toReal=2 := by norm_num
  have hP : AEStronglyMeasurable (fun z=>u z^2) μ := by
    have hSq : (fun z=>u z^2)=u*u := by funext z; simp only [pow_two,Pi.mul_apply]
    rw [hSq]
    exact hu.aestronglyMeasurable.mul hu.aestronglyMeasurable
  have hInt : (∫⁻ z,‖u z‖ₑ^(2:ℝ) ∂μ).toReal=∫ z,u z^2 ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _=>sq_nonneg _)) hP]
    congr 1
    refine lintegral_congr fun z=>?_
    rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (show (0:ℝ)≤2 by norm_num),
      Real.rpow_two,Real.norm_eq_abs,sq_abs]
  rw [Lp.norm_def,eLpNorm_congr_ae hu.coeFn_toLp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (p:=(2:ℝ≥0∞)) (by norm_num) (by simp),
    hExp,←ENNReal.toReal_rpow,hInt,Real.sqrt_eq_rpow]

/-- The literal scalar C¹ functions with topological support in S. -/
def nativeHoferCRLocalScalarTests (S : Set P) : Submodule ℝ (P→ℝ) where
  carrier := {φ | ContDiff ℝ 1 φ ∧ tsupport φ⊆S}
  zero_mem' := by
    change ContDiff ℝ 1 (0:P→ℝ) ∧ tsupport (0:P→ℝ)⊆S
    exact ⟨contDiff_const,by simp⟩
  add_mem' := by
    intro φ ψ hφ hψ
    change ContDiff ℝ 1 φ ∧ tsupport φ⊆S at hφ
    change ContDiff ℝ 1 ψ ∧ tsupport ψ⊆S at hψ
    change ContDiff ℝ 1 (φ+ψ) ∧ tsupport (φ+ψ)⊆S
    exact ⟨hφ.1.add hψ.1,(tsupport_add φ ψ).trans (union_subset hφ.2 hψ.2)⟩
  smul_mem' := by
    intro c φ hφ
    change ContDiff ℝ 1 φ ∧ tsupport φ⊆S at hφ
    change ContDiff ℝ 1 (c • φ) ∧ tsupport (c • φ)⊆S
    exact ⟨hφ.1.const_smul c,(tsupport_smul_subset_right (fun _ : P=>c) φ).trans hφ.2⟩

theorem native_hofer_CR_local_test_memLp_two {S : Set P}
    (a b c d : ℝ) (hS : S⊆Ioo a b×ˢIoo c d)
    (φ : nativeHoferCRLocalScalarTests S) :
    MemLp (φ : P→ℝ) 2 (nativeHoferCRRectMeasure a b c d) := by
  let μ := nativeHoferCRRectMeasure a b c d
  letI : IsFiniteMeasureOnCompacts μ := by
    dsimp [μ,nativeHoferCRRectMeasure]
    infer_instance
  have hφ : ContDiff ℝ 1 (φ : P→ℝ) ∧ tsupport (φ : P→ℝ)⊆S := φ.property
  have hK := (native_hofer_CR_interior_test_support (φ : P→ℝ) a b c d (hφ.2.trans hS)).1
  exact hφ.1.continuous.memLp_of_hasCompactSupport hK

def nativeHoferCRLocalTestToRealLpTwo {S : Set P}
    (a b c d : ℝ) (hS : S⊆Ioo a b×ˢIoo c d) :
    nativeHoferCRLocalScalarTests S →ₗ[ℝ] NativeHoferCRRealLpTwo (nativeHoferCRRectMeasure a b c d) where
  toFun φ := (native_hofer_CR_local_test_memLp_two a b c d hS φ).toLp (φ : P→ℝ)
  map_add' φ ψ := MemLp.toLp_add (native_hofer_CR_local_test_memLp_two a b c d hS φ)
    (native_hofer_CR_local_test_memLp_two a b c d hS ψ)
  map_smul' k φ := MemLp.toLp_const_smul k (native_hofer_CR_local_test_memLp_two a b c d hS φ)

theorem native_hofer_CR_local_test_to_Lp_two_norm {S : Set P}
    (a b c d : ℝ) (hS : S⊆Ioo a b×ˢIoo c d) (φ : nativeHoferCRLocalScalarTests S) :
    ‖nativeHoferCRLocalTestToRealLpTwo a b c d hS φ‖=
      Real.sqrt (∫ z,(φ : P→ℝ) z^2 ∂nativeHoferCRRectMeasure a b c d) :=
  native_hofer_real_Lp_two_norm_toLp _ _ (native_hofer_CR_local_test_memLp_two a b c d hS φ)
#print axioms native_hofer_real_Lp_two_norm_toLp
#print axioms native_hofer_CR_local_test_to_Lp_two_norm
end CannasHarness.Smooth.Ch11HoferNativeBoundary
