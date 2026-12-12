import CannasHarness.Chapter11HoferNativeRealLpTwoIntegralInner
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Real Riesz via a nonzero vector perpendicular to the closed
kernel. We use the stock real Hilbert projection API and the local
literal Lp integral inner product, not Mathlib L2Space or Dual. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14800000
set_option synthInstance.maxHeartbeats 770000
noncomputable section
open Set MeasureTheory Filter Function
open scoped ENNReal InnerProductSpace
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel

theorem native_hofer_real_Riesz_from_closed_kernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : E→L[ℝ]ℝ) : ∃ g : E,‖g‖=‖L‖∧∀ x,L x=⟪x,g⟫_ℝ := by
  by_cases hL : L=0
  · subst L
    exact ⟨0,by simp,fun x=>by simp⟩
  let K := L.ker
  have hK : IsClosed (K : Set E) := L.isClosed_ker
  letI : CompleteSpace K := hK.isComplete.completeSpace_coe
  have hKtop : K≠⊤ := by
    intro hk
    apply hL
    ext x
    have hx : x∈K := hk.symm ▸ Submodule.mem_top
    exact LinearMap.mem_ker.mp hx
  have hortho : Kᗮ≠⊥ := fun h=>hKtop (K.orthogonal_eq_bot_iff.mp h)
  obtain ⟨z,hz,hz₀⟩ := (Submodule.ne_bot_iff Kᗮ).mp hortho
  have hN : ‖z‖^2≠0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz₀)
  let c := L z/‖z‖^2
  let g := c • z
  have hVal (x : E) : L x=⟪x,g⟫_ℝ := by
    have hx : L z • x-L x • z∈K := by
      change L (L z • x-L x • z)=0
      rw [map_sub,map_smul,map_smul]
      simp only [smul_eq_mul]
      ring
    have hOr : ⟪L z • x-L x • z,z⟫_ℝ=0 := (K.mem_orthogonal z).mp hz _ hx
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hOr
    have hSc := sub_eq_zero.mp hOr
    change L x=⟪x,c • z⟫_ℝ
    rw [real_inner_smul_right]
    calc
      L x=(L x*‖z‖^2)/‖z‖^2 := by field_simp [hN]
      _=(L z*⟪x,z⟫_ℝ)/‖z‖^2 := by rw [hSc]
      _=c*⟪x,z⟫_ℝ := by dsimp [c]; ring
  have hLle : ‖L‖≤‖g‖ := L.opNorm_le_bound (norm_nonneg g) (fun x=>by
    rw [hVal]
    rw [mul_comm]
    exact norm_inner_le_norm x g)
  have hgle : ‖g‖≤‖L‖ := by
    by_cases h : g=0
    · rw [h,norm_zero]
      exact norm_nonneg L
    · have hh := L.le_opNorm g
      rw [hVal g,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg ‖g‖),pow_two] at hh
      exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr h)
  exact ⟨g,le_antisymm hgle hLle,hVal⟩

theorem native_hofer_real_Lp_two_literal_Riesz
    (μ : Measure P) (L : NativeHoferCRRealLpTwo μ→L[ℝ]ℝ) :
    ∃ g : NativeHoferCRRealLpTwo μ,‖g‖=‖L‖∧
      ∀ x,L x=(∫ z,x z*g z ∂μ) := by
  letI := nativeHoferRealLpTwoInnerProductSpace μ
  exact native_hofer_real_Riesz_from_closed_kernel L
#print axioms native_hofer_real_Riesz_from_closed_kernel
#print axioms native_hofer_real_Lp_two_literal_Riesz
end CannasHarness.Smooth.Ch11HoferNativeBoundary
