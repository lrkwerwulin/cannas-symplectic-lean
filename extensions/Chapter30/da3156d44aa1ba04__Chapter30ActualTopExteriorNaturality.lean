import CannasHarness.Chapter30ActualLiouvilleTopWedge

/-! The literal normalized top wedge commutes with pullback and
picks up the SIGNED linear determinant, not its absolute value. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
noncomputable section
open Function Set Module
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30ActualTopWedge

variable {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
local notation "Slots" => (Fin n×Bool)
local notation "Index" => (Fin (2*n))

def actualNormalizedTopExterior
    (order : Slots ≃ Index) (a : V [⋀^Fin 2]→ₗ[ℝ]ℝ) : V [⋀^Index]→ₗ[ℝ]ℝ :=
  (actualNormalizedPairedTopWedge (actualAlternatingTwoBilin a)).domDomCongr order

theorem actual_normalized_top_exterior_pullback
    (order : Slots ≃ Index) (a : W [⋀^Fin 2]→ₗ[ℝ]ℝ) (L : V→ₗ[ℝ]W) :
    actualNormalizedTopExterior order (a.compLinearMap L) =
      (actualNormalizedTopExterior order a).compLinearMap L := by
  ext v
  change actualNormalizedPairedTopWedge (actualAlternatingTwoBilin (a.compLinearMap L)) (v ∘ order) =
    actualNormalizedPairedTopWedge (actualAlternatingTwoBilin a) ((L ∘ v) ∘ order)
  rw [actual_normalized_paired_top_wedge_sum,actual_normalized_paired_top_wedge_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [actual_alternating_two_bilin_apply,AlternatingMap.compLinearMap_apply,Function.comp_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem actual_normalized_top_exterior_signed_linear_determinant
    (order : Slots ≃ Index) (a : V [⋀^Fin 2]→ₗ[ℝ]ℝ) (L : V→ₗ[ℝ]V) (b : Basis Index ℝ V) :
    actualNormalizedTopExterior order (a.compLinearMap L) b =
      LinearMap.det L * actualNormalizedTopExterior order a b := by
  rw [actual_normalized_top_exterior_pullback]
  let Ω := actualNormalizedTopExterior order a
  change Ω (L ∘ b)=LinearMap.det L * Ω b
  calc
    Ω (L ∘ b)=Ω b * b.det (L ∘ b) :=
      DFunLike.congr_fun (Ω.eq_smul_basis_det b) _
    _ = LinearMap.det L * Ω b := by
      rw [b.det_comp L b,b.det_self,mul_one,mul_comm]

#print axioms actual_normalized_top_exterior_pullback
#print axioms actual_normalized_top_exterior_signed_linear_determinant
end CannasHarness.Smooth.Ch30ActualTopWedge
