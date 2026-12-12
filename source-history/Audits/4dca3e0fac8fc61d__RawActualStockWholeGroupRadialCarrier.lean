import CannasHarness.Chapter28ActualStockRadialOpenTime

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set
open scoped Manifold ContDiff
namespace RawActualStockWholeGroupRadialCarrier
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockInvariantTransverseBalls
open CannasHarness.Chapter28ActualStockWholeGroupRadialCarrier
open CannasHarness.Chapter28ActualStockRadialOpenTime

def rotation : Circle→*(ℂ≃L[ℝ]ℂ) := ContinuousLinearEquiv.smulLeft
def oneCoord : ℂ≃L[ℝ](Unit→ℂ) := (ContinuousLinearEquiv.funUnique Unit ℝ ℂ).symm

def testQ : (ℝ × ℂ) ≃L[ℝ] (ℝ × (Unit → ℂ)) := actualMarkedTransverseNormReadout oneCoord

theorem raw_genuine_half_turn_on_transverse_unit_ball :
    ‖testQ (0,rotation (-(1:Circle)) (1/2:ℂ))‖=(1:ℝ)/2 ∧
      (0,rotation (-(1:Circle)) (1/2:ℂ))∈testQ ⁻¹' Metric.ball 0 1 := by
  let Q := testQ
  have hχ (g:Circle) (w:ℂ) (i:Unit) : oneCoord (rotation g w) i=(g:ℂ)*oneCoord w i := rfl
  have h := actualMarkedTransverseNorm_preserved (Y:=ℝ) rotation (fun g (_:Unit)↦g)
    oneCoord hχ (-(1:Circle)) (0,1/2)
  have h₁ : ‖Q (0,(1/2:ℂ))‖=(1:ℝ)/2 := by
    change max ‖(0:ℝ)‖ ‖oneCoord (1/2:ℂ)‖=(1:ℝ)/2
    have hNorm : ‖oneCoord (1/2:ℂ)‖=‖(1/2:ℂ)‖ := by
      apply le_antisymm
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _↦le_rfl
      · exact norm_le_pi_norm (oneCoord (1/2:ℂ)) ()
    rw [hNorm,norm_div,norm_one]
    norm_num
  have hs : ‖Q (0,rotation (-(1:Circle)) (1/2:ℂ))‖=(1:ℝ)/2 := h.trans h₁
  refine ⟨hs,?_⟩
  change Q (0,rotation (-(1:Circle)) (1/2:ℂ))∈Metric.ball 0 1
  rw [Metric.mem_ball,dist_zero_right,hs]
  norm_num

abbrev T := (Unit→Circle)
abbrev D := CircleProductModel Unit
abbrev X := T×(ℝ×ℝ)
abbrev V := D×(ℝ×ℝ)
local notation "Iₓ" => 𝓘(ℝ,V)
local instance rawStockAngularAtlas : ChartedSpace D T := standardCircleProductChartedSpace Unit
local instance rawStockMixedAtlas : ChartedSpace V X := prodChartedSpace D T (ℝ×ℝ) (ℝ×ℝ)

def rawOriginalIdentity : PartialDiffeomorph Iₓ Iₓ X X ∞ :=
  (Diffeomorph.refl Iₓ X ∞).toPartialDiffeomorph

theorem raw_true_nonzero_stock_radial_point :
    actualStockMarkedRadial rawOriginalIdentity (1/2) ((fun (_:Unit)↦ -(1:Circle)),6,-4)=
      ((fun (_:Unit)↦ -(1:Circle)),3,-2) := by
  change ((fun (_:Unit)↦ -(1:Circle)),(1/2:ℝ) • ((6:ℝ),(-4:ℝ)))=_
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> norm_num

#print axioms actualMarkedTransverseNorm_preserved
#print axioms exists_actualMarkedTransverseConvexBalls
#print axioms actualMarkedTransverseConvexBall_mem_iff
#print axioms exists_actualStockWholeGroupRadialCarrier
#print axioms actualStockMarkedRadial_jointlySmooth_openTime
#print axioms raw_genuine_half_turn_on_transverse_unit_ball
#print axioms raw_true_nonzero_stock_radial_point

end RawActualStockWholeGroupRadialCarrier
