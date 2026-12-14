import CannasHarness.Chapter30ActualToricAngularDualHaar

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Manifold MeasureTheory
open scoped Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ToricAngular.Raw
open Ch30ActualPhaseCoarea Ch30ActualPhaseHaar
open CannasHarness.Chapter29StandardCircleProductManifold

section RankTwo
local notation "K" => Fin 2
local notation "V" => (Fin 2→ℝ)
local notation "D" => CircleProductModel (Fin 2)
local notation "TD" => (D→L[ℝ]ℝ)
local instance rawRankTwoAngleAtlas : ChartedSpace D (K→Circle) := standardCircleProductChartedSpace K
variable [MeasurableSpace (CircleProductModel (Fin 2)→L[ℝ]ℝ)]
  [BorelSpace (CircleProductModel (Fin 2)→L[ℝ]ℝ)]

/-- The literal two angles are the actual derivative of coordinate
`Circle.exp` without a hidden lattice-period constant. -/
theorem raw_two_native_angles_exact_original_marked_haar :
    Measure.map (fun q : TD=>fun i : Fin 2=>q
      ((mfderiv 𝓘(ℝ,V) 𝓘(ℝ,D) (fun (a : V) (j : Fin 2)=>Circle.exp (a j)) 0 :
          V→L[ℝ]D) (Pi.single i 1)))
      (actualCoareaContinuousDualBasis (actualStockMarkedPhaseBasis (I:=Fin 2))).addHaar =
      ENNReal.ofReal ((2*Real.pi)^2) • (MeasureTheory.volume : Measure V) := by
  have he : (fun (a : V) (j : Fin 2)=>Circle.exp (a j))=actualToricAngularExp (I:=Fin 2) := by
    funext a j
    exact (actual_toric_angular_exp_apply a j).symm
  rw [he]
  have hf : (fun q : TD=>fun i : Fin 2=>q (actualToricAngularDirection i))=
      (actualToricAngularDualCoordinates (I:=Fin 2) : TD→V) := by
    funext q i
    exact (actual_toric_angular_dual_coordinates_apply q i).symm
  change Measure.map (fun q : TD=>fun i : Fin 2=>q (actualToricAngularDirection i))
    (actualToricMarkedDualHaar (Fin 2)) = _
  rw [hf]
  simpa only [Fintype.card_fin,actualToricBookAngleScale] using
    (actual_toric_angular_dual_haar_to_volume (I:=Fin 2))
end RankTwo

section RankZero
variable [MeasurableSpace (CircleProductModel (Fin 0)→L[ℝ]ℝ)]
  [BorelSpace (CircleProductModel (Fin 0)→L[ℝ]ℝ)]

theorem raw_rank_zero_no_spurious_period_factor :
    Measure.map (actualToricAngularDualCoordinates (I:=Fin 0))
      (actualCoareaContinuousDualBasis (actualStockMarkedPhaseBasis (I:=Fin 0))).addHaar =
      (MeasureTheory.volume : Measure (Fin 0→ℝ)) := by
  simpa only [Fintype.card_fin,pow_zero,ENNReal.ofReal_one,one_smul] using
    (actual_toric_angular_dual_haar_to_volume (I:=Fin 0))
end RankZero

#print axioms raw_two_native_angles_exact_original_marked_haar
#print axioms raw_rank_zero_no_spurious_period_factor
end CannasHarness.Smooth.Ch30ToricAngular.Raw
