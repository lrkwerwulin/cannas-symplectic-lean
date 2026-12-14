import CannasHarness.HW20ActualRowGrassmannIntrinsicJCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Genuine C∞ chart coefficients for the same intrinsic J, in every
actual canonical column chart and in every original real atlas chart.
Smoothness in the old atlas uses the actual mixed chart and inverse,
not a different chartwise field or a compatibility assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

noncomputable section
open Set Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJSmooth

open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJ
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJCoordinates

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "V" => ActualRowGraphColumnModel ι κ
local notation "IW" => (𝓘(ℝ,W))
local instance quotientCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

theorem actualRowIntrinsicJColumnCoefficient_smooth (s : ActualRowColumnAtlasSpec ι κ) :
    ContDiffOn ℝ ∞ (actualRowIntrinsicJColumnCoefficient s) (actualRowColumnGraphChart s).target :=
  contDiffOn_const.congr (fun x hx ↦ actualRowIntrinsicJColumnCoefficient_eq s x hx)

/-- Smoothness of the exact old chart coefficient on every complete
open overlap with an actual canonical column window. -/
theorem actualRowIntrinsicJOldCoefficient_mixed_smooth (B : OpenPartialHomeomorph Q W)
    (hB : B ∈ maximalAtlas IW ∞ Q) (s : ActualRowColumnAtlasSpec ι κ) :
    ContDiffOn ℝ ∞ (actualRowIntrinsicJOldCoefficient B) (actualRowIntrinsicJMixedChange B s).source := by
  let T := actualRowIntrinsicJMixedChange B s
  have hT := actualRowIntrinsicJMixedChange_smooth B hB s
  have hInv := actualRowIntrinsicJMixedChange_inverse_smooth B hB s
  have hForward : ContDiffOn ℝ ∞ (fderiv ℝ (T : W → V)) T.source :=
    hT.fderiv_of_isOpen T.open_source (by simp)
  have hBackward : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ (T.symm : V → W) (T x)) T.source :=
    (hInv.fderiv_of_isOpen T.open_target (by simp)).comp hT (fun _ hx ↦ T.map_source hx)
  have hJ : ContDiffOn ℝ ∞ (fun _ : W ↦ actualColumnMultiplyI ι κ) T.source := contDiffOn_const
  exact (hBackward.clm_comp (hJ.clm_comp hForward)).congr
    (fun x hx ↦ actualRowIntrinsicJOldCoefficient_mixed_eq B hB s x hx)

/-- Genuine section smoothness in old manifold coordinates:
every actual original real chart's complete target has smooth J
coefficients, since all such points belong to actual mixed overlaps. -/
theorem actualRowIntrinsicJOldCoefficient_smooth (B : OpenPartialHomeomorph Q W)
    (hB : B ∈ maximalAtlas IW ∞ Q) :
    ContDiffOn ℝ ∞ (actualRowIntrinsicJOldCoefficient B) B.target := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨s,hs⟩ := actualRowColumnGraphChart_covers (B.symm x)
  let T := actualRowIntrinsicJMixedChange B s
  have hxT : x ∈ T.source := ⟨hx,hs⟩
  refine ⟨T.source,T.open_source,hxT,?_⟩
  exact (actualRowIntrinsicJOldCoefficient_mixed_smooth B hB s).mono fun _ hy ↦ hy.2

theorem actualRowIntrinsicJOldAtlas_smooth (B : OpenPartialHomeomorph Q W)
    (hB : B ∈ atlas W Q) :
    ContDiffOn ℝ ∞ (actualRowIntrinsicJOldCoefficient B) B.target := by
  letI := actualRowOrbit_isManifold ι κ
  exact actualRowIntrinsicJOldCoefficient_smooth B (subset_maximalAtlas hB)

#print axioms actualRowIntrinsicJColumnCoefficient_smooth
#print axioms actualRowIntrinsicJOldCoefficient_mixed_smooth
#print axioms actualRowIntrinsicJOldCoefficient_smooth
#print axioms actualRowIntrinsicJOldAtlas_smooth
end CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJSmooth
