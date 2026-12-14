import CannasHarness.HW20ActualRowGrassmannIntrinsicJSmooth

/-! Independent literal audit of smoothness of the same native J
in original real charts, and its exact constant column coefficient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJSmoothRaw

open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJ
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJCoordinates
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJSmooth

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "V" => Matrix (ActualRowComplementIndex ι κ) ι ℂ
local notation "IW" => (𝓘(ℝ,W))
local notation "IV" => (𝓘(ℝ,V))
local instance quotientCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

theorem literal_old_chart_tangent_J_smooth (B : OpenPartialHomeomorph Q W)
    (hB : B ∈ atlas W Q) :
    ContDiffOn ℝ ∞ (fun x : W ↦
      let q := B.symm x
      let P : W →L[ℝ] W := mfderiv IW IW (B : Q → W) q
      let R : W →L[ℝ] W := mfderiv IW IW (B.symm : W → Q) x
      P.comp ((actualRowIntrinsicJ q).comp R)) B.target :=
  actualRowIntrinsicJOldAtlas_smooth B hB

theorem literal_column_chart_tangent_J_constant (s : ActualRowColumnAtlasSpec ι κ)
    (x : V) (hx : x ∈ (actualRowColumnGraphChart s).target) (u : V) :
    let C := actualRowColumnGraphChart s
    let q := C.symm x
    let D : W →L[ℝ] V := mfderiv IW IV (C : Q → V) q
    let E : V →L[ℝ] W := mfderiv IV IW (C.symm : V → Q) x
    D (actualRowIntrinsicJ q (E u)) = Complex.I • u :=
  congrArg (fun T : V →L[ℝ] V ↦ T u) (actualRowIntrinsicJColumnCoefficient_eq s x hx)

#print axioms literal_old_chart_tangent_J_smooth
#print axioms literal_column_chart_tangent_J_constant
end CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJSmoothRaw
