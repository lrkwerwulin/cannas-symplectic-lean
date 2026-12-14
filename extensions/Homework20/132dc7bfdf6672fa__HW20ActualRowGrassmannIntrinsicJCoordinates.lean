import CannasHarness.HW20ActualRowGrassmannIntrinsicJ
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Genuine native chart coefficients of the very same intrinsic
pointwise J, in both the original real atlas and the actual canonical
column charts. No new tangent field or carrier is introduced. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

noncomputable section
open Function Set Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJCoordinates

open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlasReal
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJ

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "V" => ActualRowGraphColumnModel ι κ
local notation "IW" => (𝓘(ℝ,W))
local notation "IV" => (𝓘(ℝ,V))
local instance quotientCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

/-- The existing J in a true column chart, conjugated by its actual
real tangent coordinate maps. -/
def actualRowIntrinsicJColumnCoefficient (s : ActualRowColumnAtlasSpec ι κ) :
    V → V →L[ℝ] V :=
  fun x ↦ let C := actualRowColumnGraphChart s
    let q := C.symm x
    (mfderiv IW IV (C : Q → V) q).comp
      ((actualRowIntrinsicJ q).comp (mfderiv IV IW (C.symm : V → Q) x))

theorem actualRowIntrinsicJColumnCoefficient_eq (s : ActualRowColumnAtlasSpec ι κ)
    (x : V) (hx : x ∈ (actualRowColumnGraphChart s).target) :
    actualRowIntrinsicJColumnCoefficient s x = actualColumnMultiplyI ι κ := by
  let C := actualRowColumnGraphChart s
  let q := C.symm x
  have hq : q ∈ C.source := C.map_target hx
  have hBack : C q = x := C.right_inv hx
  let D := actualColumnChartTangent s q
  let E := actualColumnChartInverseTangent s q
  have hE : mfderiv IV IW (C.symm : V → Q) x = E := by
    change mfderiv IV IW (C.symm : V → Q) x = mfderiv IV IW (C.symm : V → Q) (C q)
    rw [hBack]
  apply ContinuousLinearMap.ext
  intro u
  have h : D ((actualRowIntrinsicJ q) (E u)) = Complex.I • u := by
    rw [actualRowIntrinsicJ_eq_chart s hq]
    exact (actualColumnChartTangent_J s hq (E u)).trans
      (congrArg (fun z : V ↦ Complex.I • z) (actualColumnChartTangent_rightInv s hq u))
  rw [actualRowIntrinsicJColumnCoefficient]
  change (D.comp ((actualRowIntrinsicJ q).comp (mfderiv IV IW (C.symm : V → Q) x))) u = _
  rw [hE]
  exact h

/-- The existing J in a chart of the original real quotient atlas. -/
def actualRowIntrinsicJOldCoefficient (B : OpenPartialHomeomorph Q W) :
    W → W →L[ℝ] W :=
  fun x ↦ let q := B.symm x
    (mfderiv IW IW (B : Q → W) q).comp
      ((actualRowIntrinsicJ q).comp (mfderiv IW IW (B.symm : W → Q) x))

/-- Actual mixed transition, from an old real chart to a verified
canonical column chart, not a model map stipulated independently. -/
def actualRowIntrinsicJMixedChange (B : OpenPartialHomeomorph Q W)
    (s : ActualRowColumnAtlasSpec ι κ) : OpenPartialHomeomorph W V :=
  B.symm.trans (actualRowColumnGraphChart s)

theorem actualRowIntrinsicJMixedChange_smooth (B : OpenPartialHomeomorph Q W)
    (hB : B ∈ maximalAtlas IW ∞ Q) (s : ActualRowColumnAtlasSpec ι κ) :
    ContDiffOn ℝ ∞ (actualRowIntrinsicJMixedChange B s : W → V)
      (actualRowIntrinsicJMixedChange B s).source := by
  let C := actualRowColumnGraphChart s
  let T := actualRowIntrinsicJMixedChange B s
  have h₁ : ContMDiffOn IW IW ∞ B.symm T.source :=
    (contMDiffOn_symm_of_mem_maximalAtlas hB).mono fun _ h ↦ h.1
  have h₂ : ContMDiffOn IW IV ∞ C C.source := actualRowColumnGraphChart_smoothFromOld s
  exact (h₂.comp h₁ (fun _ h ↦ h.2)).contDiffOn

theorem actualRowIntrinsicJMixedChange_inverse_smooth (B : OpenPartialHomeomorph Q W)
    (hB : B ∈ maximalAtlas IW ∞ Q) (s : ActualRowColumnAtlasSpec ι κ) :
    ContDiffOn ℝ ∞ ((actualRowIntrinsicJMixedChange B s).symm : V → W)
      (actualRowIntrinsicJMixedChange B s).target := by
  let C := actualRowColumnGraphChart s
  let T := actualRowIntrinsicJMixedChange B s
  have h₁ : ContMDiffOn IV IW ∞ C.symm T.target :=
    (actualRowColumnGraphChart_inverse_smoothToOld s).mono fun _ h ↦ h.1
  have h₂ : ContMDiffOn IW IW ∞ B B.source := contMDiffOn_of_mem_maximalAtlas hB
  exact (h₂.comp h₁ (fun _ h ↦ h.2)).contDiffOn

/-- On the complete actual mixed overlap, the original real-chart
coefficient is the constant column operator conjugated by the two
genuine Euclidean transition derivatives at the matching points. -/
theorem actualRowIntrinsicJOldCoefficient_mixed_eq (B : OpenPartialHomeomorph Q W)
    (hB : B ∈ maximalAtlas IW ∞ Q) (s : ActualRowColumnAtlasSpec ι κ)
    (x : W) (hx : x ∈ (actualRowIntrinsicJMixedChange B s).source) :
    let T := actualRowIntrinsicJMixedChange B s
    actualRowIntrinsicJOldCoefficient B x =
      (fderiv ℝ (T.symm : V → W) (T x)).comp
        ((actualColumnMultiplyI ι κ).comp (fderiv ℝ (T : W → V) x)) := by
  letI := actualRowOrbit_isManifold ι κ
  let C := actualRowColumnGraphChart s
  let T := actualRowIntrinsicJMixedChange B s
  let q := B.symm x
  let y := T x
  have hxB : x ∈ B.target := hx.1
  have hqC : q ∈ C.source := hx.2
  have hyC : y ∈ C.target := C.map_source hqC
  have hCy : C.symm y = q := C.left_inv hqC
  let P : W →L[ℝ] W := mfderiv IW IW (B : Q → W) q
  let R : W →L[ℝ] W := mfderiv IW IW (B.symm : W → Q) x
  let D : W →L[ℝ] V := actualColumnChartTangent s q
  let E : V →L[ℝ] W := actualColumnChartInverseTangent s q
  have hBsymm : MDifferentiableAt IW IW (B.symm : W → Q) x :=
    (contMDiffAt_symm_of_mem_maximalAtlas hB hxB).mdifferentiableAt (by simp)
  have hC : MDifferentiableAt IW IV (C : Q → V) q :=
    ((actualRowColumnGraphChart_smoothFromOld s).contMDiffAt
      (C.open_source.mem_nhds hqC)).mdifferentiableAt (by simp)
  have hf : fderiv ℝ (T : W → V) x = D.comp R := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x hC hBsymm
  have hCinv : MDifferentiableAt IV IW (C.symm : V → Q) y :=
    ((actualRowColumnGraphChart_inverse_smoothToOld s).contMDiffAt
      (C.open_target.mem_nhds hyC)).mdifferentiableAt (by simp)
  have hBd : MDifferentiableAt IW IW (B : Q → W) (C.symm y) := by
    rw [hCy]
    exact (contMDiffAt_of_mem_maximalAtlas hB (B.map_target hxB)).mdifferentiableAt (by simp)
  have hg : fderiv ℝ (T.symm : V → W) y = P.comp E := by
    have hComp := mfderiv_comp y hBd hCinv
    rw [hCy] at hComp
    rw [← mfderiv_eq_fderiv]
    exact hComp
  change P.comp ((actualRowIntrinsicJ q).comp R) =
    (fderiv ℝ (T.symm : V → W) y).comp
      ((actualColumnMultiplyI ι κ).comp (fderiv ℝ (T : W → V) x))
  rw [hf,hg,actualRowIntrinsicJ_eq_chart s hqC]
  apply ContinuousLinearMap.ext
  intro u
  rfl

#print axioms actualRowIntrinsicJColumnCoefficient
#print axioms actualRowIntrinsicJColumnCoefficient_eq
#print axioms actualRowIntrinsicJOldCoefficient
#print axioms actualRowIntrinsicJMixedChange_smooth
#print axioms actualRowIntrinsicJMixedChange_inverse_smooth
#print axioms actualRowIntrinsicJOldCoefficient_mixed_eq
end CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJCoordinates
