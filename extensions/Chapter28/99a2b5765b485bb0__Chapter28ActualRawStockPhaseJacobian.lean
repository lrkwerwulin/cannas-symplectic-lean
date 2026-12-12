import CannasHarness.Chapter28ActualRawSliceAxisWeights
import CannasHarness.Chapter28ActualStockAxisGeometry
import CannasHarness.Chapter29StandardCircleProductManifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualRawStockPhaseJacobian
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualRawSliceAxisWeights

variable {I J Y:Type} [Fintype I] [Fintype J] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "S" => (I→ℂ)
local notation "F" => (Y×S)
local notation "V" => (D×F)
local notation "X" => (L×F)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iᶠ" => 𝓘(ℝ,F)
local notation "Iₓ" => 𝓘(ℝ,V)
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace V X := prodChartedSpace D L F F

/-- Exact native phase rotation on the actual mixed product atlas.
The base/free angle and real cotangent factors are not changed. -/
def actualRawStockPhaseDiffeomorph (c:I→Circle) : Diffeomorph Iₓ Iₓ X X ∞ := by
  let r := actualStockTransverseRotation Y c
  refine {
    toEquiv := (Equiv.refl L).prodCongr r.toEquiv
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk (r.contDiff.contMDiff.comp contMDiff_snd)
  · rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk (r.symm.contDiff.contMDiff.comp contMDiff_snd)

theorem actualRawStockPhaseDiffeomorph_native_jet (c:I→Circle) (x:X) (u:V) :
    (mfderiv Iₓ Iₓ (actualRawStockPhaseDiffeomorph (Y:=Y) c:X→X) x:V→L[ℝ]V) u=
      (u.1,actualStockTransverseRotation Y c u.2) := by
  let A := ContinuousLinearMap.fst ℝ D F
  let B := ContinuousLinearMap.snd ℝ D F
  let R := (actualStockTransverseRotation Y c).toContinuousLinearMap
  have hA : HasMFDerivAt Iₓ Iᴸ (Prod.fst:X→L) x A := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_fst (I:=Iᴸ) (I':=Iᶠ) (x:=x)
  have hB : HasMFDerivAt Iₓ Iᶠ (Prod.snd:X→F) x B := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_snd (I:=Iᴸ) (I':=Iᶠ) (x:=x)
  have hR : HasMFDerivAt Iₓ Iᶠ (R ∘ (Prod.snd:X→F)) x (R.comp B) :=
    R.hasFDerivAt.hasMFDerivAt.comp x hB
  have h := hA.prodMk hR
  rw [←modelWithCornersSelf_prod] at h
  exact congrArg (fun a:V→L[ℝ]V↦a u) h.mfderiv

variable [DecidableEq I]

def actualRawStockHalfTurn (i:I) : I→Circle := fun j↦if j=i then -1 else 1

omit [Fintype I] [Fintype J] in
theorem actualRawStockHalfTurn_rotates
    (i:I) (x:F) :
    actualStockTransverseRotation Y (actualRawStockHalfTurn i) x=
      actualRawCenterSingleFlip i x := by
  refine Prod.ext rfl (funext fun j↦?_ )
  change (actualRawStockHalfTurn i j:ℂ)*x.2 j=(if j=i then -x.2 j else x.2 j)
  by_cases h:j=i
  · simp [actualRawStockHalfTurn,h]
  · simp [actualRawStockHalfTurn,h]

#print axioms actualRawStockPhaseDiffeomorph_native_jet
#print axioms actualRawStockHalfTurn_rotates
end CannasHarness.Chapter28ActualRawStockPhaseJacobian
