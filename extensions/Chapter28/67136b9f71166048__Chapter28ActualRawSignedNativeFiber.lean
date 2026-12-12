import CannasHarness.Chapter28ActualRawSignedFrameFlip
import CannasHarness.Chapter28ActualStockAxisGeometry
import Mathlib.Geometry.Manifold.LocalDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold ComplexConjugate
namespace CannasHarness.Chapter28ActualRawSignedNativeFiber
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualRawSignedFrameFlip

variable {I J Y:Type} [Fintype I] [Fintype J] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "W" => (I→ℂ)
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (Y×W)
local notation "V" => (D×F)
local notation "X" => (L×F)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iᶠ" => 𝓘(ℝ,F)
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace V X := prodChartedSpace D L F F

def actualRawSignedFiber (s:I→Bool) : F≃L[ℝ]F :=
  (ContinuousLinearEquiv.refl ℝ Y).prodCongr (actualRawSignedComplexFlip s)

/-- The coordinatewise sign choice is an actual ambient native
diffeomorphism with smooth inverse, not an operation only on the
tangent at the zero orbit. -/
def actualRawSignedFiberDiffeomorph (s:I→Bool) : Diffeomorph Iₓ Iₓ X X ∞ := by
  let f := actualRawSignedFiber (Y:=Y) s
  refine ⟨(Equiv.refl L).prodCongr f.toEquiv,?_,?_⟩
  · rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk (f.contDiff.contMDiff.comp contMDiff_snd)
  · rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk (f.symm.contDiff.contMDiff.comp contMDiff_snd)

theorem actualRawSignedFiberDiffeomorph_jet (s:I→Bool) (x:X) (v:V) :
    (mfderiv Iₓ Iₓ (actualRawSignedFiberDiffeomorph (Y:=Y) s:X→X) x:V→L[ℝ]V) v=
      (v.1,actualRawSignedFiber s v.2) := by
  let A := ContinuousLinearMap.fst ℝ D F
  let B := ContinuousLinearMap.snd ℝ D F
  let R := (actualRawSignedFiber (Y:=Y) s).toContinuousLinearMap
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
  exact congrArg (fun d:V→L[ℝ]V↦d v) h.mfderiv

omit [Fintype I] [Fintype J] in
theorem actualRawSignedFiber_rotation (s:I→Bool) (c:I→Circle) (x:F) :
    actualRawSignedFiber s (actualStockTransverseRotation Y c x)=
      actualStockTransverseRotation Y (actualRawSignedPhaseFlip s c) (actualRawSignedFiber s x) := by
  refine Prod.ext rfl (funext fun i↦?_)
  exact actualRawSignedComplexFlip_intertwines s c x.2 i

omit [Fintype I] [Fintype J] in
theorem actualRawSignedFiber_axis [DecidableEq I] (s:I→Bool) (i:I) (z:ℂ) :
    actualRawSignedFiber s (actualStockMomentAxisInclude (Y:=Y) i z)=
      actualStockMomentAxisInclude i (if s i then conj z else z) := by
  rw [actualStockMomentAxisInclude_pair,actualStockMomentAxisInclude_pair]
  exact Prod.ext rfl (actualRawSignedComplexFlip_axis s i z)

#print axioms actualRawSignedFiberDiffeomorph_jet
#print axioms actualRawSignedFiber_rotation
#print axioms actualRawSignedFiber_axis
end CannasHarness.Chapter28ActualRawSignedNativeFiber
