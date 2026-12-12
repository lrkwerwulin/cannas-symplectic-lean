import CannasHarness.Chapter28ActualNativeMixedPatchFromComplex
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace RawActualNativeMixedModelPatch
open CannasHarness.Chapter28ActualNativeMixedPatchFromComplex
open CannasHarness.Chapter28ActualBookFiniteMixedPolar
open CannasHarness.Chapter28ActualNativePatchWindow
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold

local instance rawStockUnitChart : ChartedSpace (CircleProductModel Unit) (Unit→Circle) :=
  standardCircleProductChartedSpace Unit
abbrev RawC := (Unit⊕Unit)→ℂ
def rawWhole : Opens RawC := ⊤
def rawChart : Diffeomorph 𝓘(ℝ,RawC) 𝓘(ℝ,RawC) rawWhole rawWhole ∞ :=
  Diffeomorph.refl (I:=𝓘(ℝ,RawC)) (M:=rawWhole) (n:=∞)
def rawB (_ : Unit) : ℝ := 1
def rawMoment (z : RawC) (k : Unit⊕Unit) : ℝ := 1-Complex.normSq (z k)/2

/-- Genuine native chart based on a real ambient complex-coordinate
chart; a collapsed zero coordinate coexists with negative free height.
Both moment signs are audited through the ACTUAL pair of chart maps. -/
theorem raw_actual_mixed_patch_keeps_both_heights :
    ∃ x : actualComplexPatchMixedModel (I:=Unit) rawB rawWhole,
      rawMoment (actualMixedPatchToComplexManifold rawChart rawB x).val (Sum.inr ())=(-1:ℝ) ∧
      rawMoment (actualMixedPatchToComplexManifold rawChart rawB x).val (Sum.inl ())=(1:ℝ) ∧
      (actualMixedPatchToComplexManifold rawChart rawB).symm
        (actualMixedPatchToComplexManifold rawChart rawB x)=x := by
  let p : bookMixedPolarFreeDomain (I:=Unit) rawB :=
    ⟨(1,fun _↦ -1,0),by intro j;change (-1:ℝ)<1;norm_num⟩
  let e := bookMixedPolarDiffeomorph (I:=Unit) rawB
  have hp : (e p).val∈rawWhole := mem_univ _
  let x : actualComplexPatchMixedModel (I:=Unit) rawB rawWhole :=
    ⟨p.val,(actualPatchWindow_mem_iff e rawWhole p).mpr hp⟩
  refine ⟨x,?_,?_,(actualMixedPatchToComplexManifold rawChart rawB).symm_apply_apply x⟩
  · exact actualMixedPatch_free_moment rawChart rawB rawMoment (fun _ _↦rfl) x ()
  · have h := actualMixedPatch_active_moment rawChart rawB rawMoment (fun _↦1) (fun _ _↦rfl) x ()
    change _=1-Complex.normSq (0:ℂ)/2 at h
    simpa only [Complex.normSq_zero,zero_div,sub_zero] using h
end RawActualNativeMixedModelPatch

#print axioms CannasHarness.Chapter28ActualNativeMixedPatchFromComplex.actualComplexPatchMixedDomain
#print axioms CannasHarness.Chapter28ActualNativeMixedPatchFromComplex.actualComplexPatchMixedModel
#print axioms CannasHarness.Chapter28ActualNativeMixedPatchFromComplex.actualMixedPatchToComplexManifold
#print axioms CannasHarness.Chapter28ActualNativeMixedPatchFromComplex.actualMixedPatch_complex_readout
#print axioms CannasHarness.Chapter28ActualNativeMixedPatchFromComplex.actualMixedPatch_free_moment
#print axioms CannasHarness.Chapter28ActualNativeMixedPatchFromComplex.actualMixedPatch_active_moment
#print axioms RawActualNativeMixedModelPatch.raw_actual_mixed_patch_keeps_both_heights
