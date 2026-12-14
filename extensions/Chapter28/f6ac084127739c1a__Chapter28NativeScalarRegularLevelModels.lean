import CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1950000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeScalarRegularLevelModels
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]

/-- Regularity here means surjectivity of the actual specified
height's native derivative at every point of this literal level. -/
def NativeScalarHeightRegularOnLevel (h : N → ℝ) (p : N) : Prop :=
  ∀ q : nativeScalarHeightLevel h p, Surjective (nativeScalarHeightJet (E:=E) h (q:N))

variable [FiniteDimensional ℝ E]

/-- Genuine rank-nullity at an actual regular native scalar jet.
The surjective range is the real line, of rank exactly one. -/
theorem nativeScalarHeightKernel_finrank_succ (h : N → ℝ) (q : N)
    (hq : Surjective (nativeScalarHeightJet (E:=E) h q)) :
    1 + Module.finrank ℝ (NativeScalarHeightKernel (E:=E) h q) = Module.finrank ℝ E := by
  let f := (nativeScalarHeightJet (E:=E) h q).toLinearMap
  have hR : f.range = ⊤ := LinearMap.range_eq_top.mpr hq
  have hD := LinearMap.finrank_range_add_finrank_ker f
  rw [hR,finrank_top,Module.finrank_self] at hD
  exact hD

theorem nativeScalarHeightLevel_kernel_finrank_eq (h : N → ℝ) (p : N)
    (hR : NativeScalarHeightRegularOnLevel (E:=E) h p) (q : nativeScalarHeightLevel h p) :
    Module.finrank ℝ (NativeScalarHeightKernel (E:=E) h (q:N)) =
      Module.finrank ℝ (NativeScalarHeightKernel (E:=E) h p) :=
  Nat.add_left_cancel ((nativeScalarHeightKernel_finrank_succ h q (hR q)).trans
    (nativeScalarHeightKernel_finrank_succ h p (hR ⟨p,rfl⟩)).symm)

/-- Move each actual center kernel to the actual kernel at the
specified original base point. No family of equivalences is supplied. -/
def nativeScalarHeightLevelKernelEquiv (h : N → ℝ) (p : N)
    (hR : NativeScalarHeightRegularOnLevel (E:=E) h p) (q : nativeScalarHeightLevel h p) :
    NativeScalarHeightKernel (E:=E) h (q:N) ≃L[ℝ] NativeScalarHeightKernel (E:=E) h p :=
  ContinuousLinearEquiv.ofFinrankEq (nativeScalarHeightLevel_kernel_finrank_eq h p hR q)

#print axioms NativeScalarHeightRegularOnLevel
#print axioms nativeScalarHeightKernel_finrank_succ
#print axioms nativeScalarHeightLevel_kernel_finrank_eq
#print axioms nativeScalarHeightLevelKernelEquiv
end CannasHarness.Chapter28NativeScalarRegularLevelModels
