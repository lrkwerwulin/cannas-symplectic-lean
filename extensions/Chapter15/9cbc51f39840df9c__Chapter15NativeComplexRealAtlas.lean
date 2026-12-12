import CannasHarness.CodexAIGCAlmostComplex
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-! Native scalar restriction for the SAME actual complex atlas.
This is an analytic bridge for original Proposition15.2, not an assumed
Cauchy–Riemann transition law or a replacement real smooth structure. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch15NativeComplexRealAtlas
variable {C X : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
  [TopologicalSpace X] [ChartedSpace C X]
local notation "IC" => 𝓘(ℂ,C)
local notation "IR" => 𝓘(ℝ,C)

/-- The underlying real manifold is derived from the genuine original
complex transition maps by actual scalar restriction of all derivatives. -/
theorem realIsManifold [IsManifold IC ∞ X] : IsManifold IR ∞ X := by
  apply isManifold_of_contDiffOn IR ∞ X
  intro e e' he he'
  have h := (HasGroupoid.compatible (G := contDiffGroupoid ∞ IC) he he').1
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,
    Function.id_comp,range_id,preimage_id,inter_univ] using h.restrict_scalars ℝ

/-- On a manifold with the same complex charts, the true complex
manifold derivative into the model restricts to the true real derivative. -/
theorem mfderiv_restrictScalars {f : X → C} {p : X}
    (hf : MDifferentiableAt IC IC f p) :
    mfderiv IR IR f p =
      (show C →L[ℂ] C from mfderiv IC IC f p).restrictScalars ℝ := by
  let A : C →L[ℂ] C := mfderiv IC IC f p
  have hF : HasFDerivAt (f ∘ (chartAt C p).symm) A (chartAt C p p) := by
    have h := hf.hasMFDerivAt.2
    simp only [writtenInExtChartAt,extChartAt_coe,extChartAt_coe_symm,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
      Function.comp_id,Function.id_comp,range_id,chartAt_self_eq] at h
    change HasFDerivWithinAt (𝕜 := ℂ) (f ∘ (chartAt C p).symm) A univ (chartAt C p p) at h
    exact hasFDerivWithinAt_univ.mp h
  have hR := hF.restrictScalars ℝ
  have hNative : HasMFDerivAt IR IR f p (A.restrictScalars ℝ) := by
    refine ⟨hf.continuousAt,?_⟩
    simp only [writtenInExtChartAt,extChartAt_coe,extChartAt_coe_symm,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
      Function.comp_id,Function.id_comp,range_id,chartAt_self_eq]
    change HasFDerivWithinAt (𝕜 := ℝ) (f ∘ (chartAt C p).symm) (A.restrictScalars ℝ) univ (chartAt C p p)
    exact hR.hasFDerivWithinAt
  exact hNative.mfderiv

/-- The actual real derivative of every genuine complex chart intertwines
i on all native tangent vectors, throughout that chart's real source. -/
theorem chart_mfderiv_commutes_I [IsManifold IC ∞ X] (p q : X)
    (hq : q ∈ (chartAt C p).source) (u : C) :
    (show C →L[ℝ] C from mfderiv IR IR (chartAt C p) q) (Complex.I • u) =
      Complex.I • (show C →L[ℝ] C from mfderiv IR IR (chartAt C p) q) u := by
  have h := mdifferentiableAt_atlas (I := IC) (chart_mem_atlas C p) hq
  rw [mfderiv_restrictScalars h]
  exact (show C →L[ℂ] C from mfderiv IC IC (chartAt C p) q).map_smul Complex.I u

#print axioms realIsManifold
#print axioms mfderiv_restrictScalars
#print axioms chart_mfderiv_commutes_I
end CannasHarness.Smooth.Ch15NativeComplexRealAtlas
