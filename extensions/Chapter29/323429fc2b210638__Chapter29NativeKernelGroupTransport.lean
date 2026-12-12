import CannasHarness.Chapter29StandardCircleProductManifold
import CannasHarness.Chapter29NativeHomeomorphicAtlas
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Actual native Lie structure on an unchanged topological group,
transported by a PROVED continuous group isomorphism to the stock
Circle product. Joint multiplication and inverse are derived, not
supplied. Original wrappers must supply their CONSTRUCTED coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29NativeKernelGroupTransport
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29NativeHomeomorphicAtlas
variable {N : Type*} [Group N] [TopologicalSpace N]
  (C : Type*) [Fintype C] (F : N≃ₜ*(C→Circle))

/-- Source topology remains the ORIGINAL instance. Only its atlas is
constructed from the actual standard torus coordinate homeomorphism. -/
@[reducible]
def nativeKernelGroupChartedSpace : ChartedSpace (CircleProductModel C) N :=
  letI := standardCircleProductChartedSpace C
  nativeHomeomorphicChartedSpace (H := CircleProductModel C) F.toHomeomorph

theorem nativeKernelGroupIsManifold :
    letI := nativeKernelGroupChartedSpace C F
    IsManifold 𝓘(ℝ,CircleProductModel C) ∞ N := by
  letI := standardCircleProductChartedSpace C
  letI := standardCircleProductIsManifold C
  exact nativeHomeomorphicIsManifold (H := CircleProductModel C) F.toHomeomorph

/-- Actual coordinate diffeomorphism for the actual inherited topology
and the constructed native atlas; both directions proved previously. -/
def nativeKernelGroupDiffeomorph :
    letI := standardCircleProductChartedSpace C
    letI := nativeKernelGroupChartedSpace C F
    N≃ₘ⟮𝓘(ℝ,CircleProductModel C),𝓘(ℝ,CircleProductModel C)⟯(C→Circle) := by
  letI := standardCircleProductChartedSpace C
  letI := nativeKernelGroupChartedSpace C F
  exact nativeHomeomorphicDiffeomorph (H := CircleProductModel C) F.toHomeomorph

/-- TRUE jointly native smooth multiplication on the ORIGINAL group
carrier, and smooth inversion: an actual LieGroup instance. -/
theorem nativeKernelGroupLieGroup :
    letI := nativeKernelGroupChartedSpace C F
    LieGroup 𝓘(ℝ,CircleProductModel C) ∞ N := by
  letI := standardCircleProductChartedSpace C
  letI := standardCircleProductLieGroup C
  letI := nativeKernelGroupChartedSpace C F
  let e := nativeKernelGroupDiffeomorph C F
  exact { nativeKernelGroupIsManifold C F with
    contMDiff_mul := by
      have h := e.symm.contMDiff.comp
        ((e.contMDiff.comp contMDiff_fst).mul (e.contMDiff.comp contMDiff_snd))
      change ContMDiff (𝓘(ℝ,CircleProductModel C).prod 𝓘(ℝ,CircleProductModel C))
        𝓘(ℝ,CircleProductModel C) ∞ (fun p : N×N↦F.symm (F p.1*F p.2)) at h
      have he : (fun p : N×N↦F.symm (F p.1*F p.2))=(fun p : N×N↦p.1*p.2) := by
        funext p
        apply F.injective
        exact (F.apply_symm_apply (F p.1*F p.2)).trans (F.map_mul p.1 p.2).symm
      rw [he] at h
      exact h
    contMDiff_inv := by
      have h := e.symm.contMDiff.comp e.contMDiff.inv
      change ContMDiff 𝓘(ℝ,CircleProductModel C) 𝓘(ℝ,CircleProductModel C) ∞
        (fun p : N↦F.symm ((F p)⁻¹)) at h
      simpa only [← map_inv,F.symm_apply_apply] using h }

end CannasHarness.Chapter29NativeKernelGroupTransport
