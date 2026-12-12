import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Actual coordinate smoothness of a native smooth vector field

The coordinate field is formed with the genuine chart derivative and
native tangent section. Its C∞ regularity is derived from the actual
tangent map into the model-space tangent bundle, not assumed as a
separate LieFieldGeometry provider.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch18NativeCoordinateField

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IE" => 𝓘(ℝ, E)

def coordField (X : SmoothVectorField E M) (p : M) (y : E) : E :=
  mfderiv IE IE (chartAt E p) ((chartAt E p).symm y)
    (X.atPoint ((chartAt E p).symm y))

/-- Exact comparison with the native tangent map, including the
within-to-unrestricted derivative equality on the actual chart. -/
theorem coordField_eq_tangentMap (X : SmoothVectorField E M) (p : M)
    {y : E} (hy : y ∈ (chartAt E p).target) :
    coordField X p y =
      ((tangentBundleModelSpaceDiffeomorph IE (⊤ : ℕ∞))
        (tangentMapWithin IE IE (chartAt E p) (chartAt E p).source
          (⟨(chartAt E p).symm y, X.atPoint ((chartAt E p).symm y)⟩ :
            TangentBundle IE M))).2 := by
  let e := chartAt E p
  have hx : e.symm y ∈ e.source := e.map_target hy
  have he : MDifferentiableAt IE IE e (e.symm y) :=
    (mdifferentiable_chart (I := IE) p).mdifferentiableAt hx
  change mfderiv IE IE e (e.symm y) (X.atPoint (e.symm y)) =
    mfderivWithin IE IE e e.source (e.symm y) (X.atPoint (e.symm y))
  rw [mfderivWithin_eq_mfderiv (e.open_source.uniqueMDiffWithinAt hx) he]

/-- The true native coordinate field is jointly smooth throughout
every actual chart target, with no extra coordinate-field premise. -/
theorem coordField_contDiffOn (X : SmoothVectorField E M) (p : M) :
    ContDiffOn ℝ ∞ (coordField X p) (chartAt E p).target := by
  intro y hy
  let e := chartAt E p
  have hInv : ContMDiffOn IE IE ∞ e.symm e.target := contMDiffOn_chart_symm
  have hI : ContMDiffAt IE IE ∞ e.symm y :=
    (hInv y hy).contMDiffAt (e.open_target.mem_nhds hy)
  let S (u : E) : TangentBundle IE M := ⟨e.symm u, X.atPoint (e.symm u)⟩
  have hS : ContMDiffAt IE 𝓘(ℝ, E).tangent ∞ S y :=
    X.smooth.contMDiffAt.comp y hI
  have he : ContMDiffOn IE IE ∞ e e.source := contMDiffOn_chart
  have hT := he.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    e.open_source.uniqueMDiffOn
  have hsource : IsOpen ((TotalSpace.proj : TangentBundle IE M → M) ⁻¹' e.source) :=
    e.open_source.preimage (FiberBundle.continuous_proj E (TangentSpace IE (M := M)))
  have hTA : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (tangentMapWithin IE IE e e.source) (S y) :=
    (hT (S y) (e.map_target hy)).contMDiffAt (hsource.mem_nhds (e.map_target hy))
  have hQ := (tangentBundleModelSpaceDiffeomorph IE (⊤ : ℕ∞)).contMDiffAt.comp y
    (hTA.comp y hS)
  change ContMDiffAt (M' := ModelProd E E) IE (ModelWithCorners.prod IE IE) ∞
    (fun u : E => (show ModelProd E E from (e (e.symm u),
      mfderivWithin IE IE e e.source (e.symm u) (X.atPoint (e.symm u))))) y at hQ
  rw [← modelWithCornersSelf_prod] at hQ
  have hProj : ContDiff ℝ ∞ (ContinuousLinearMap.snd ℝ E E) :=
    (ContinuousLinearMap.snd ℝ E E).contDiff
  have hR := hProj.contDiffAt.contMDiffAt.comp y hQ
  apply hR.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds hy)] with u hu
    exact coordField_eq_tangentMap X p hu
  · exact coordField_eq_tangentMap X p hy

end CannasHarness.Smooth.Ch18NativeCoordinateField
