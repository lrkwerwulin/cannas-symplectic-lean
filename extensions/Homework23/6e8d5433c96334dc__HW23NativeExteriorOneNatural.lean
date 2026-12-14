import CannasHarness.HW23ExteriorOneMapInCharts

/-! Naturality of the actual smooth one-form derivative in the
original cotangent exterior fibres. Uses genuine manifold
derivatives of the map, with no supplied exterior comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open ExteriorAlgebra Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def pullNativeExterior (f : M → M) (p : M) :
    EA (Module.Dual ℝ (TangentSpace IM (f p))) →ₐ[ℝ] EA (Module.Dual ℝ (TangentSpace IM p)) :=
  ExteriorAlgebra.map (mfderiv IM IM f p).toLinearMap.dualMap

theorem dOneNativeAt_natural (f : M → M) (hf : ContMDiff IM IM 2 f)
    (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ)
    (hw : ContMDiff (IM).tangent IR ∞ (fun u : TangentBundle IM M => w u.1 u.2)) (p : M) :
    dOneNativeAt M (pullNativeCovector M f w) p =
      pullNativeExterior M f p (dOneNativeAt M w (f p)) := by
  let x := p
  let y := f p
  let a := extChartAt IM x
  let b := extChartAt IM y
  let g : E → E := actualMapInCharts M f x y
  have hx : p ∈ a.source := mem_extChartAt_source p
  have hy : f p ∈ b.source := mem_extChartAt_source (f p)
  have geq : g (a p) = b (f p) := by
    change b (f (a.symm (a p))) = _
    rw [a.left_inv hx]
  have hD : ContDiffAt ℝ 2 g (a p) := actualMapInCharts_contDiffAt M f hf x y (a.map_source hx) (by
    change f (a.symm (a p)) ∈ b.source
    rw [a.left_inv hx]; exact hy)
  have hg := chartCovector_pullNative_germ M f hf w x y p hx hy
  have hW : DifferentiableAt ℝ (chartCovector M y w) (g (a p)) := by
    rw [geq]
    exact chartCovector_differentiableAt M w hw y (b.map_source hy)
  let A : TangentSpace IM p →ₗ[ℝ] E := chartOutLinear M x p
  let B : E →ₗ[ℝ] E := (fderiv ℝ g (a p)).toLinearMap
  let C : TangentSpace IM (f p) →ₗ[ℝ] E := chartOutLinear M y (f p)
  let L : TangentSpace IM p →ₗ[ℝ] TangentSpace IM (f p) := (mfderiv IM IM f p).toLinearMap
  let s := localOneD modelFrame modelCoframe (chartCovector M y w) (b (f p))
  have h : B.comp A = C.comp L :=
    congrArg (fun G : E →L[ℝ] E => G.toLinearMap) (actualMapInCharts_chain M f hf x y p hx hy)
  have he : ExteriorAlgebra.map A.dualMap (ExteriorAlgebra.map B.dualMap s) =
      ExteriorAlgebra.map L.dualMap (ExteriorAlgebra.map C.dualMap s) := by
    change (ExteriorAlgebra.map A.dualMap |>.comp (ExteriorAlgebra.map B.dualMap)) s =
      (ExteriorAlgebra.map L.dualMap |>.comp (ExteriorAlgebra.map C.dualMap)) s
    simp only [ExteriorAlgebra.map_comp_map,LinearMap.dualMap_comp_dualMap,h]
  unfold dOneNativeAt dOneAtChart pullNativeExterior
  change ExteriorAlgebra.map A.dualMap
      (localOneD modelFrame modelCoframe (chartCovector M x (pullNativeCovector M f w)) (a p)) =
    ExteriorAlgebra.map L.dualMap (ExteriorAlgebra.map C.dualMap s)
  rw [localOneD_congr_germ modelFrame modelCoframe hg,
    localOneD_natural modelFrame modelCoframe modelCoframe_resolution
      modelFrame modelCoframe modelCoframe_resolution g (chartCovector M y w) (a p) hD hW,geq]
  exact he

#print axioms dOneNativeAt_natural

end CannasHarness.HW23
