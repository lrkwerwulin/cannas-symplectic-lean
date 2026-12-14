import CannasHarness.HW23NativeChartOneExterior
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Receiver of the actual chart compatibility: the answer lives in the
true tangent-cotangent exterior algebra at the original manifold point.
No smoothness of the resulting two-form section is asserted here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open ExteriorAlgebra Set Filter Topology
open scoped BigOperators Manifold
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 2 M]
local notation "IM" => 𝓘(ℝ,E)

theorem actualCoordChange_chain (x y p : M)
    (hx : p ∈ (extChartAt IM x).source) (hy : p ∈ (extChartAt IM y).source) :
    (fderiv ℝ (actualCoordChange M x y) (extChartAt IM x p)).comp
      (mfderiv IM IM (extChartAt IM x) p) = mfderiv IM IM (extChartAt IM y) p := by
  let a := extChartAt IM x
  let b := extChartAt IM y
  let g : E → E := actualCoordChange M x y
  have hdiff : ContDiffAt ℝ 2 g (a p) :=
    actualCoordChange_contDiff M x y (actualCoordChange_source M x y p hx hy)
  have hA : MDifferentiableAt IM IM a p := mdifferentiableAt_extChartAt (by
    simpa [extChartAt_source] using hx)
  have hG : MDifferentiableAt IM IM g (a p) :=
    (mdifferentiableAt_iff_differentiableAt).2 (hdiff.differentiableAt (by simp))
  have h : (g ∘ a) =ᶠ[𝓝 p] b := by
    filter_upwards [extChartAt_source_mem_nhds' (I := IM) hx] with q hq
    exact actualCoordChange_at M x y q hq
  have hd := h.mfderiv_eq (I := IM) (I' := IM)
  rw [mfderiv_comp p hG hA,mfderiv_eq_fderiv] at hd
  exact hd

def chartOutLinear (x p : M) : TangentSpace IM p →ₗ[ℝ] E :=
  (show TangentSpace IM p →L[ℝ] E from mfderiv IM IM (extChartAt IM x) p).toLinearMap

def dOneAtChart {J : Type*} [Fintype J] (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (x p : M) (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ) :
    EA (Module.Dual ℝ (TangentSpace IM p)) :=
  ExteriorAlgebra.map (chartOutLinear M x p).dualMap
    (localOneD e ε (chartCovector M x w) (extChartAt IM x p))

omit [IsManifold IM 2 M] in
theorem dOneAtChart_degree {J : Type*} [Fintype J] (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (x p : M) (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ) :
    dOneAtChart M e ε x p w ∈ ⋀[ℝ]^2 (Module.Dual ℝ (TangentSpace IM p)) :=
  exteriorMap_homogeneous _ (localOneD_degree e ε _ _)

theorem dOneAtChart_independent {J K : Type*} [Fintype J] [Fintype K]
    (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (he : ∀ v : E, ∑ i, ε i v • e i = v)
    (f : K → E) (φ : K → E →L[ℝ] ℝ)
    (hf : ∀ v : E, ∑ i, φ i v • f i = v)
    (x y p : M)
    (hx : p ∈ (extChartAt IM x).source) (hy : p ∈ (extChartAt IM y).source)
    (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ)
    (hw : DifferentiableAt ℝ (chartCovector M y w) (extChartAt IM y p)) :
    dOneAtChart M e ε x p w = dOneAtChart M f φ y p w := by
  unfold dOneAtChart
  rw [actual_chart_localOneD_transition M e ε he f φ hf x y p hx hy w hw]
  let A : TangentSpace IM p →ₗ[ℝ] E := chartOutLinear M x p
  let B : E →ₗ[ℝ] E := (fderiv ℝ (actualCoordChange M x y) (extChartAt IM x p)).toLinearMap
  let C : TangentSpace IM p →ₗ[ℝ] E := chartOutLinear M y p
  let s := localOneD f φ (chartCovector M y w) (extChartAt IM y p)
  change ExteriorAlgebra.map A.dualMap (ExteriorAlgebra.map B.dualMap s) =
    ExteriorAlgebra.map C.dualMap s
  have eq : B.comp A = C :=
    congrArg (fun L : TangentSpace IM p →L[ℝ] E => L.toLinearMap)
      (actualCoordChange_chain M x y p hx hy)
  calc
    _ = (ExteriorAlgebra.map A.dualMap |>.comp (ExteriorAlgebra.map B.dualMap)) s := rfl
    _ = _ := by
      rw [ExteriorAlgebra.map_comp_map,LinearMap.dualMap_comp_dualMap,eq]


#print axioms actualCoordChange_chain
#print axioms dOneAtChart_degree
#print axioms dOneAtChart_independent

end CannasHarness.HW23
