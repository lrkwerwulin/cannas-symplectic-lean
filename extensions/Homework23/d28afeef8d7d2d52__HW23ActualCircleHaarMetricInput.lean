import CannasHarness.Chapter27ActualHW21MovingHaarMetric
import CannasHarness.HW23CircleOrbitInsertion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! The rank-one instance of the verified whole-torus Haar metric,
on the same stock circle action and actual tangent bundle as HW23.
No new averaged metric construction or fiber measure is introduced. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 60000
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle
namespace CannasHarness.HW23
open Smooth Smooth.Ch27HW21InvariantMetric
open Smooth.Ch06RiemannianCoordinates
open Chapter29StandardCircleProductManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IT" => 𝓘(ℝ,CircleProductModel PUnit)
local instance oneCircleFamilyCharts :
    ChartedSpace (CircleProductModel PUnit) (PUnit → Circle) :=
  standardCircleProductChartedSpace PUnit

omit [FiniteDimensional ℝ E] [IsManifold IM ∞ M] [T2Space M] in
def hw23RankOneStockAction
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    SmoothAction (CircleProductModel PUnit) (PUnit → Circle) E M where
  action g p := g PUnit.unit • p
  one p := one_smul Circle p
  mul g k p := mul_smul (g PUnit.unit) (k PUnit.unit) p
  smooth := h.comp ((standardCircleProduct_eval_contMDiff PUnit PUnit.unit).comp
    contMDiff_fst |>.prodMk contMDiff_snd)

omit [FiniteDimensional ℝ E] [IsManifold IM ∞ M] [T2Space M] in
theorem hw23RankOneStockAction_apply
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (z : Circle) (p : M) :
    (hw23RankOneStockAction h).action (fun _ => z) p = z • p := rfl

omit [FiniteDimensional ℝ E] [IsManifold IM ∞ M] [T2Space M] in
theorem hw23StockCircle_time_smooth
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    ContMDiff ((IR).prod IM) IM ∞ (circleTime M) :=
  h.comp ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)

omit [FiniteDimensional ℝ E] [IsManifold IM ∞ M] [T2Space M] in
theorem hw23StockCircle_element_smooth
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (z : Circle) :
    ContMDiff IM IM ∞ (fun p : M => z • p) :=
  h.comp ((contMDiff_const (c := z)).prodMk contMDiff_id)

def hw23CircleHaarMetric
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) : SmoothRiemannianMetric E M :=
  hw21HaarMetric (hw23RankOneStockAction h) G

theorem hw23CircleHaarMetric_invariant
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (z : Circle) (p : M) (u v : E) :
    ((hw23CircleHaarMetric h G).metric (z • p)).bilinear
        (mfderiv IM IM (fun a : M => z • a) p u)
        (mfderiv IM IM (fun a : M => z • a) p v) =
      ((hw23CircleHaarMetric h G).metric p).bilinear u v :=
  hw21HaarMetric_invariant (hw23RankOneStockAction h) G (fun _ => z) p u v

#print axioms hw23RankOneStockAction_apply
#print axioms hw23StockCircle_time_smooth
#print axioms hw23StockCircle_element_smooth
#print axioms hw23CircleHaarMetric_invariant

end CannasHarness.HW23
