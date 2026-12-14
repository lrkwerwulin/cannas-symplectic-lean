import CannasHarness.HW23ActualFreeOrbitHaarConnection
import CannasHarness.HW23CircleCartanMixedNative

/-! The already constructed Haar metric connection as a literal smooth
one-form in the original Cartan cotangent exterior algebra. Its actual
radian contraction is the unit of that same algebra. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 24000
noncomputable section
open Set Topology Manifold ExteriorAlgebra Bundle
open scoped ContDiff Manifold
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Forms" => invariantForms IM M
local notation "Pure" => formDegree IM M Forms

def hw23ActualHaarNativeOne
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    Pure 1 := by
  let w (p : M) : Module.Dual ℝ (TangentSpace IM p) :=
    hw23NormalizedMetricCovector (hw23CircleHaarMetric act G) p
  let s : Sections IM M := fun p => ι ℝ (w p)
  have hs : ContMDiff (IM).tangent IR ∞ (fun t : TangentBundle IM M => w t.1 t.2) :=
    hw23ActualFreeHaarConnection_smooth act G (fun g p => free p g)
  refine ⟨⟨s,?_,?_⟩,?_⟩
  · intro p
    exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨w,univ,Filter.univ_mem,hs.contMDiffOn,rfl⟩))
  · intro g p
    let L := (mfderiv IM IM (fun q : M => g • q) p).toLinearMap
    have he : L.dualMap (w (g • p)) = w p := by
      ext v
      exact hw23NormalizedHaarCovector_invariant act G g p v
    change ExteriorAlgebra.map L.dualMap (ι ℝ (w (g • p))) = ι ℝ (w p)
    rw [ExteriorAlgebra.map_apply_ι,he]
  · intro p
    change ι ℝ (w p) ∈ ⋀[ℝ]^1 (Module.Dual ℝ (TangentSpace IM p))
    unfold exteriorPower
    rw [pow_one]
    exact ⟨w p,rfl⟩

theorem hw23ActualHaarNativeOne_apply
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (p : M) :
    (hw23ActualHaarNativeOne act G free).val.val p =
      ι ℝ (hw23NormalizedMetricCovector (hw23CircleHaarMetric act G) p) := rfl

theorem hw23ActualHaarNativeOne_invariant
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (g : Circle) (p : M) :
    rotationPull IM M g p ((hw23ActualHaarNativeOne act G free).val.val (g • p)) =
      (hw23ActualHaarNativeOne act G free).val.val p :=
  (hw23ActualHaarNativeOne act G free).val.property.2 g p

theorem hw23ActualHaarNativeOne_insert
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    actualCartanContraction M (hw23StockCircle_time_smooth act)
      (hw23ActualHaarNativeOne act G free).val = 1 := by
  apply Subtype.ext
  funext p
  let w : Module.Dual ℝ (TangentSpace IM p) := hw23NormalizedMetricCovector (hw23CircleHaarMetric act G) p
  change fibreInsert (evaluateTangent IM M (circleOrbitField IM M p)) (ι ℝ w) = 1
  rw [fibreInsert_gen]
  change algebraMap ℝ _ (w (circleOrbitField IM M p)) = 1
  have hw : w (circleOrbitField IM M p) = 1 :=
    hw23ActualFreeHaarConnection_normalized act G (fun g p => free p g) p
  rw [hw,map_one]

#print axioms hw23ActualHaarNativeOne_apply
#print axioms hw23ActualHaarNativeOne_invariant
#print axioms hw23ActualHaarNativeOne_insert

end CannasHarness.HW23
