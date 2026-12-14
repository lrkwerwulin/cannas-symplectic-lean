import CannasHarness.HW23ActualBookMovingTangent
import CannasHarness.Chapter13SmoothMetricExhaustion

/-! On the actual complement of all fixed points, restrict the real
metric covector produced by the whole original circle's Haar action.
The book's manifold convention fixes metric existence; neither metric
nor freeness on the moving subset is an input. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 75000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth Smooth.Ch13SmoothMetricExhaustion
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,E)
local notation "X" => circleOrbitField IM M

omit [MulAction Circle M] in
def hw23ActualBookMovingMetricSeed : SmoothRiemannianMetric E M :=
  Classical.choice (smoothMetric_exists (E:=E) (M:=M))

/-- This is the normalized covector of the whole-circle average
using the original given action, pulled back along the open inclusion. -/
def hw23ActualBookMovingHaarCovector (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (p : hw23ActualBookMovingOpen h) :
    TangentSpace IM p →ₗ[ℝ] ℝ :=
  (hw23NormalizedMetricCovector (hw23CircleHaarMetric h hw23ActualBookMovingMetricSeed) (p : M)).comp
    (mfderiv IM IM (Subtype.val : hw23ActualBookMovingOpen h → M) p).toLinearMap

theorem hw23ActualBookMovingHaarCovector_apply (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (p : hw23ActualBookMovingOpen h) (v : TangentSpace IM p) :
    let G := hw23CircleHaarMetric h hw23ActualBookMovingMetricSeed
    hw23ActualBookMovingHaarCovector h p v =
      (G.metric (p : M)).bilinear
        (mfderiv IM IM (Subtype.val : hw23ActualBookMovingOpen h → M) p v) (X (p : M)) /
        (G.metric (p : M)).bilinear (X (p : M)) (X (p : M)) := by
  dsimp only
  let U := hw23ActualBookMovingOpen h
  let G := hw23CircleHaarMetric h hw23ActualBookMovingMetricSeed
  let y := mfderiv IM IM (Subtype.val : U → M) p v
  let x := X (p : M)
  change hw23NormalizedMetricCovector G (p : M) y =
    (G.metric (p : M)).bilinear y x / (G.metric (p : M)).bilinear x x
  rw [hw23NormalizedMetricCovector_apply,(G.metric (p : M)).symmetric x y]

theorem hw23ActualBookMovingHaarCovector_normalized (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (p : hw23ActualBookMovingOpen h) :
    hw23ActualBookMovingHaarCovector h p (circleOrbitField IM (hw23ActualBookMovingOpen h) p) = 1 := by
  let U := hw23ActualBookMovingOpen h
  let G := hw23CircleHaarMetric h hw23ActualBookMovingMetricSeed
  change hw23NormalizedMetricCovector G (p : M)
    (mfderiv IM IM (Subtype.val : U → M) p (circleOrbitField IM U p)) = 1
  rw [hw23ActualBookMoving_tangentIncl_orbit h p]
  exact hw23NormalizedMetricCovector_at_generator G (p : M)
    ((hw23ActualBookMovingOpen_iff_orbitField_ne_zero h (p : M)).mp p.property)

omit [SecondCountableTopology M] in
set_option maxHeartbeats 5500000 in
private theorem restrictNormalizedMetric_smooth (G : SmoothRiemannianMetric E M) (U : Opens M)
    (ht : ContMDiff ((IR).prod IM) IM ∞ (circleTime M))
    (hn : ∀ p : U, X (p : M) ≠ 0) :
    ContMDiff (IM).tangent IR ∞
      (fun u : TangentBundle IM U => hw23NormalizedMetricCovector G (u.proj : M)
        (mfderiv IM IM (Subtype.val : U → M) u.proj u.2)) := by
  let i : U → M := Subtype.val
  let ti : TangentBundle IM U → TangentBundle IM M := tangentMap IM IM i
  let f : TangentBundle IM M → ℝ := fun p => hw23NormalizedMetricCovector G p.proj p.2
  let W : Set (TangentBundle IM M) := {p | X p.proj ≠ 0}
  have hi : ContMDiff IM IM ∞ i := contMDiff_subtype_val (I:=IM) (U:=U)
  have hs : ContMDiff (IM).tangent (IM).tangent ∞ ti :=
    hi.contMDiff_tangentMap (m:=∞) (by simp)
  have ha : ContMDiffOn (IM).tangent IR ∞ f W :=
    hw23NormalizedMetricCovector_smoothOn G ht
  have hmap (p : TangentBundle IM U) : ti p ∈ W := hn p.proj
  have hc : ContMDiff (IM).tangent IR ∞ (f ∘ ti) := ha.comp_contMDiff hs hmap
  exact hc

set_option maxHeartbeats 3500000 in
theorem hw23ActualBookMovingHaarCovector_smooth (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    ContMDiff (IM).tangent IR ∞ (fun u : TangentBundle IM (hw23ActualBookMovingOpen h) =>
      hw23ActualBookMovingHaarCovector h u.proj u.2) := by
  let U := hw23ActualBookMovingOpen h
  let G := hw23CircleHaarMetric h hw23ActualBookMovingMetricSeed
  have hn (p : U) : X (p : M) ≠ 0 :=
    (hw23ActualBookMovingOpen_iff_orbitField_ne_zero h (p : M)).mp p.property
  exact restrictNormalizedMetric_smooth G U (hw23StockCircle_time_smooth h) hn

theorem hw23ActualBookMovingHaarCovector_invariant (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (g : Circle)
    (p : hw23ActualBookMovingOpen h) (v : TangentSpace IM p) :
    hw23ActualBookMovingHaarCovector h (g • p)
        (mfderiv IM IM (fun q : hw23ActualBookMovingOpen h => g • q) p v) =
      hw23ActualBookMovingHaarCovector h p v := by
  let U := hw23ActualBookMovingOpen h
  let G := hw23CircleHaarMetric h hw23ActualBookMovingMetricSeed
  let i : U → M := Subtype.val
  change hw23NormalizedMetricCovector G (g • (p : M))
      (mfderiv IM IM i (g • p) (mfderiv IM IM (fun q : U => g • q) p v)) =
    hw23NormalizedMetricCovector G (p : M) (mfderiv IM IM i p v)
  rw [hw23ActualBookMoving_tangentIncl_smul h g p v]
  exact hw23NormalizedHaarCovector_invariant h hw23ActualBookMovingMetricSeed g (p : M)
    (mfderiv IM IM i p v)

#print axioms hw23ActualBookMovingHaarCovector_apply
#print axioms hw23ActualBookMovingHaarCovector_normalized
#print axioms hw23ActualBookMovingHaarCovector_smooth
#print axioms hw23ActualBookMovingHaarCovector_invariant
end CannasHarness.HW23
