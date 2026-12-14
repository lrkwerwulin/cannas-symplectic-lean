import CannasHarness.HW23ActualBookMovingHaarCovector
import CannasHarness.HW23CircleCartanMixedNative

/-! The real normalized moving connection belongs to the same literal
cotangent exterior Cartan model, now on the actual nonfixed open set. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 80000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,E)

def hw23ActualBookMovingHaarOne (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    let U := hw23ActualBookMovingOpen h
    formDegree IM U (invariantForms IM U) 1 := by
  dsimp only
  let U := hw23ActualBookMovingOpen h
  let w (p : U) : Module.Dual ℝ (TangentSpace IM p) := hw23ActualBookMovingHaarCovector h p
  let s : Sections IM U := fun p => ι ℝ (w p)
  have hs : ContMDiff (IM).tangent IR ∞ (fun t : TangentBundle IM U => w t.proj t.2) :=
    hw23ActualBookMovingHaarCovector_smooth h
  refine ⟨⟨s,?_,?_⟩,?_⟩
  · intro p
    exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨w,univ,Filter.univ_mem,hs.contMDiffOn,rfl⟩))
  · intro g p
    let L := (mfderiv IM IM (fun q : U => g • q) p).toLinearMap
    have he : L.dualMap (w (g • p)) = w p := by
      ext v
      exact hw23ActualBookMovingHaarCovector_invariant h g p v
    change ExteriorAlgebra.map L.dualMap (ι ℝ (w (g • p))) = ι ℝ (w p)
    rw [ExteriorAlgebra.map_apply_ι,he]
  · intro p
    change ι ℝ (w p) ∈ ⋀[ℝ]^1 (Module.Dual ℝ (TangentSpace IM p))
    unfold exteriorPower
    rw [pow_one]
    exact ⟨w p,rfl⟩

theorem hw23ActualBookMovingHaarOne_apply (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (p : hw23ActualBookMovingOpen h) :
    (hw23ActualBookMovingHaarOne h).val.val p =
      ι ℝ (hw23ActualBookMovingHaarCovector h p) := rfl

theorem hw23ActualBookMovingHaarOne_invariant (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (g : Circle)
    (p : hw23ActualBookMovingOpen h) :
    let U := hw23ActualBookMovingOpen h
    rotationPull IM U g p ((hw23ActualBookMovingHaarOne h).val.val (g • p)) =
      (hw23ActualBookMovingHaarOne h).val.val p :=
  (hw23ActualBookMovingHaarOne h).val.property.2 g p

theorem hw23ActualBookMovingHaarOne_insert (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    let U := hw23ActualBookMovingOpen h
    actualCartanContraction U (hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h))
      (hw23ActualBookMovingHaarOne h).val = 1 := by
  dsimp only
  apply Subtype.ext
  funext p
  let U := hw23ActualBookMovingOpen h
  let w : Module.Dual ℝ (TangentSpace IM p) := hw23ActualBookMovingHaarCovector h p
  change fibreInsert (evaluateTangent IM U (circleOrbitField IM U p)) (ι ℝ w) = 1
  rw [fibreInsert_gen]
  change algebraMap ℝ _ (w (circleOrbitField IM U p)) = 1
  have hw : w (circleOrbitField IM U p) = 1 := hw23ActualBookMovingHaarCovector_normalized h p
  rw [hw,map_one]

#print axioms hw23ActualBookMovingHaarOne_apply
#print axioms hw23ActualBookMovingHaarOne_invariant
#print axioms hw23ActualBookMovingHaarOne_insert
end CannasHarness.HW23
