import CannasHarness.HW23ActualBookMovingLocus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The actual open inclusion relates the two true radian generators
and intertwines the differentials of the actual restricted actions. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 70000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,E)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem hw23ActualBookMoving_stabilizer_eq (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (p : hw23ActualBookMovingOpen h) :
    MulAction.stabilizer Circle p = MulAction.stabilizer Circle (p : M) := by
  ext g
  change g • p = p ↔ g • (p : M) = (p : M)
  constructor
  · exact congrArg Subtype.val
  · intro hg
    exact Subtype.ext ((hw23ActualBookMoving_smul_val h g p).trans hg)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem hw23ActualBookMoving_tangentIncl_orbit (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (p : hw23ActualBookMovingOpen h) :
    let U := hw23ActualBookMovingOpen h
    mfderiv IM IM (Subtype.val : U → M) p (circleOrbitField IM U p) =
      circleOrbitField IM M (p : M) := by
  dsimp only
  let U := hw23ActualBookMovingOpen h
  let i : U → M := Subtype.val
  let f : ℝ → U := fun t => Circle.exp t • p
  have hi : ContMDiff IM IM ∞ i := contMDiff_subtype_val
  have hf : ContMDiff IR IM ∞ f := (ContMDiff.subtypeVal_comp_iff U f).mp
    ((hw23StockCircle_time_smooth h).comp
      (contMDiff_id.prodMk (contMDiff_const (c := (p : M)))))
  have h0 : f 0 = p := by simp [f]
  have e : mfderiv IR IM (i ∘ f) 0 =
      (mfderiv IM IM i (f 0)).comp (mfderiv IR IM f 0) :=
    mfderiv_comp 0 (hi.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [h0] at e
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1) e.symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem hw23ActualBookMoving_tangentIncl_smul (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (g : Circle)
    (p : hw23ActualBookMovingOpen h)
    (v : TangentSpace IM p) :
    let U := hw23ActualBookMovingOpen h
    mfderiv IM IM (Subtype.val : U → M) (g • p)
        (mfderiv IM IM (fun q : U => g • q) p v) =
      mfderiv IM IM (fun q : M => g • q) (p : M)
        (mfderiv IM IM (Subtype.val : U → M) p v) := by
  dsimp only
  let U := hw23ActualBookMovingOpen h
  let i : U → M := Subtype.val
  let a : U → U := fun q => g • q
  let b : M → M := fun q => g • q
  have hi : ContMDiff IM IM ∞ i := contMDiff_subtype_val
  have ha : ContMDiff IM IM ∞ a :=
    (hw23ActualBookMoving_action_smooth h).comp
      ((contMDiff_const (c:=g)).prodMk contMDiff_id)
  have hb : ContMDiff IM IM ∞ b := hw23StockCircle_element_smooth h g
  have l : mfderiv IM IM (i ∘ a) p = (mfderiv IM IM i (a p)).comp (mfderiv IM IM a p) :=
    mfderiv_comp p (hi.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))
  have r : mfderiv IM IM (b ∘ i) p = (mfderiv IM IM b (i p)).comp (mfderiv IM IM i p) :=
    mfderiv_comp p (hb.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have same : i ∘ a = b ∘ i := rfl
  rw [same] at l
  exact congrArg (fun L : E →L[ℝ] E => L v) (l.symm.trans r)

#print axioms hw23ActualBookMoving_stabilizer_eq
#print axioms hw23ActualBookMoving_tangentIncl_orbit
#print axioms hw23ActualBookMoving_tangentIncl_smul
end CannasHarness.HW23
