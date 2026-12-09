import CannasHarness.CodexAIGCChapter30NativePositiveWeightedIFTChart
import CannasHarness.CodexAIGCChapter30NativeInvariantOpenAction
import CannasHarness.CodexAIGCChapter30NativeHigherWeightConnection

/-! Actual use of the newly constructed positive weighted chart on the
moving manifold: its smooth pullback of the exact weighted angular
connection and the derivative-level generator transport. No claim
is made that the old frozen choice of chartAt has been replaced. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function Module
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {a : NativeCircleAction E M} {p : M} {n : ℕ}
  {b₀ : Basis (Fin n × Fin 2) ℝ E}
  (C : NativePositiveWeightedIFTChart a p b₀)

theorem zero_mem_target : (0 : Model n) ∈ C.chart.target := by
  rw [← C.center_zero]
  exact C.chart.map_source C.center_mem

include C in
theorem center_fixed : p ∈ a.fixedLocus := by
  intro g
  apply C.chart.injOn (C.stable_source g p C.center_mem) C.center_mem
  rw [C.equivariant g p C.center_mem,C.center_zero]
  exact ((blockAction_fixed_iff_zero C.weights C.nonzero_weights 0).2 rfl) g

theorem stable_target (g : Circle) {y : Model n} (hy : y ∈ C.chart.target) :
    blockRotate C.weights g y ∈ C.chart.target := by
  let x := C.chart.symm y
  have hx : x ∈ C.chart.source := C.chart.map_target hy
  have hxy : C.chart x = y := C.chart.right_inv hy
  rw [← hxy,← C.equivariant g x hx]
  exact C.chart.map_source (C.stable_source g x hx)

theorem inverse_equivariant (g : Circle) {y : Model n} (hy : y ∈ C.chart.target) :
    C.chart.symm (blockRotate C.weights g y) = a.act g (C.chart.symm y) := by
  let x := C.chart.symm y
  have hx : x ∈ C.chart.source := C.chart.map_target hy
  have hxy : C.chart x = y := C.chart.right_inv hy
  calc
    _ = C.chart.symm (C.chart (a.act g x)) := by rw [C.equivariant g x hx,hxy]
    _ = _ := C.chart.left_inv (C.stable_source g x hx)

variable [T2Space M]

def movingDomain : TopologicalSpace.Opens a.movingLocus :=
  ⟨Subtype.val ⁻¹' C.chart.source,C.chart.open_source.preimage continuous_subtype_val⟩

theorem movingDomain_stable : StableOpen a.movingAction C.movingDomain := by
  intro g x hx
  exact C.stable_source g x.val hx

def movingTarget (x : C.movingDomain) : Moving C.weights :=
  ⟨C.chart x.val.val,by
    intro h
    have h0 := (blockAction_fixed_iff_zero C.weights C.nonzero_weights _).1 h
    have hxp : x.val.val = p :=
      C.chart.injOn x.property C.center_mem (h0.trans C.center_zero.symm)
    exact x.val.property (hxp.symm ▸ C.center_fixed)⟩

theorem movingTarget_equivariant (g : Circle) (x : C.movingDomain) :
    C.movingTarget ((onStableOpen a.movingAction C.movingDomain C.movingDomain_stable).act g x) =
      (blockAction C.weights).movingAction.act g (C.movingTarget x) :=
  Subtype.ext (C.equivariant g x.val.val x.property)

variable [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem movingTarget_smooth :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Model n) ∞ C.movingTarget := by
  apply (ContMDiff.subtypeVal_comp_iff (Moving C.weights) _).mp
  intro x
  let i : C.movingDomain → M := fun y => y.val.val
  have hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i :=
    (contMDiff_subtype_val (I := 𝓘(ℝ,E)) (U := a.movingLocus)).comp
      (contMDiff_subtype_val (I := 𝓘(ℝ,E)) (U := C.movingDomain))
  have hx : i x ∈ C.chart.source := x.property
  have hc := (C.smooth (i x) hx).contMDiffAt (C.chart.open_source.mem_nhds hx)
  exact hc.comp x (hi x)

def movingConnection :
    NativeCircleConnection (onStableOpen a.movingAction C.movingDomain C.movingDomain_stable) :=
  pullNormalizedConnection C.movingTarget C.movingTarget_smooth C.movingTarget_equivariant
    (connection C.weights C.nonzero_weights)

omit [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Derivative of the actual weighted chart carries the original
radian vector field to the literal weighted standard velocity. -/
theorem generator_transport {x : M} (hx : x ∈ C.chart.source) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Model n) C.chart x : E →L[ℝ] Model n) (a.generator x) =
      velocity C.weights (C.chart x) := by
  let b := blockAction C.weights
  have hC := (C.smooth x hx).contMDiffAt (C.chart.open_source.mem_nhds hx)
  have h0 : C.chart ∘ a.orbitCurve x = b.orbitCurve (C.chart x) :=
    funext fun t => C.equivariant (Circle.exp t) x hx
  have H := mfderiv_comp_of_eq (hC.mdifferentiableAt (by simp))
    ((a.orbitCurve_smooth x 0).mdifferentiableAt (by simp)) (a.orbitCurve_zero x)
  rw [h0,a.orbitCurve_zero] at H
  have H' := congrArg (fun D : ℝ →L[ℝ] Model n => D 1) H
  change b.generator (C.chart x) =
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Model n) C.chart x : E →L[ℝ] Model n) (a.generator x) at H'
  exact H'.symm.trans (blockAction_generator _ _)

end CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart
