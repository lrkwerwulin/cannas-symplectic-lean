import CannasHarness.CodexAIGCChapter30NativeFixedPointCartanValue

/-! First genuine fixed-point linearization prerequisites: shrink a
specified open neighborhood to an invariant open, and differentiate
the literal group law at the fixed point. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxSynthPendingDepth 7

noncomputable section
open scoped Manifold ContDiff Topology
open Metric Set Filter MeasureTheory Module
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The actual largest invariant open contained in the given open.
Openness uses compactness of the literal unit circle, not a supplied
invariant neighborhood or a linearization theorem. -/
def circleInvariantCore (a : NativeCircleAction E M) (W : TopologicalSpace.Opens M) :
    TopologicalSpace.Opens M := by
  refine ⟨{x | ∀ g : Circle, a.act g x ∈ W},?_⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let f : Circle × M → M := fun z => a.act z.1 z.2
  have hopen : IsOpen (f ⁻¹' (W : Set M)) := W.isOpen.preimage a.smooth.continuous
  have hprod : (univ : Set Circle) ×ˢ ({x} : Set M) ⊆ f ⁻¹' (W : Set M) := by
    rintro ⟨g,y⟩ ⟨_,hy⟩
    have hyx : y = x := hy
    subst y
    exact hx g
  obtain ⟨G,V,_,hV,hG,hxV,hGV⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set Circle)) isCompact_singleton hopen hprod
  apply mem_of_superset (hV.mem_nhds (hxV (mem_singleton x)))
  intro y hy
  exact fun g => hGV (show (g,y) ∈ G ×ˢ V from ⟨hG (mem_univ g),hy⟩)

theorem circleInvariantCore_subset (a : NativeCircleAction E M) (W : TopologicalSpace.Opens M) :
    (circleInvariantCore a W : Set M) ⊆ W := by
  intro x hx
  change (∀ g : Circle, a.act g x ∈ W) at hx
  change x ∈ W
  simpa only [a.unit] using hx 1

theorem circleInvariantCore_stable (a : NativeCircleAction E M) (W : TopologicalSpace.Opens M) :
    StableOpen a (circleInvariantCore a W) := by
  intro g x hx h
  rw [a.mul]
  exact hx (h*g)

theorem circleInvariantCore_contains_fixed (a : NativeCircleAction E M) (W : TopologicalSpace.Opens M)
    {p : M} (hp : p ∈ a.fixedLocus) (hW : p ∈ W) :
    p ∈ circleInvariantCore a W := by
  intro g
  rw [hp g]
  exact hW

/-- The literal derivative at a fixed point is a true real linear
representation of the circle: its product law is the manifold chain
rule. Continuity in the circle parameter is a separate assertion. -/
theorem fixedPoint_tangent_mul (a : NativeCircleAction E M) {p : M} (hp : p ∈ a.fixedLocus)
    (g h : Circle) :
    a.translateD (g*h) p = (a.translateD g p).comp (a.translateD h p) := by
  have hd := mfderiv_comp p ((a.translate_smooth g (a.act h p)).mdifferentiableAt (by simp))
    ((a.translate_smooth h p).mdifferentiableAt (by simp))
  have hact : a.act g ∘ a.act h = a.act (g*h) := funext (a.mul g h)
  rw [hact] at hd
  change a.translateD (g*h) p = (a.translateD g (a.act h p)).comp (a.translateD h p) at hd
  rwa [hp h] at hd

theorem fixedPoint_tangent_unit (a : NativeCircleAction E M) (p : M) :
    a.translateD 1 p = ContinuousLinearMap.id ℝ E := by
  unfold NativeCircleAction.translateD
  rw [show a.act 1 = id from funext a.unit,mfderiv_id]
  rfl

/-- An actual tangent map of each circle translation is invertible,
with the inverse given by the actual derivative of inverse translation. -/
theorem fixedPoint_tangent_inverse (a : NativeCircleAction E M) {p : M} (hp : p ∈ a.fixedLocus)
    (g : Circle) :
    (a.translateD g⁻¹ p).comp (a.translateD g p) = ContinuousLinearMap.id ℝ E ∧
      (a.translateD g p).comp (a.translateD g⁻¹ p) = ContinuousLinearMap.id ℝ E := by
  constructor
  · rw [← fixedPoint_tangent_mul a hp,inv_mul_cancel,fixedPoint_tangent_unit]
  · rw [← fixedPoint_tangent_mul a hp,mul_inv_cancel,fixedPoint_tangent_unit]

end CannasHarness.Smooth.NativeCartanExcision
