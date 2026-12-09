import CannasHarness.NativeCompactAbelianBochner
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Manifold ContDiff Topology

namespace CannasHarness.NativeDelzant

variable {F E G M : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace F G] [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]

local notation "IG" => 𝓘(ℝ,F)
local notation "IM" => 𝓘(ℝ,E)

private theorem smoothAction_slice_mdifferentiable
    (hA : ContMDiff (ModelWithCorners.prod IG IM) IM 1 (fun a : G × M => a.1 • a.2))
    (g : G) : MDifferentiable IM IM (fun y : M => g • y) := by
  have h : ContMDiff IM IM 1 (fun y : M => g • y) :=
    hA.comp ((contMDiff_const (c := g)).prodMk contMDiff_id)
  exact h.mdifferentiable one_ne_zero

/-- The canonical tangent representation is precisely the derivative of
the genuine action at the common fixed point. -/
def actualFixedPointTangentMonoidHom
    (p : M) (hp : ∀ g : G, g • p = p)
    (hA : ContMDiff (ModelWithCorners.prod IG IM) IM 1 (fun a : G × M => a.1 • a.2)) :
    G →* (E →L[ℝ] E) where
  toFun g := mfderiv IM IM (fun y : M => g • y) p
  map_one' := by
    have h : (fun y : M => (1 : G) • y) = id := funext (one_smul G)
    rw [h, mfderiv_id]
    rfl
  map_mul' g h := by
    have hmul : (fun y : M => (g * h) • y) =
        ((fun y : M => g • y) ∘ (fun y : M => h • y)) := funext (mul_smul g h)
    rw [hmul, mfderiv_comp p (smoothAction_slice_mdifferentiable hA g (h • p))
      (smoothAction_slice_mdifferentiable hA h p), hp h]
    rfl

theorem actualFixedPointTangentMonoidHom_apply
    (p : M) (hp : ∀ g : G, g • p = p)
    (hA : ContMDiff (ModelWithCorners.prod IG IM) IM 1 (fun a : G × M => a.1 • a.2))
    (g : G) : actualFixedPointTangentMonoidHom p hp hA g =
      mfderiv IM IM (fun y : M => g • y) p := rfl

section Bochner

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul G] [CompleteSpace E]
    [IsManifold (𝓘(ℝ,F)) 1 G] [IsManifold (𝓘(ℝ,E)) 1 M]

/-- Real Bochner chart at a genuine fixed point, without making its tangent
representation a separate input. -/
theorem canonicalBochnerChart (hcomm : ∀ g h : G, g * h = h * g)
    (p : M) (hp : ∀ g : G, g • p = p)
    (hA : ContMDiff (ModelWithCorners.prod IG IM) IM 1 (fun a : G × M => a.1 • a.2)) :
    let c := chartAt E p
    let f : G → E → E := fun g x => c (g • c.symm x)
    let ρ := actualFixedPointTangentMonoidHom p hp hA
    ∃ e : OpenPartialHomeomorph E E, c p ∈ e.source ∧
      (∀ x ∈ e.source, e x = compactChartAverage (compactGroupProbabilityHaar G) ρ f x) ∧
      HasStrictFDerivAt e (ContinuousLinearMap.id ℝ E) (c p) ∧
      ∀ h : G, ∀ᶠ x in 𝓝 (c p), x ∈ e.source ∧ f h x ∈ e.source ∧
        e (f h x) = ρ h (e x) := by
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  exact compactAbelianAction_actual_bochner p hp hA
    (actualFixedPointTangentMonoidHom p hp hA) (actualFixedPointTangentMonoidHom_apply p hp hA)

end Bochner

end CannasHarness.NativeDelzant
