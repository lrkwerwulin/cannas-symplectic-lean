import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! A smooth local diffeomorphism restricted to an actual open set,
with the same functions and their exact restricted carriers. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 490000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {n : WithTop ℕ∞}

def restrictActualPartialDiffeomorph (e : PartialDiffeomorph I J M N n) {U : Set M}
    (hU : IsOpen U) : PartialDiffeomorph I J M N n := by
  let k := e.toOpenPartialHomeomorph.restrOpen U hU
  exact ⟨k.toPartialEquiv,k.open_source,k.open_target,e.contMDiffOn.mono inter_subset_left,
    e.symm.contMDiffOn.mono inter_subset_left⟩

theorem restrictActualPartialDiffeomorph_shape (e : PartialDiffeomorph I J M N n) {U : Set M}
    (hU : IsOpen U) :
    let k := restrictActualPartialDiffeomorph e hU
    k.source = e.source ∩ U ∧ k.target = e.target ∩ e.symm ⁻¹' U ∧
      (k : M → N) = e ∧ (k.symm : N → M) = e.symm :=
  ⟨rfl,rfl,rfl,rfl⟩

#print axioms restrictActualPartialDiffeomorph_shape
end CannasHarness.Smooth.Ch06RiemannianCoordinates
