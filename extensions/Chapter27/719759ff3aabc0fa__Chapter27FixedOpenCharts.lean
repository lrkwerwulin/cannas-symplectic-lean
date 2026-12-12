import CannasHarness.Chapter27FixedDerivativeConjugacy
import CannasHarness.Chapter27ActualFixedComponents
import CannasHarness.Chapter27HaarFixedSymplecticTangent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27FixedAtlas

/-- A genuine homeomorphism between two nonempty OPEN inherited subspaces
induces an actual partial homeomorphism on their ambient spaces. Neither
ambient topology is transported or replaced. -/
def chartFromOpenHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (H : U ≃ₜ V) (a : U) : OpenPartialHomeomorph X Y := by
  letI : Nonempty U := ⟨a⟩
  letI : Nonempty V := ⟨H a⟩
  let iU := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  let iV := hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : V → Y)
  exact iU.symm.trans (H.toOpenPartialHomeomorph.trans iV)

theorem chartFromOpenHomeomorph_source {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (H : U ≃ₜ V) (a : U) :
    (chartFromOpenHomeomorph U V hU hV H a).source = U := by
  simp [chartFromOpenHomeomorph]

theorem chartFromOpenHomeomorph_target {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (H : U ≃ₜ V) (a : U) :
    (chartFromOpenHomeomorph U V hU hV H a).target = V := by
  simp [chartFromOpenHomeomorph]

theorem chartFromOpenHomeomorph_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (H : U ≃ₜ V) (a x : U) :
    chartFromOpenHomeomorph U V hU hV H a x = (H x : Y) := by
  simp only [chartFromOpenHomeomorph,OpenPartialHomeomorph.trans_apply,
    Homeomorph.toOpenPartialHomeomorph_apply,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

theorem chartFromOpenHomeomorph_symm_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (H : U ≃ₜ V) (a : U) (y : V) :
    (chartFromOpenHomeomorph U V hU hV H a).symm y = (H.symm y : X) := by
  simp only [chartFromOpenHomeomorph,OpenPartialHomeomorph.coe_trans_symm,
    Function.comp_apply,Homeomorph.toOpenPartialHomeomorph_symm_apply]
  rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

#print axioms chartFromOpenHomeomorph_source
#print axioms chartFromOpenHomeomorph_target
#print axioms chartFromOpenHomeomorph_apply
#print axioms chartFromOpenHomeomorph_symm_apply
end CannasHarness.Smooth.Ch27FixedAtlas
