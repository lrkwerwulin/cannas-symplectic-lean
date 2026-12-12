import CannasHarness.Chapter22ActualHW17CoadjointStabilizerVelocities
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Separation.Hausdorff

/-! The genuine orbit quotient by the actual stabilizer. It carries the
quotient topology, not the possibly different ambient subspace topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]

local notation "D" => (E →L[ℝ] ℝ)

abbrev NativeCoadjointOrbit (ξ : D) := G ⧸ actualCoadjointStabilizer (G := G) I ξ

def nativeOrbitProjection (ξ : D) (g : G) : NativeCoadjointOrbit (G := G) I ξ :=
  QuotientGroup.mk g

theorem nativeOrbitProjection_surjective (ξ : D) :
    Function.Surjective (nativeOrbitProjection (G := G) I ξ) := QuotientGroup.mk_surjective

theorem nativeOrbitProjection_continuous (ξ : D) :
    Continuous (nativeOrbitProjection (G := G) I ξ) := QuotientGroup.continuous_mk

theorem nativeOrbitProjection_isOpenMap (ξ : D) :
    IsOpenMap (nativeOrbitProjection (G := G) I ξ) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact QuotientGroup.isOpenMap_coe

theorem actualCoadjointOrbit_samePoint_iff (ξ : D) (g h : G) :
    actualCoadjoint I g ξ = actualCoadjoint I h ξ ↔
      g⁻¹ * h ∈ actualCoadjointStabilizer (G := G) I ξ := by
  rw [actualCoadjointStabilizer_mem]
  constructor
  · intro hEq
    rw [actualCoadjoint_mul,← hEq,← actualCoadjoint_mul,inv_mul_cancel,actualCoadjoint_one]
  · intro hS
    have mul_eq : g*(g⁻¹*h) = h := by simp
    rw [← mul_eq,actualCoadjoint_mul,hS]

/-- Value of the true coset orbit element in the given dual. -/
def nativeOrbitValue (ξ : D) : NativeCoadjointOrbit (G := G) I ξ → D :=
  Quotient.lift (fun g : G => actualCoadjoint I g ξ)
    (fun g h rel => (actualCoadjointOrbit_samePoint_iff I ξ g h).mpr
      ((QuotientGroup.leftRel_apply (s := actualCoadjointStabilizer (G := G) I ξ)).mp rel))

@[simp] theorem nativeOrbitValue_projection (ξ : D) (g : G) :
    nativeOrbitValue (G := G) I ξ (nativeOrbitProjection I ξ g) = actualCoadjoint I g ξ := rfl

theorem nativeOrbitValue_injective (ξ : D) : Function.Injective (nativeOrbitValue (G := G) I ξ) := by
  intro a b
  refine QuotientGroup.induction_on a fun g => ?_
  refine QuotientGroup.induction_on b fun h => ?_
  intro hh
  apply QuotientGroup.eq.mpr
  exact (actualCoadjointOrbit_samePoint_iff I ξ g h).mp hh

theorem nativeOrbitValue_continuous (ξ : D) : Continuous (nativeOrbitValue (G := G) I ξ) :=
  (QuotientGroup.isQuotientMap_mk (actualCoadjointStabilizer (G := G) I ξ)).continuous_iff.mpr
    (actualCoadjointOrbit_smooth (G := G) I ξ).continuous

theorem nativeOrbitQuotient_hausdorff (ξ : D) : T2Space (NativeCoadjointOrbit (G := G) I ξ) :=
  T2Space.of_injective_continuous (nativeOrbitValue_injective (G := G) I ξ)
    (nativeOrbitValue_continuous (G := G) I ξ)

theorem nativeOrbitValue_range (ξ : D) :
    range (nativeOrbitValue (G := G) I ξ) = range (fun g : G => actualCoadjoint I g ξ) := by
  ext v
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨g,rfl⟩ := nativeOrbitProjection_surjective (G := G) I ξ q
    exact ⟨g,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨nativeOrbitProjection I ξ g,rfl⟩

#print axioms nativeOrbitProjection_isOpenMap
#print axioms nativeOrbitValue_injective
#print axioms nativeOrbitValue_continuous
#print axioms nativeOrbitQuotient_hausdorff
end CannasHarness.Smooth.Ch22HW17.NativeGroup
