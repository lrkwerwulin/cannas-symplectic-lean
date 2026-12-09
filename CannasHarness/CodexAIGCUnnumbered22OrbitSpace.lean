import CannasHarness.CodexAIGCReduction
import Mathlib.Topology.Algebra.ConstMulAction

/-! Cannas §22.2, printed p. 135, PDF p. 143 blocks b006–b009:
the actual orbit equivalence, orbit quotient, projection, and quotient
topology. Defs. 22.2/22.3 remain in SelectedStatements. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set Topology

namespace CannasHarness.Smooth

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The literal orbit equivalence for the underlying action already used
by the later reduction statements. -/
def SmoothAction.orbitSetoid (ψ : SmoothAction D G E M) : Setoid M :=
  letI : MulAction G M := ψ.toMulAction
  MulAction.orbitRel G M

theorem SmoothAction.orbitSetoid_iff (ψ : SmoothAction D G E M) (p q : M) :
    (ψ.orbitSetoid).r p q ↔ p ∈ ψ.orbit q := by
  letI : MulAction G M := ψ.toMulAction
  exact MulAction.orbitRel_apply

/-- (M/G) is the quotient by the original orbit relation, not an
isomorphic replacement or a quotient of a newly supplied action. -/
abbrev SmoothAction.OrbitSpace (ψ : SmoothAction D G E M) := Quotient ψ.orbitSetoid

/-- The point-orbit projection sends a point to its literal class. -/
def SmoothAction.orbitProjection (ψ : SmoothAction D G E M) : M → ψ.OrbitSpace :=
  Quotient.mk ψ.orbitSetoid

theorem SmoothAction.orbitProjection_eq_iff (ψ : SmoothAction D G E M) (p q : M) :
    ψ.orbitProjection p = ψ.orbitProjection q ↔ p ∈ ψ.orbit q := by
  constructor
  · intro h
    exact (ψ.orbitSetoid_iff p q).mp (Quotient.exact h)
  · intro h
    exact @Quotient.sound _ ψ.orbitSetoid p q ((ψ.orbitSetoid_iff p q).mpr h)

theorem SmoothAction.orbitProjection_fiber (ψ : SmoothAction D G E M) (p : M) :
    ψ.orbitProjection ⁻¹' {ψ.orbitProjection p} = ψ.orbit p := by
  ext q
  exact ψ.orbitProjection_eq_iff q p

/-- The point-orbit projection is a quotient map for the actual Mathlib
quotient topology. -/
theorem SmoothAction.orbitProjection_isQuotientMap (ψ : SmoothAction D G E M) :
    IsQuotientMap ψ.orbitProjection :=
  isQuotientMap_quotient_mk'

/-- The source text's open-set characterization is the literal quotient
topology: open exactly when the inverse image is open. -/
theorem SmoothAction.orbitSpace_isOpen_iff (ψ : SmoothAction D G E M)
    (U : Set ψ.OrbitSpace) : IsOpen U ↔ IsOpen (ψ.orbitProjection ⁻¹' U) :=
  ψ.orbitProjection_isQuotientMap.isOpen_preimage

/-- In fact every open subset of (M) has open image: each fixed group
element acts continuously, and the usual action-quotient lemma applies. -/
theorem SmoothAction.orbitProjection_isOpenMap (ψ : SmoothAction D G E M) :
    IsOpenMap ψ.orbitProjection := by
  letI : MulAction G M := ψ.toMulAction
  letI : ContinuousConstSMul G M :=
    ⟨fun g => ψ.smooth.continuous.comp (continuous_const.prodMk continuous_id)⟩
  exact isOpenMap_quotient_mk'_mul

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.SmoothAction.orbitSetoid_iff
#print axioms CannasHarness.Smooth.SmoothAction.orbitProjection_fiber
#print axioms CannasHarness.Smooth.SmoothAction.orbitProjection_isQuotientMap
#print axioms CannasHarness.Smooth.SmoothAction.orbitSpace_isOpen_iff
#print axioms CannasHarness.Smooth.SmoothAction.orbitProjection_isOpenMap
