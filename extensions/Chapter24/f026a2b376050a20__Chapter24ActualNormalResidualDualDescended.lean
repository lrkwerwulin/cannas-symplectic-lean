import CannasHarness.Chapter24ActualNormalResidualDualCore
import CannasHarness.Chapter24ActualNormalOrbitStages
import CannasHarness.Chapter22ActualStabilizerConjugacy
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! Cannas §24.3 b010: the residual dual-valued map descends to the
actual first-stage quotient under explicit native quotient differential
exactness. No claim of a residual Hamiltonian identity is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Topology Manifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch24NativeNormalResidualDual

open Ch24NativeMomentRestriction Ch25CompactAdjoint Ch22OrbitStabilizer
open Chapter24ActualNormalOrbitStages

variable {C D E F G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal]
  [ChartedSpace C N]
  [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Scope firewall: these are genuine differential statements about the
actual inclusion and projection, and are explicit inputs, not inferred
from the topological quotient theorem. -/
structure NativeNormalExactDifferential (C D F : Type)
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace D G] [ChartedSpace C N] [ChartedSpace F (G ⧸ N)] : Prop where
  smoothInclusion : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G)
  smoothProjection : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ (QuotientGroup.mk : G → G ⧸ N)
  surjProjection : Surjective (quotientIdentityDerivative (D := D) (F := F) N)
  kerProjection : LinearMap.ker (quotientIdentityDerivative (D := D) (F := F) N).toLinearMap =
    LinearMap.range (restrictionIdentityDerivative (C := C) (D := D) N.subtype).toLinearMap

variable (e : NativeNormalExactDifferential N C D F)
variable (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)

local notation "π" => QuotientGroup.mk' N
local notation "dπ" => quotientIdentityDerivative (D := D) (F := F) N
local notation "di" => restrictionIdentityDerivative (C := C) (D := D) N.subtype
local notation "λₐ" => ambientResidualFunctional N μ e.surjProjection

include e in
omit [FiniteDimensional ℝ F] in
private theorem dπ_adjoint (g : G) (v : D) :
    dπ (adjointAtOne (D := D) g v) = adjointAtOne (D := F) (π g) (dπ v) :=
  identityTangentAd_natural π e.smoothProjection g v

include e in
omit [N.Normal] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ,D) ∞ G] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)] in
private theorem dπ_di_zero (v : C) : dπ (di v) = 0 := by
  have h : di v ∈ LinearMap.range (di).toLinearMap := ⟨v,rfl⟩
  rw [← e.kerProjection] at h
  exact h

include e hm in
/-- The actual first zero level is invariant under the full group. -/
theorem firstMomentZero_preserved (g : G) (p : M)
    (hp : restrictedMoment (C := C) N.subtype μ p = 0) :
    restrictedMoment (C := C) N.subtype μ (ψ.action g p) = 0 := by
  ext x
  change μ (ψ.action g p) (di x) = 0
  have hf (v : D) : λₐ p (dπ v) = μ p v :=
    DFunLike.congr_fun (ambientResidualFunctional_factor N μ e.surjProjection e.kerProjection p hp) v
  rw [hm.equivariant, ← hf (adjointAtOne (D := D) g⁻¹ (di x)),dπ_adjoint N e,dπ_di_zero N e]
  change λₐ p ((identityTangentAd (D := F) (π g⁻¹)) (0 : F)) = 0
  rw [map_zero,map_zero]

include hm in
/-- Coadjoint equivariance for the actual quotient group, on the same
first zero level and with the actual continuous functional factor. -/
theorem firstMomentZero_residualEquivariant (g : G) (p : M)
    (hp : restrictedMoment (C := C) N.subtype μ p = 0) (y : F) :
    λₐ (ψ.action g p) y = λₐ p (adjointAtOne (D := F) (π g)⁻¹ y) := by
  obtain ⟨v,rfl⟩ := e.surjProjection y
  have hgp := firstMomentZero_preserved N e ψ w μ hm g p hp
  have hf (q : M) (hq : restrictedMoment (C := C) N.subtype μ q = 0) (u : D) :
      λₐ q (dπ u) = μ q u :=
    DFunLike.congr_fun (ambientResidualFunctional_factor N μ e.surjProjection e.kerProjection q hq) u
  rw [hf _ hgp,hm.equivariant,← hf _ hp (adjointAtOne (D := D) g⁻¹ v),
    dπ_adjoint N e,map_inv]

/-- The literal first zero fiber, equipped with the original action. -/
def firstZeroLevel :
    letI : MulAction G M := asMulAction ψ
    SubMulAction G M := by
  letI : MulAction G M := asMulAction ψ
  refine ⟨restrictedMoment (C := C) N.subtype μ ⁻¹' {0},?_⟩
  intro g p hp
  exact firstMomentZero_preserved N e ψ w μ hm g p hp

local notation "L" => firstZeroLevel N e ψ w μ hm

private theorem firstZeroLevelFactor_orbitConstant :
    letI : MulAction G M := asMulAction ψ
    ∀ p q : L, MulAction.orbitRel N L p q → λₐ p.val = λₐ q.val := by
  letI : MulAction G M := asMulAction ψ
  intro p q h
  obtain ⟨k,hk⟩ := MulAction.orbitRel_apply.mp h
  have hv : ψ.action k.val q.val = p.val := congrArg (fun z : L ↦ z.val) hk
  have h1 : π k.val = 1 := (QuotientGroup.eq_one_iff _).mpr k.property
  ext y
  rw [← hv,firstMomentZero_residualEquivariant N e ψ w μ hm k.val q.val q.property,h1,inv_one]
  rw [← identityTangentAd_apply,identityTangentAd_one]
  rfl

/-- Descend to the actual first-stage H-orbit space. -/
def descendedResidualFunctional :
    letI : MulAction G M := asMulAction ψ
    FirstOrbitQuotient N L → F →L[ℝ] ℝ :=
  Quotient.lift (fun p : L ↦ λₐ p.val) (firstZeroLevelFactor_orbitConstant N e ψ w μ hm)

theorem descendedResidualFunctional_continuous :
    letI : MulAction G M := asMulAction ψ
    Continuous (descendedResidualFunctional N e ψ w μ hm) := by
  letI : MulAction G M := asMulAction ψ
  apply (isQuotientMap_quotient_mk' (s := MulAction.orbitRel N L)).continuous_iff.mpr
  exact (ambientResidualFunctional_smooth N μ e.surjProjection hm.smooth).continuous.comp
    continuous_subtype_val

/-- The actual descended map intertwines the actual residual action
with the derivative-defined coadjoint action, on the whole quotient. -/
theorem descendedResidualFunctional_equivariant :
    letI : MulAction G M := asMulAction ψ
    letI : MulAction (G ⧸ N) (FirstOrbitQuotient N L) := residualAction N
    ∀ (g : G ⧸ N) (p : FirstOrbitQuotient N L) (v : F),
      descendedResidualFunctional N e ψ w μ hm (g • p) v =
        descendedResidualFunctional N e ψ w μ hm p (adjointAtOne (D := F) g⁻¹ v) := by
  letI : MulAction G M := asMulAction ψ
  letI : MulAction (G ⧸ N) (FirstOrbitQuotient N L) := residualAction N
  intro g p v
  obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective g
  refine Quotient.inductionOn p ?_
  intro q
  rw [residualAction_mk]
  exact firstMomentZero_residualEquivariant N e ψ w μ hm k q.val q.property v

/-- The residual zero condition means exactly the original zero
condition, for every representative of the actual first-stage quotient. -/
theorem descendedResidualFunctional_zero_iff :
    letI : MulAction G M := asMulAction ψ
    ∀ p : L, descendedResidualFunctional N e ψ w μ hm
      (Quotient.mk (MulAction.orbitRel N L) p) = 0 ↔ μ p.val = 0 := by
  letI : MulAction G M := asMulAction ψ
  intro p
  change λₐ p.val = 0 ↔ μ p.val = 0
  constructor
  · intro h
    simpa [h] using
      (ambientResidualFunctional_factor N μ e.surjProjection e.kerProjection p.val p.property).symm
  · intro h
    ext v
    change μ p.val ((quotientIdentitySection N e.surjProjection) v) = 0
    rw [h]
    rfl

#print axioms firstMomentZero_preserved
#print axioms firstMomentZero_residualEquivariant
#print axioms descendedResidualFunctional_continuous
#print axioms descendedResidualFunctional_equivariant
#print axioms descendedResidualFunctional_zero_iff
end CannasHarness.Smooth.Ch24NativeNormalResidualDual

