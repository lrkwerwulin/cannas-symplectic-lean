import CannasHarness.Chapter24ActualClosedOrbitInclusion
import CannasHarness.Chapter24ActualNormalResidualDualDescended
import CannasHarness.Chapter24ActualNormalMomentFinalLevel

/-! Cannas §24.3 b010: identify the actual residual zero subspace
with the actual original zero fiber modulo N, then take the genuine
residual G/N quotient. Only topological reduction is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualResidualZeroStages

open Ch22OrbitStabilizer Ch24NativeNormalResidualDual Ch24NativeMomentRestriction
open Ch24NativeNormalMomentStages
open Chapter24ActualNormalOrbitStages Chapter24ActualClosedOrbitInclusion

variable {C D E F G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal] [ChartedSpace C N]
  [ChartedSpace F (G ⧸ N)] [LieGroup 𝓘(ℝ,F) ∞ (G ⧸ N)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (e : NativeNormalExactDifferential N C D F)
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)

local notation "L" => firstZeroLevel N e ψ w μ hm
local notation "Z" => nativeFinalLevel ψ w μ hm 0 (fun _ _ ↦ rfl)
local notation "Q" => FirstOrbitQuotient N L
local notation "qL" => Quotient.mk (MulAction.orbitRel N L)
local notation "qZ" => Quotient.mk (MulAction.orbitRel N Z)
local notation "fres" => descendedResidualFunctional N e ψ w μ hm

/-- The actual zero fiber of the actual descended residual map, as an
invariant subspace of the actual first quotient. -/
def residualZeroSubAction :
    letI : MulAction G M := asMulAction ψ
    letI : MulAction (G ⧸ N) Q := residualAction N
    SubMulAction (G ⧸ N) Q := by
  letI : MulAction G M := asMulAction ψ
  letI : MulAction (G ⧸ N) Q := residualAction N
  refine ⟨fres ⁻¹' {0},?_⟩
  intro g q hq
  change fres q = 0 at hq
  change fres (g • q) = 0
  ext v
  rw [descendedResidualFunctional_equivariant N e ψ w μ hm,hq]
  rfl

local notation "R" => residualZeroSubAction N e ψ w μ hm

theorem residualZeroSubAction_carrier :
    letI : MulAction G M := asMulAction ψ
    (R : Set Q) = fres ⁻¹' {0} := rfl

theorem residualZeroSubAction_closed :
    letI : MulAction G M := asMulAction ψ
    IsClosed (R : Set Q) :=
  isClosed_singleton.preimage (descendedResidualFunctional_continuous N e ψ w μ hm)

/-- Literal inclusion μ⁻¹(0)↪μ_N⁻¹(0) inside the original M. -/
def includeDirectZeroInFirst :
    letI : MulAction G M := asMulAction ψ
    Z → L := by
  letI : MulAction G M := asMulAction ψ
  intro p
  refine ⟨p.val,?_⟩
  change (μ p.val).comp (restrictionIdentityDerivative (C := C) (D := D) N.subtype) = 0
  rw [show μ p.val = 0 from p.property,ContinuousLinearMap.zero_comp]

local notation "incl" => includeDirectZeroInFirst N e ψ w μ hm

private theorem inclGEquivariant :
    letI : MulAction G M := asMulAction ψ
    ∀ (g : G) (p : Z), incl (g • p) = g • incl p :=
  fun _ _ ↦ Subtype.ext rfl

private theorem inclNEquivariant :
    letI : MulAction G M := asMulAction ψ
    ∀ (n : N) (p : Z), incl (n • p) = n • incl p :=
  fun _ _ ↦ Subtype.ext rfl

private theorem inclClosedEmbedding :
    letI : MulAction G M := asMulAction ψ
    IsClosedEmbedding incl := by
  letI : MulAction G M := asMulAction ψ
  have hZ : IsClosed (Z : Set M) := isClosed_singleton.preimage hm.smooth.continuous
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_subtype_val.subtype_mk _) (fun _ _ h ↦ Subtype.ext (congrArg (fun u : L ↦ u.val) h)) ?_
  intro A hA
  have he : incl '' A = Subtype.val ⁻¹' ((Subtype.val : Z → M) '' A) := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,hp,rfl⟩
    · rintro ⟨p,hp,hq⟩
      exact ⟨p,hp,Subtype.ext hq⟩
  rw [he]
  exact (hZ.isClosedMap_subtype_val A hA).preimage continuous_subtype_val

/-- Exact representativewise range identification, using the already
proved residual-zero criterion rather than assuming a quotient atlas. -/
theorem inducedInclusion_range :
    letI : MulAction G M := asMulAction ψ
    range (orbitInduced incl (inclNEquivariant N e ψ w μ hm)) = (R : Set Q) := by
  letI : MulAction G M := asMulAction ψ
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    refine Quotient.inductionOn a ?_
    intro p
    exact (descendedResidualFunctional_zero_iff N e ψ w μ hm (incl p)).mpr p.property
  · refine Quotient.inductionOn q ?_
    intro p h
    have hp : μ p.val = 0 :=
      (descendedResidualFunctional_zero_iff N e ψ w μ hm p).mp h
    let z : Z := ⟨p.val,hp⟩
    exact ⟨qZ z,congrArg qL (Subtype.ext rfl)⟩

/-- The homeomorphism is onto the literal residual-zero subspace, with
the inherited topology from the first quotient. -/
def directZeroFirstQuotientHomeomorph :
    letI : MulAction G M := asMulAction ψ
    FirstOrbitQuotient N Z ≃ₜ R :=
  orbitInducedSubspaceHomeomorph incl (inclNEquivariant N e ψ w μ hm) R
    (inclClosedEmbedding N e ψ w μ hm) (inducedInclusion_range N e ψ w μ hm)

local notation "E₀" => directZeroFirstQuotientHomeomorph N e ψ w μ hm

theorem directZeroFirstQuotientHomeomorph_mk :
    letI : MulAction G M := asMulAction ψ
    ∀ p : Z, (E₀ (qZ p)).val = qL (incl p) :=
  fun _ ↦ rfl

/-- Same element of the actual residual group acts on both sides
of the actual intermediate homeomorphism. -/
theorem directZeroFirstQuotientHomeomorph_equivariant :
    letI : MulAction G M := asMulAction ψ
    letI : MulAction (G ⧸ N) (FirstOrbitQuotient N Z) := residualAction N
    ∀ (g : G ⧸ N) (q : FirstOrbitQuotient N Z), E₀ (g • q) = g • E₀ q := by
  letI : MulAction G M := asMulAction ψ
  letI : MulAction (G ⧸ N) Q := residualAction N
  letI : MulAction (G ⧸ N) (FirstOrbitQuotient N Z) := residualAction N
  intro g q
  obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective g
  refine Quotient.inductionOn q ?_
  intro p
  rw [residualAction_mk]
  apply Subtype.ext
  change (E₀ (qZ (k • p))).val = (QuotientGroup.mk k : G ⧸ N) • (E₀ (qZ p)).val
  rw [directZeroFirstQuotientHomeomorph_mk,directZeroFirstQuotientHomeomorph_mk,
    residualAction_mk]
  exact congrArg qL (inclGEquivariant N e ψ w μ hm k p)

local notation "E₁" => orbitInducedFullHomeomorph E₀
  (directZeroFirstQuotientHomeomorph_equivariant N e ψ w μ hm)

/-- Actual residual-zero double quotient is homeomorphic to the
actual direct original zero quotient, with no smooth form claim. -/
def residualZeroDoubleQuotientHomeomorph :
    letI : MulAction G M := asMulAction ψ
    Quotient (MulAction.orbitRel (G ⧸ N) R) ≃ₜ DirectOrbitQuotient (G := G) Z := by
  letI : MulAction G M := asMulAction ψ
  letI : MulAction (G ⧸ N) (FirstOrbitQuotient N Z) := residualAction N
  exact (E₁).symm.trans (nativeZeroNormalStages ψ w μ hm N)

theorem residualZeroDoubleQuotientHomeomorph_mk :
    letI : MulAction G M := asMulAction ψ
    ∀ p : Z, residualZeroDoubleQuotientHomeomorph N e ψ w μ hm
      (Quotient.mk (MulAction.orbitRel (G ⧸ N) R) (E₀ (qZ p))) =
        Quotient.mk (MulAction.orbitRel G Z) p := by
  letI : MulAction G M := asMulAction ψ
  letI : MulAction (G ⧸ N) (FirstOrbitQuotient N Z) := residualAction N
  intro p
  let mp := Quotient.mk (MulAction.orbitRel (G ⧸ N) (FirstOrbitQuotient N Z)) (qZ p)
  have h : E₁ mp = Quotient.mk (MulAction.orbitRel (G ⧸ N) R) (E₀ (qZ p)) := rfl
  change (nativeZeroNormalStages ψ w μ hm N)
    ((E₁).symm (Quotient.mk (MulAction.orbitRel (G ⧸ N) R) (E₀ (qZ p)))) =
      Quotient.mk (MulAction.orbitRel G Z) p
  rw [← h, Homeomorph.symm_apply_apply]
  rfl

#print axioms residualZeroSubAction_carrier
#print axioms residualZeroSubAction_closed
#print axioms inducedInclusion_range
#print axioms directZeroFirstQuotientHomeomorph_mk
#print axioms directZeroFirstQuotientHomeomorph_equivariant
#print axioms residualZeroDoubleQuotientHomeomorph_mk
end CannasHarness.Smooth.Ch24ActualResidualZeroStages

