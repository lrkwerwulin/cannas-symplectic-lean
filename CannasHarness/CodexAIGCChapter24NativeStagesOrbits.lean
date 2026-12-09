import CannasHarness.CodexAIGCChapter24NativeStagesFree
import CannasHarness.CodexAIGCUnnumbered24ProductMoment
import CannasHarness.CodexAIGCUnnumbered24ProductReduction

/-! Cannas §24.3, printed p.149, PDF p.157:b009(b). The natural comparison of the literal staged and direct orbit quotients, as sets. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth
open Ch24ProductMoment

variable {D₁ G₁ D₂ G₂ E M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁] [LieGroup 𝓘(ℝ,D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ,D₂) ∞ G₂]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local instance : ChartedSpace (D₁ × D₂) (G₁ × G₂) :=
  (inferInstance : ChartedSpace (ModelProd D₁ D₂) (G₁ × G₂))

section
variable {ψ : SmoothAction (D₁ × D₂) (G₁ × G₂) E M} {w : SymplecticForm E M}
    {μ : M → (D₁ × D₂) →L[ℝ] ℝ} (h : IsMomentMap ψ w μ)
    (h₁ : IsMomentMap (firstAction ψ) w (firstMoment μ))

local notation "B" => ProductReductionFirstQuotient h₁
local notation "ν" => productReductionSecondMoment h₁ (secondMoment_crossInvariant h)
local notation "Z" => {p : M // μ p = 0}
local notation "S" => {b : B // ν b = 0}
local notation "comm" => (fun a b p => (factorActions_commute ψ a b p).symm)
local notation "A" => productReductionResidualMulAction h₁ (firstMoment_crossInvariant h) comm

def stagedLevelProjection (z : Z) : S :=
  ⟨productReductionFirstProjection h₁ ⟨z.val,(productMoment_eq_zero_iff μ z.val).1 z.property |>.1⟩,
    (productMoment_eq_zero_iff μ z.val).1 z.property |>.2⟩

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
theorem stagedLevelProjection_surjective : Function.Surjective (stagedLevelProjection h h₁) := by
  intro b
  obtain ⟨z,hz⟩ := Quotient.mk_surjective b.val
  have hν : secondMoment μ z.val = 0 := by
    change ν (Quotient.mk (productReductionFirstSetoid h₁) z) = 0
    rw [hz]
    exact b.property
  exact ⟨⟨z.val,(productMoment_eq_zero_iff μ z.val).2 ⟨z.property,hν⟩⟩,Subtype.ext hz⟩

@[implicit_reducible] def stagedZeroLevelAction : MulAction G₂ S := by
  letI : MulAction G₂ B := A
  refine {
    smul := fun g b => ⟨g • b.val, ?_⟩
    one_smul := fun b => Subtype.ext (one_smul G₂ b.val)
    mul_smul := fun g k b => Subtype.ext (mul_smul g k b.val) }
  obtain ⟨b,hb⟩ := b
  obtain ⟨z,rfl⟩ := Quotient.mk_surjective b
  change secondMoment μ (ψ.action (1,g) z.val) = 0
  change secondMoment μ z.val = 0 at hb
  ext v
  change μ (ψ.action (1,g) z.val) (0,v) = 0
  rw [h.equivariant, show ((1 : G₁),g)⁻¹ = (1,g⁻¹) by simp, adjointAtOne_prod,
    adjointAtOne_zero]
  exact DFunLike.congr_fun hb _

local notation "R" => MulAction.orbitRel (G₁ × G₂) Z
local notation "T" => MulAction.orbitRel G₂ S

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
theorem stagedLevelProjection_orbit_iff (x y : Z) :
    letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
    letI : MulAction G₂ S := stagedZeroLevelAction h h₁
    T (stagedLevelProjection h h₁ x) (stagedLevelProjection h h₁ y) ↔ R x y := by
  letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
  letI : MulAction G₂ S := stagedZeroLevelAction h h₁
  change T (stagedLevelProjection h h₁ x) (stagedLevelProjection h h₁ y) ↔ R x y
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨g,hg⟩
    have he := congrArg Subtype.val hg
    letI : MulAction G₁ (ProductReductionFirstLevel (firstMoment μ)) := zeroLevelAction h₁
    have ha := Quotient.exact he.symm
    obtain ⟨a,ha⟩ := MulAction.orbitRel_apply.mp ha
    have hv := congrArg Subtype.val ha
    change ψ.action (a,1) (ψ.action (1,g) y.val) = x.val at hv
    refine ⟨(a,g),Subtype.ext ?_⟩
    rw [← ψ.mul] at hv
    change ψ.action (a,g) y.val = x.val
    simpa using hv
  · rintro ⟨⟨a,g⟩,hg⟩
    have hv := congrArg Subtype.val hg
    change ψ.action (a,g) y.val = x.val at hv
    refine ⟨g,Subtype.ext ?_⟩
    apply Eq.symm
    apply Quotient.sound
    letI : MulAction G₁ (ProductReductionFirstLevel (firstMoment μ)) := zeroLevelAction h₁
    apply MulAction.orbitRel_apply.mpr
    refine ⟨a,Subtype.ext ?_⟩
    change ψ.action (a,1) (ψ.action (1,g) y.val) = x.val
    rw [← ψ.mul]
    simpa using hv

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
/-- The canonical map (direct quotient → staged quotient) and its inverse
at the point-set level. The equivalence is independent of freeness. -/
def stagedOrbitEquiv :
    letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
    letI : MulAction G₂ S := stagedZeroLevelAction h h₁
    Quotient R ≃ Quotient T := by
  letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
  letI : MulAction G₂ S := stagedZeroLevelAction h h₁
  change Quotient R ≃ Quotient T
  have hr := stagedLevelProjection_orbit_iff h h₁
  let f : Quotient R → Quotient T := Quotient.map (stagedLevelProjection h h₁)
    (fun x y hxy => (hr x y).2 hxy)
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective b
    exact Quotient.sound ((hr x y).1 (Quotient.exact hab))
  · intro a
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective a
    obtain ⟨x,hx⟩ := stagedLevelProjection_surjective h h₁ b
    refine ⟨Quotient.mk R x,?_⟩
    change Quotient.mk T (stagedLevelProjection h h₁ x) = Quotient.mk T b
    rw [hx]

omit [FiniteDimensional ℝ D₁] [FiniteDimensional ℝ D₂] in
theorem stagedOrbitEquiv_mk (x : Z) :
    letI : MulAction (G₁ × G₂) Z := zeroLevelAction h
    letI : MulAction G₂ S := stagedZeroLevelAction h h₁
    stagedOrbitEquiv h h₁ (Quotient.mk R x) =
      Quotient.mk T (stagedLevelProjection h h₁ x) := rfl

#print axioms stagedLevelProjection_surjective
#print axioms stagedZeroLevelAction
#print axioms stagedLevelProjection_orbit_iff
#print axioms stagedOrbitEquiv
#print axioms stagedOrbitEquiv_mk

end
end CannasHarness.Smooth
