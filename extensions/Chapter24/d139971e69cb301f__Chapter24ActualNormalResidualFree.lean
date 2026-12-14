import CannasHarness.Chapter24ActualNormalResidualZeroDoubleQuotient

/-! Cannas §24.3 b010: freeness descends from the actual original zero
fiber to the actual residual zero fiber for a normal subgroup. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualNormalResidualFree

open Ch22OrbitStabilizer Ch24NativeNormalResidualDual Ch24NativeNormalMomentStages
open Ch24ActualResidualZeroStages Chapter24ActualNormalOrbitStages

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

local notation "Z" => nativeFinalLevel ψ w μ hm 0 (fun _ _ ↦ rfl)
local notation "R" => residualZeroSubAction N e ψ w μ hm
local notation "E₀" => directZeroFirstQuotientHomeomorph N e ψ w μ hm
local notation "qZ" => Quotient.mk (MulAction.orbitRel N Z)
local notation "π" => QuotientGroup.mk' N

/-- At the image of an actual representative, every stabilizing
residual element has a lift fixing the same original point. Conversely
every such original stabilizer element fixes the residual point. -/
theorem residualStabilizer_iff_lift :
    letI : MulAction G M := asMulAction ψ
    ∀ (z : Z) (b : G ⧸ N), b • (E₀ (qZ z)) = E₀ (qZ z) ↔
      ∃ g : G, π g = b ∧ ψ.action g z.val = z.val := by
  letI : MulAction G M := asMulAction ψ
  letI : MulAction (G ⧸ N) (FirstOrbitQuotient N Z) := residualAction N
  have he := directZeroFirstQuotientHomeomorph_equivariant N e ψ w μ hm
  intro z b
  constructor
  · intro hb
    have hq : b • qZ z = qZ z := (E₀).injective ((he b (qZ z)).trans hb)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
    rw [residualAction_mk] at hq
    obtain ⟨n, hn⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hq.symm)
    have hfix : (n.val * a) • z = z := (mul_smul n.val a z).trans hn
    have hπ : π n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
    refine ⟨n.val * a, ?_, congrArg (fun x : Z ↦ x.val) hfix⟩
    rw [map_mul,hπ,one_mul]
    rfl
  · rintro ⟨g,hg,hfix⟩
    have hz : g • z = z := Subtype.ext hfix
    calc
      b • (E₀ (qZ z)) = (π g) • (E₀ (qZ z)) := congrArg (· • E₀ (qZ z)) hg.symm
      _ = E₀ ((π g) • qZ z) := (he _ _).symm
      _ = E₀ (qZ z) := congrArg E₀
        ((residualAction_mk N g z).trans (congrArg qZ hz))

/-- The true residual action on its true zero fiber is free whenever
the original action is free on the original zero fiber. No free-action
or regularity hypothesis is imposed on the entire first level. -/
theorem residualZero_free_of_directZero_free
    (hf : ∀ (x : M), μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1) :
    letI : MulAction G M := asMulAction ψ
    ∀ (y : R) (b : G ⧸ N), b • y = y → b = 1 := by
  letI : MulAction G M := asMulAction ψ
  intro y b hb
  obtain ⟨u, rfl⟩ := (E₀).surjective y
  obtain ⟨z, rfl⟩ := Quotient.exists_rep u
  obtain ⟨g,hg,hfix⟩ := (residualStabilizer_iff_lift N e ψ w μ hm z b).mp hb
  have hg₀ := hf z.val z.property g hfix
  simpa only [hg₀,map_one] using hg.symm

#print axioms residualStabilizer_iff_lift
#print axioms residualZero_free_of_directZero_free
end CannasHarness.Smooth.Ch24ActualNormalResidualFree
