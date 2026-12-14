import CannasHarness.Chapter24ActualSecondWindowOrbitAtlas

/-! The literal second residual orbit quotient is Hausdorff. The
proper graph gives its closed diagonal through the genuine open
quotient map. No compactness of the level, or countability. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSecondWindowOrbitHausdorff
open Ch24NativeNormalResidualDual Ch24ActualSecondWindowLevel Ch24ActualSecondWindowResidualAction
open Ch24ActualSecondWindowOrbitAtlas Ch24ActualOrbitPatchProjection

variable {C D E H G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [N.Normal] [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  [ChartedSpace H (G ⧸ N)] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D H) (hN : IsClosed (N : Set G))
  (hψ : ψ.IsSymplectic w)

local notation "P" => NativeSecondWindowLevel ψ w μ hm N e
local notation "Q₂" => NativeSecondWindowOrbitQuotient ψ w μ hm N e hN hψ
local notation "A₂" => actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
local notation "δ" => actualSecondWindowResidualSmoothAction ψ w μ hm N e hN hψ
local notation "q₂" => actualSecondWindowOrbitProjection ψ w μ hm N e hN hψ

/-- The preimage of the literal quotient diagonal is the range of
the genuine previously proved proper action graph. -/
theorem actual_secondWindowOrbitQuotient_t2 : T2Space Q₂ := by
  letI := A₂
  have hq := actual_secondWindowOrbitProjection_openQuotient ψ w μ hm N e hN hψ
  let D : P × P → Q₂ × Q₂ := Prod.map q₂ q₂
  have hD : IsOpenQuotientMap D := hq.prodMap hq
  let r : (G ⧸ N) × P → P × P := fun z ↦ ((δ).action z.1 z.2,z.2)
  have hr : IsProperMap r := actual_secondWindowResidualAction_proper ψ w μ hm N e hN hψ
  have hClosed : IsClosed (range r) := hr.isClosedMap.isClosed_range
  have he : D ⁻¹' diagonal Q₂ = range r := by
    ext z
    rcases z with ⟨x,y⟩
    change (q₂ x,q₂ y) ∈ diagonal Q₂ ↔ (x,y) ∈ range r
    constructor
    · intro h
      have hxy : q₂ x = q₂ y := h
      obtain ⟨g,hg⟩ := (nativeActionOrbitProjection_eq_iff δ x y).mp hxy
      exact ⟨(g,y),Prod.ext hg rfl⟩
    · rintro ⟨⟨g,w₀⟩,h⟩
      have hy : w₀ = y := congrArg Prod.snd h
      have hx : (δ).action g w₀ = x := congrArg Prod.fst h
      exact (nativeActionOrbitProjection_eq_iff δ x y).mpr
        ⟨g,(congrArg ((δ).action g) hy.symm).trans hx⟩
  rw [t2_iff_isClosed_diagonal,← hD.isQuotientMap.isClosed_preimage,he]
  exact hClosed

#print axioms actual_secondWindowOrbitQuotient_t2
end CannasHarness.Smooth.Ch24ActualSecondWindowOrbitHausdorff
