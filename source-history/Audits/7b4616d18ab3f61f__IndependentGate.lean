import CannasHarness.Chapter30ActualToricRegularStabilizerFree

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ToricRegularFreeness.Raw
open CannasHarness.Chapter29StandardCircleProductManifold
local notation "DD" => CircleProductModel (Fin 2)
local notation "GG" => (Fin 2→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "E4" => RealCoordinates 4
local instance rawRegularToricAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace (Fin 2)
variable {M : Type} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (RealCoordinates 4) M] [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ M]

/-- In rank two and original dimension four, actual fixedness
at a regular point is exactly membership in the whole original
ineffective kernel. No separate finite stabilizer is input. -/
theorem raw_original_regular_rank_two_fixes_iff_fixes_every_point
    (ψ : SmoothAction DD GG E4 M) (w : SymplecticForm E4 M) (f : M→TD)
    (hm : IsMomentMap ψ w f) (p : M)
    (hR : Surjective (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,TD) f p : E4→L[ℝ]TD)) (g : GG) :
    ψ.action g p=p ↔ ∀ q : M,ψ.action g q=q :=
  ⟨fun hp=>actual_toric_regular_original_stabilizer_fixes_all (I:=Fin 2) (n:=2) f hm p rfl hR g hp,
    fun h=>h p⟩

/-- The original point stabilizer in the effective book scope
has only the literal identity element. Single orbit of the
whole level is not used. -/
theorem raw_original_effective_rank_two_regular_free
    (ψ : SmoothAction DD GG E4 M) (w : SymplecticForm E4 M) (f : M→TD)
    (hm : IsMomentMap ψ w f) (p : M)
    (hR : Surjective (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,TD) f p : E4→L[ℝ]TD))
    (hEff : ∀ g : GG,(∀ q : M,ψ.action g q=q)→g=1)
    (g : GG) (hg : ψ.action g p=p) : g=1 := by
  have hs := actual_toric_effective_regular_original_stabilizer_eq_bot (I:=Fin 2) (n:=2)
    f hm p rfl hR hEff
  have hg' : g∈ψ.stabilizer p := hg
  rw [hs] at hg'
  exact Subgroup.mem_bot.mp hg'

#print axioms raw_original_regular_rank_two_fixes_iff_fixes_every_point
#print axioms raw_original_effective_rank_two_regular_free
end CannasHarness.Smooth.Ch30ToricRegularFreeness.Raw
