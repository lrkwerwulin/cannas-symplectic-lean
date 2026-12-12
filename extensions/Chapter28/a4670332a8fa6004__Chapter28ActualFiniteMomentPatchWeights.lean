import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter28ActualFiniteMomentPatchWeights
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

/-- A genuine finite smooth partition for the same ambient open
cover of the relative moment domain. The SUPPORTED, not pointwise
nonzero, condition is essential for extension by zero near a seam. -/
structure ActualFiniteMomentPatchWeights (S : Set E) (U : I→Set E) where
  weight : I→E→ℝ
  smooth : ∀ k, ContDiff ℝ ∞ (weight k)
  nonneg : ∀ k x,0≤weight k x
  subordinate : ∀k,tsupport (weight k)⊆U k
  one_on : ∀ x∈S, ∑ k,weight k x=1

theorem exists_actual_finite_moment_patch_weights [FiniteDimensional ℝ E]
    (S : Set E) (hS : IsClosed S) (U : I→Set E) (hU : ∀ i,IsOpen (U i))
    (hCover : S⊆⋃ i,U i) :
    Nonempty (ActualFiniteMomentPatchWeights S U) := by
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I:=𝓘(ℝ,E)) hS U hU hCover
  refine ⟨⟨fun k=>ρ k,fun k=>contMDiff_iff_contDiff.mp (ρ k).contMDiff,
    fun k x=>ρ.nonneg k x,hρ,?_⟩⟩
  intro x hx
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx

theorem ActualFiniteMomentPatchWeights.eq_zero_off_tsupport {S : Set E} {U : I→Set E}
    (ρ : ActualFiniteMomentPatchWeights S U) (k : I) {x : E} (hx : x∉tsupport (ρ.weight k)) :
    ρ.weight k x=0 := by
  by_contra! h
  exact hx (subset_closure h)

theorem ActualFiniteMomentPatchWeights.eq_zero_off_patch {S : Set E} {U : I→Set E}
    (ρ : ActualFiniteMomentPatchWeights S U) (k : I) {x : E} (hx : x∉U k) :
    ρ.weight k x=0 :=
  ρ.eq_zero_off_tsupport k (fun h => hx (ρ.subordinate k h))

end CannasHarness.Chapter28ActualFiniteMomentPatchWeights
