import CannasHarness.CodexAIGCChapter27BoxCriticalChart
import CannasHarness.CodexAIGCChapter27LocalHeightModels

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch27FlattenedLocalHeightModel
open Ch27BoxCriticalChart Ch27CriticalHeight Ch27SignedChartTransfer

variable {X E P N : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- A genuine signed chart with each sign rank zero or greater than one
supplies the already verified local input for global connectedness. -/
theorem localHeightModelAt_of_signed_height (f : X → ℝ) (x : X) (u : E)
    (a : OpenPartialHomeomorph X (E × P × N)) (hx : x ∈ a.source)
    (ha : a x = (u,0,0))
    (hheight : ∀ y ∈ a.target, f (a.symm y) - f x = signedHeight y.2)
    (hP : Subsingleton P ∨ 1 < Module.rank ℝ P)
    (hN : Subsingleton N ∨ 1 < Module.rank ℝ N) :
    LocalHeightModelAt f x := by
  obtain ⟨U,r,rp,rn,hU,_,_,hrp,hrn,⟨A⟩⟩ :=
    exists_cofinal_criticalChart_of_signed_height f x u a hx ha hheight univ Filter.univ_mem
  exact Ch27CriticalHeight.CriticalChart.localHeightModelAt A ⟨x,hU⟩ hrp hrn hP hN

end CannasHarness.Smooth.Ch27FlattenedLocalHeightModel
