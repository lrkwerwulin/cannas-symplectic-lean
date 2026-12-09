import CannasHarness.CodexAIGCChapter27NonzeroNullHeightGerms
import CannasHarness.CodexAIGCChapter27ZeroNormalHeightGerms

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace
open CannasHarness.Smooth.Ch27CriticalHeight

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F P X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [TopologicalSpace X]

/-- Every point of the central level in the given quadratic chart has
the same intrinsic height-side germ, including nonzero normal points. -/
theorem CriticalChart.sidePresent_iff_at_centralLevel
    {h : X → ℝ} {U : Opens X} {rp rm c : ℝ}
    (A : CriticalChart (E := E) (F := F) (P := P) h U rp rm c)
    (x : (U : Set X)) (hx : h x.val = c) (hrp : 0 < rp) (hrm : 0 < rm)
    (he : Subsingleton E ∨ 1 < Module.rank ℝ E)
    (hf : Subsingleton F ∨ 1 < Module.rank ℝ F) (right : Bool) :
    SidePresent h x.val right ↔
      (if right then 1 < Module.rank ℝ E else 1 < Module.rank ℝ F) := by
  by_cases hz : (A.coord x).2.val = 0
  · exact A.sidePresent_iff_at_zeroNormal x hz hrp hrm he hf right
  have hp := A.sidePresent_at_nonzeroNull x hx hz hrp right
  refine ⟨?_,fun _ ↦ hp⟩
  intro hp'
  cases right
  · rcases hf with hf | hf
    · exact (sideAbsent_not_sidePresent (A.sideAbsent_of_zeroRank x hx false hf) hp').elim
    · exact hf
  · rcases he with he | he
    · exact (sideAbsent_not_sidePresent (A.sideAbsent_of_zeroRank x hx true he) hp').elim
    · exact he

theorem CriticalChart.sidePresent_constant_on_centralLevel
    {h : X → ℝ} {U : Opens X} {rp rm c : ℝ}
    (A : CriticalChart (E := E) (F := F) (P := P) h U rp rm c)
    (x y : (U : Set X)) (hx : h x.val = c) (hy : h y.val = c)
    (hrp : 0 < rp) (hrm : 0 < rm)
    (he : Subsingleton E ∨ 1 < Module.rank ℝ E)
    (hf : Subsingleton F ∨ 1 < Module.rank ℝ F) (right : Bool) :
    SidePresent h x.val right ↔ SidePresent h y.val right :=
  (A.sidePresent_iff_at_centralLevel x hx hrp hrm he hf right).trans
    (A.sidePresent_iff_at_centralLevel y hy hrp hrm he hf right).symm

end CannasHarness.Smooth.Ch27QuadraticSlice
