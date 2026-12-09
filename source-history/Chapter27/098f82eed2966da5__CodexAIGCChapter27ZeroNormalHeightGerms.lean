import CannasHarness.CodexAIGCChapter27ZeroNormalHeightSide

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace
open CannasHarness.Smooth.Ch27CriticalHeight

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F P X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [TopologicalSpace X]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem CriticalChart.sideAbsent_of_zeroRank
    {h : X → ℝ} {U : Opens X} {rp rm c : ℝ}
    (A : CriticalChart (E := E) (F := F) (P := P) h U rp rm c)
    (x : (U : Set X)) (hx : h x.val = c) (right : Bool)
    (hzero : if right then Subsingleton E else Subsingleton F) :
    SideAbsent h x.val right := by
  refine ⟨U,U.isOpen,x.property,Set.disjoint_left.mpr ?_⟩
  rintro t ⟨y,hy,rfl⟩ ht
  let y' : (U : Set X) := ⟨y,hy⟩
  have hq : h y = c + (‖(A.coord y').2.val.1‖^2-‖(A.coord y').2.val.2‖^2) :=
    A.height_eq y'
  cases right
  · letI : Subsingleton F := hzero
    have hF : (A.coord y').2.val.2 = 0 := Subsingleton.elim _ _
    rw [hF,norm_zero] at hq
    change h y < h x.val at ht
    nlinarith only [hq,ht,hx,sq_nonneg ‖(A.coord y').2.val.1‖]
  · letI : Subsingleton E := hzero
    have hE : (A.coord y').2.val.1 = 0 := Subsingleton.elim _ _
    rw [hE,norm_zero] at hq
    change h x.val < h y at ht
    nlinarith only [hq,ht,hx,sq_nonneg ‖(A.coord y').2.val.2‖]

/-- Exact intrinsic germ classification at zero normal coordinate. -/
theorem CriticalChart.sidePresent_iff_at_zeroNormal
    {h : X → ℝ} {U : Opens X} {rp rm c : ℝ}
    (A : CriticalChart (E := E) (F := F) (P := P) h U rp rm c)
    (x : (U : Set X)) (hx : (A.coord x).2.val = 0) (hrp : 0 < rp) (hrm : 0 < rm)
    (he : Subsingleton E ∨ 1 < Module.rank ℝ E)
    (hf : Subsingleton F ∨ 1 < Module.rank ℝ F) (right : Bool) :
    SidePresent h x.val right ↔
      (if right then 1 < Module.rank ℝ E else 1 < Module.rank ℝ F) := by
  have hc : h x.val = c := by rw [A.height_eq x,hx]; simp [quadraticHeight]
  refine ⟨?_,A.sidePresent_at_zeroNormal x hx hrp hrm right⟩
  intro hp
  cases right
  · rcases hf with hz | hr
    · exact (sideAbsent_not_sidePresent (A.sideAbsent_of_zeroRank x hc false hz) hp).elim
    · exact hr
  · rcases he with hz | hr
    · exact (sideAbsent_not_sidePresent (A.sideAbsent_of_zeroRank x hc true hz) hp).elim
    · exact hr

end CannasHarness.Smooth.Ch27QuadraticSlice
