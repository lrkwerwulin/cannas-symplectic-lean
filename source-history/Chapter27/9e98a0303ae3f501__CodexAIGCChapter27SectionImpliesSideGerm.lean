import CannasHarness.CodexAIGCChapter27CriticalHeightGerm
import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option autoImplicit false
set_option warningAsError true
open Set

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X : Type*} [TopologicalSpace X]

/-- A continuous partial height section through a point produces its
intrinsic one-sided height germ whenever its domain contains that band. -/
theorem sidePresent_of_continuous_section {h : X → ℝ} {x : X} {D : Set ℝ}
    (z : D) (hz : z.val = h x) (s : D → X) (hs : Continuous s)
    (hbase : s z = x) (hsec : ∀ t : D, h (s t) = t.val)
    (right : Bool) {a : ℝ} (ha : 0 < a)
    (hD : signedBand (h x) a right ⊆ D) :
    SidePresent h x right := by
  intro U hU hx
  have hOpen := hU.preimage hs
  have hzU : z ∈ s ⁻¹' U := by simpa only [mem_preimage,hbase] using hx
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hOpen z hzU
  refine ⟨min a r,lt_min ha hr,?_⟩
  intro t ht
  have hma := min_le_left a r
  have hmr := min_le_right a r
  have htD : t ∈ D := hD (by
    cases right
    · change h x - min a r < t ∧ t < h x at ht
      exact ⟨by linarith only [ht.1,hma],ht.2⟩
    · change h x < t ∧ t < h x + min a r at ht
      exact ⟨ht.1,by linarith only [ht.2,hma]⟩)
  let t' : D := ⟨t,htD⟩
  have htBall : t' ∈ Metric.ball z r := by
    change dist t z.val < r
    rw [hz,Real.dist_eq,abs_lt]
    cases right
    · change h x - min a r < t ∧ t < h x at ht
      constructor <;> linarith only [ht.1,ht.2,hmr,hr]
    · change h x < t ∧ t < h x + min a r at ht
      constructor <;> linarith only [ht.1,ht.2,hmr,hr]
  exact ⟨s t',hrU htBall,hsec t'⟩

end CannasHarness.Smooth.Ch27CriticalHeight
