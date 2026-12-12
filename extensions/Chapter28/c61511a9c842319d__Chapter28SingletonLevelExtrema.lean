import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.Clopen

/-! A local extremum with a SINGLETON whole level is global on a connected
space. This is an elementary clopen argument, not a Morse-theoretic or
connected-level assumption. The whole singleton level is used explicitly. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
namespace CannasHarness.Chapter28SingletonLevelExtrema
variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

/-- A local maximum whose entire level consists of its center is global.
No compactness, manifold structure, local injectivity or other level
connectedness is needed. -/
theorem global_max_of_local_max_singleton_level (H : X → ℝ) (hH : Continuous H)
    (p : X) (hp : IsLocalMax H p) (hs : ∀ q : X, H q = H p → q = p) :
    ∀ q : X, H q ≤ H p := by
  let C : Set X := {q | H q ≤ H p}
  have hc : IsClosed C := isClosed_le hH continuous_const
  have ho : IsOpen C := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    change H q ≤ H p at hq
    rcases lt_or_eq_of_le hq with hlt|he
    · exact Filter.mem_of_superset ((isOpen_lt hH continuous_const).mem_nhds hlt)
        (fun x hz ↦ show H x ≤ H p from le_of_lt hz)
    · have hqp := hs q he
      subst q
      exact hp
  have he : C = univ := (IsClopen.eq_univ ⟨hc,ho⟩ ⟨p,show H p ≤ H p from le_rfl⟩)
  intro q
  have hq : q ∈ C := by rw [he]; trivial
  exact hq

/-- The analogous local minimum statement, with the actual whole
singleton level retained rather than an isolation-only hypothesis. -/
theorem global_min_of_local_min_singleton_level (H : X → ℝ) (hH : Continuous H)
    (p : X) (hp : IsLocalMin H p) (hs : ∀ q : X, H q = H p → q = p) :
    ∀ q : X, H p ≤ H q := by
  have hp' : IsLocalMax (fun q ↦ -H q) p := by
    filter_upwards [hp] with q hq
    exact neg_le_neg hq
  have hh := global_max_of_local_max_singleton_level (fun q ↦ -H q) hH.neg p hp'
    (fun q he ↦ hs q (neg_injective he))
  intro q
  exact neg_le_neg_iff.mp (hh q)

end CannasHarness.Chapter28SingletonLevelExtrema
