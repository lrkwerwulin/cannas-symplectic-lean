import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Piecewise

/-! Monotone height-section reachability. A genuine interval inverse
chart, not a global connected-fiber or injectivity premise, propagates
reachability. This is a fresh proof, not claimed recovery of the missing
historical height-chart source. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology
namespace CannasHarness.Chapter28HeightIntervalReachability
variable {X : Type*} [TopologicalSpace X]

/-- Actual local inverse-height chart data. The real interval can be
open, half-open, closed or a singleton. Global injectivity is NOT a field. -/
structure HeightChartAt (h : X → ℝ) (x : X) where
  U : Set X
  open_U : IsOpen U
  center : x ∈ U
  J : Set ℝ
  interval : J.OrdConnected
  branch : ℝ → X
  continuous_branch : ContinuousOn branch J
  height_mem : ∀ q ∈ U, h q ∈ J
  right_inverse : ∀ t ∈ J, h (branch t) = t
  left_inverse : ∀ q ∈ U, branch (h q) = q

/-- A literal continuous lift of the height interval from the chosen
minimum point p to x, with its endpoint recorded. -/
def HeightReach (h : X → ℝ) (p x : X) : Prop :=
  ∃ s : ℝ → X, ContinuousOn s (Icc (h p) (h x)) ∧ s (h p) = p ∧
    (∀ t ∈ Icc (h p) (h x), h (s t) = t) ∧ s (h x) = x

/-- Local height inverse charts give actual local injectivity. -/
theorem heightChart_locallyInjective (h : X → ℝ)
    (hc : ∀ x : X, Nonempty (HeightChartAt h x)) : IsLocallyInjective h := by
  intro x
  obtain ⟨C⟩ := hc x
  refine ⟨C.U,C.open_U,C.center,?_⟩
  intro y hy z hz he
  exact (C.left_inverse y hy).symm.trans ((congrArg C.branch he).trans (C.left_inverse z hz))

/-- Actual locally-injective-height lifts agree on a connected real
interval if they agree at one point. Native Mathlib equal-locus rigidity
is reused, rather than assuming unique continuation of arbitrary maps. -/
theorem height_lift_unique [T2Space X] {h : X → ℝ} (hl : IsLocallyInjective h)
    {a b : ℝ} {s t : ℝ → X} (hs : ContinuousOn s (Icc a b))
    (ht : ContinuousOn t (Icc a b))
    (hhs : ∀ u ∈ Icc a b, h (s u) = u) (hht : ∀ u ∈ Icc a b, h (t u) = u)
    {v : ℝ} (hv : v ∈ Icc a b) (he : s v = t v) : EqOn s t (Icc a b) := by
  exact (T2Space.isSeparatedMap h).eqOn_of_comp_eqOn hl isPreconnected_Icc hs ht
    (fun u hu ↦ (hhs u hu).trans (hht u hu).symm) hv he

/-- Constant lift of the degenerate height interval starts reachability. -/
theorem heightReach_self (h : X → ℝ) (p : X) : HeightReach h p p := by
  refine ⟨fun _ ↦ p,continuousOn_const,rfl,?_,rfl⟩
  intro t ht
  exact le_antisymm ht.1 ht.2

/-- Restrict or concatenate an already constructed monotone section
with one genuine local interval branch. No connectedness of a height
fiber is supplied or used. -/
theorem heightReach_between_chart [T2Space X] (h : X → ℝ) (p x : X)
    (hmin : ∀ q : X, h p ≤ h q) (hl : IsLocallyInjective h)
    (C : HeightChartAt h x) {y z : X} (hy : y ∈ C.U) (hz : z ∈ C.U)
    (hr : HeightReach h p y) : HeightReach h p z := by
  classical
  obtain ⟨s,hs,hsp,hhs,hsy⟩ := hr
  have hJhy : h y ∈ C.J := C.height_mem y hy
  have hJhz : h z ∈ C.J := C.height_mem z hz
  by_cases hzy : h z ≤ h y
  · have hsub : Icc (h p) (h z) ⊆ Icc (h p) (h y) :=
      fun _ ht ↦ ⟨ht.1,ht.2.trans hzy⟩
    have hsub' : Icc (h z) (h y) ⊆ Icc (h p) (h y) :=
      fun _ ht ↦ ⟨(hmin z).trans ht.1,ht.2⟩
    have hsubJ : Icc (h z) (h y) ⊆ C.J := C.interval.out hJhz hJhy
    have he : EqOn s C.branch (Icc (h z) (h y)) :=
      height_lift_unique hl (hs.mono hsub') (C.continuous_branch.mono hsubJ)
        (fun t ht ↦ hhs t (hsub' ht)) (fun t ht ↦ C.right_inverse t (hsubJ ht))
        ⟨hzy,le_rfl⟩ (hsy.trans (C.left_inverse y hy).symm)
    refine ⟨s,hs.mono hsub,hsp,fun t ht ↦ hhs t (hsub ht),?_⟩
    exact (he ⟨le_rfl,hzy⟩).trans (C.left_inverse z hz)
  · have hyz : h y ≤ h z := (lt_of_not_ge hzy).le
    let t : ℝ → X := fun a ↦ if a ≤ h y then s a else C.branch a
    have hB : Icc (h y) (h z) ⊆ C.J := C.interval.out hJhy hJhz
    have ht₁ : ContinuousOn t (Icc (h p) (h y)) := hs.congr (fun a ha ↦ by
      dsimp [t]
      rw [if_pos ha.2])
    have ht₂ : ContinuousOn t (Icc (h y) (h z)) :=
      (C.continuous_branch.mono hB).congr (fun a ha ↦ by
        dsimp [t]
        by_cases hay : a ≤ h y
        · have heq : a = h y := le_antisymm hay ha.1
          rw [if_pos hay,heq,hsy,C.left_inverse y hy]
        · rw [if_neg hay])
    have hUnion : Icc (h p) (h y) ∪ Icc (h y) (h z) = Icc (h p) (h z) := by
      ext a
      constructor
      · rintro (ha|ha)
        · exact ⟨ha.1,ha.2.trans hyz⟩
        · exact ⟨(hmin y).trans ha.1,ha.2⟩
      · intro ha
        by_cases hay : a ≤ h y
        · exact Or.inl ⟨ha.1,hay⟩
        · exact Or.inr ⟨(lt_of_not_ge hay).le,ha.2⟩
    have ht : ContinuousOn t (Icc (h p) (h z)) := by
      rw [← hUnion]
      exact ht₁.union_of_isClosed ht₂ isClosed_Icc isClosed_Icc
    refine ⟨t,ht,?_,?_,?_⟩
    · dsimp [t]
      rw [if_pos (hmin y),hsp]
    · intro a ha
      dsimp [t]
      by_cases hay : a ≤ h y
      · rw [if_pos hay]
        exact hhs a ⟨ha.1,hay⟩
      · rw [if_neg hay]
        exact C.right_inverse a (hB ⟨(lt_of_not_ge hay).le,ha.2⟩)
    · dsimp [t]
      rw [if_neg hzy,C.left_inverse z hz]

end CannasHarness.Chapter28HeightIntervalReachability
