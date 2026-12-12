import CannasHarness.Chapter28HeightIntervalReachability

/-! An elementary GLOBAL height-injectivity theorem. Compactness gives
an actual global minimum. Local interval inverse branches then make
monotone-section reachability clopen, and native lift uniqueness proves
global injectivity. No connected-fiber, covering, or classification
hypothesis occurs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology
namespace CannasHarness.Chapter28CompactHeightInjectivity
open CannasHarness.Chapter28HeightIntervalReachability
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Monotone-height reachability from an actual global minimum is
locally saturated in either direction of every genuine interval chart. -/
theorem heightReach_isClopen (h : X → ℝ) (p : X) (hmin : ∀ q : X, h p ≤ h q)
    (hc : ∀ x : X, Nonempty (HeightChartAt h x)) : IsClopen {x | HeightReach h p x} := by
  have hl := heightChart_locallyInjective h hc
  have ho : IsOpen {x | HeightReach h p x} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨C⟩ := hc x
    exact mem_of_superset (C.open_U.mem_nhds C.center)
      (fun z hz ↦ heightReach_between_chart h p x hmin hl C C.center hz hx)
  have hn : IsOpen {x | ¬ HeightReach h p x} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨C⟩ := hc x
    refine mem_of_superset (C.open_U.mem_nhds C.center) ?_
    intro y hy hRy
    exact hx (heightReach_between_chart h p x hmin hl C hy C.center hRy)
  refine ⟨?_,ho⟩
  rw [← isOpen_compl_iff]
  exact hn

/-- On a preconnected Hausdorff space, genuine local interval-height
charts and one attained global minimum already force global height
injectivity. No compactness or fiber connectedness is needed here. -/
theorem height_injective_of_attained_minimum [PreconnectedSpace X]
    (h : X → ℝ) (p : X) (hmin : ∀ q : X, h p ≤ h q)
    (hc : ∀ x : X, Nonempty (HeightChartAt h x)) : Function.Injective h := by
  have hR : {x | HeightReach h p x} = univ :=
    (heightReach_isClopen h p hmin hc).eq_univ ⟨p,heightReach_self h p⟩
  have hall (x : X) : HeightReach h p x := by
    have hx : x ∈ {x | HeightReach h p x} := hR.symm ▸ mem_univ x
    exact hx
  have hl := heightChart_locallyInjective h hc
  intro x y he
  obtain ⟨s,hs,hsp,hhs,hsx⟩ := hall x
  obtain ⟨t,ht,htp,hht,hty⟩ := hall y
  have hs' : ContinuousOn s (Icc (h p) (h y)) := by simpa only [he] using hs
  have hhs' : ∀ u ∈ Icc (h p) (h y), h (s u) = u := by simpa only [he] using hhs
  have hsx' : s (h y) = x := by simpa only [he] using hsx
  have hst : EqOn s t (Icc (h p) (h y)) :=
    height_lift_unique hl hs' ht hhs' hht ⟨le_rfl,hmin y⟩ (hsp.trans htp.symm)
  exact hsx'.symm.trans ((hst ⟨hmin y,le_rfl⟩).trans hty)

/-- The compact connected Hausdorff global theorem, with the minimum
itself obtained from continuity and compactness. -/
theorem compact_height_injective [CompactSpace X] [PreconnectedSpace X]
    (h : X → ℝ) (hh : Continuous h)
    (hc : ∀ x : X, Nonempty (HeightChartAt h x)) : Function.Injective h := by
  intro x y he
  letI : Nonempty X := ⟨x⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hh.continuousOn
  exact height_injective_of_attained_minimum h p (fun q ↦ hp (mem_univ q)) hc he

omit [T2Space X] in
/-- Convert literal original open-subset/homeomorphic-interval charts
into inverse-branch data. No original topology is transported or changed. -/
theorem heightChartAt_of_homeomorph (h : X → ℝ) (x : X)
    (U : Set X) (hU : IsOpen U) (hx : x ∈ U) (J : Set ℝ) (hJ : J.OrdConnected)
    (e : U ≃ₜ J) (he : ∀ q : U, (e q : ℝ) = h q.val) :
    Nonempty (HeightChartAt h x) := by
  classical
  let τ : ℝ → X := fun t ↦ if ht : t ∈ J then (e.symm ⟨t,ht⟩).val else x
  have hτ : ContinuousOn τ J := by
    rw [continuousOn_iff_continuous_restrict]
    have hfun : (fun t : J ↦ τ t.val) = fun t : J ↦ (e.symm t).val := by
      funext t
      simp only [τ,dif_pos t.property]
    change Continuous (fun t : J ↦ τ t.val)
    rw [hfun]
    exact continuous_subtype_val.comp e.symm.continuous
  have hMem (q : X) (hq : q ∈ U) : h q ∈ J := by
    rw [← he ⟨q,hq⟩]
    exact (e ⟨q,hq⟩).property
  refine ⟨⟨U,hU,hx,J,hJ,τ,hτ,hMem,?_,?_⟩⟩
  · intro t ht
    dsimp [τ]
    rw [dif_pos ht]
    have hh := he (e.symm ⟨t,ht⟩)
    rw [e.apply_symm_apply] at hh
    exact hh.symm
  · intro q hq
    dsimp [τ]
    rw [dif_pos (hMem q hq)]
    have heq : (⟨h q,hMem q hq⟩ : J) = e ⟨q,hq⟩ := Subtype.ext (he ⟨q,hq⟩).symm
    rw [heq,e.symm_apply_apply]

/-- Exact global form suited to an ORIGINAL orbit/component quotient:
actual open-subset homeomorphisms to order-connected real subsets imply
height injectivity. This does NOT assume that any original height
fiber is already connected or a singleton. -/
theorem compact_height_injective_of_open_interval_charts [CompactSpace X] [PreconnectedSpace X]
    (h : X → ℝ) (hh : Continuous h)
    (hc : ∀ x : X, ∃ (U : Set X) (J : Set ℝ), IsOpen U ∧ x ∈ U ∧ J.OrdConnected ∧
      ∃ e : U ≃ₜ J, ∀ q : U, (e q : ℝ) = h q.val) : Function.Injective h := by
  apply compact_height_injective h hh
  intro x
  obtain ⟨U,J,hU,hx,hJ,e,he⟩ := hc x
  exact heightChartAt_of_homeomorph h x U hU hx J hJ e he

end CannasHarness.Chapter28CompactHeightInjectivity
