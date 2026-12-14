import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Cannas §24.2, printed p.147 b010. Derive, rather than assume,
independence of the actual last-position coordinate, and give the
local scope in which that implication is valid. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Filter
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch24ActualCyclic

abbrev Coordinates (E : Type*) := (E × ℝ) × (E × ℝ)

def insertPosition {E : Type*} (r : E × E) (a c : ℝ) : Coordinates E :=
  ((r.1,a),(r.2,c))

def retain {E : Type*} (z : Coordinates E) : E × E := (z.1.1,z.2.1)

def verticalFiber {E : Type*} (U : Set (Coordinates E)) (r : E × E) (c : ℝ) : Set ℝ :=
  {a | insertPosition r a c ∈ U}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def positionDirection : Coordinates E := ((0,1),(0,0))

theorem insertPosition_hasDerivAt (r : E × E) (a c : ℝ) :
    HasDerivAt (fun b => insertPosition r b c) (positionDirection : Coordinates E) a :=
  ((hasDerivAt_const a r.1).prodMk (hasDerivAt_id' a)).prodMk
    ((hasDerivAt_const a r.2).prodMk (hasDerivAt_const a c))

theorem verticalFiber_open {U : Set (Coordinates E)} (hU : IsOpen U) (r : E × E) (c : ℝ) :
    IsOpen (verticalFiber U r c) :=
  hU.preimage (continuous_iff_continuousAt.mpr fun a => (insertPosition_hasDerivAt r a c).continuousAt)

theorem cyclic_const_on_verticalFiber {U : Set (Coordinates E)} (hU : IsOpen U)
    {H : Coordinates E → ℝ} (hH : DifferentiableOn ℝ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (positionDirection : Coordinates E) = 0)
    (r : E × E) (c : ℝ) (hc : IsPreconnected (verticalFiber U r c))
    {a b : ℝ} (ha : insertPosition r a c ∈ U) (hb : insertPosition r b c ∈ U) :
    H (insertPosition r a c) = H (insertPosition r b c) := by
  have hD (t : ℝ) (ht : t ∈ verticalFiber U r c) :
      HasDerivAt (H ∘ fun u => insertPosition r u c) 0 t := by
    have h := ((hH _ ht).differentiableAt (hU.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt t
      (insertPosition_hasDerivAt r t c)
    rwa [hzero _ ht] at h
  apply (verticalFiber_open hU r c).is_const_of_deriv_eq_zero hc
    (fun t ht => (hD t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hD t ht).deriv) ha hb

omit [NormedSpace ℝ E] in
theorem verticalFiber_ball_preconnected (z : Coordinates E) (ε : ℝ) (r : E × E) (c : ℝ) :
    IsPreconnected (verticalFiber (Metric.ball z ε) r c) := by
  obtain ⟨⟨x,a⟩,⟨ξ,d⟩⟩ := z
  rw [← ball_prod_same,← ball_prod_same,← ball_prod_same]
  by_cases h : r.1 ∈ Metric.ball x ε ∧ r.2 ∈ Metric.ball ξ ε ∧ c ∈ Metric.ball d ε
  · have he : verticalFiber
        ((Metric.ball x ε ×ˢ Metric.ball a ε) ×ˢ Metric.ball ξ ε ×ˢ Metric.ball d ε)
        r c = Metric.ball a ε := by
      ext t
      change ((r.1 ∈ Metric.ball x ε ∧ t ∈ Metric.ball a ε) ∧
        r.2 ∈ Metric.ball ξ ε ∧ c ∈ Metric.ball d ε) ↔ t ∈ Metric.ball a ε
      exact ⟨fun ht => ht.1.2,fun ht => ⟨⟨h.1,ht⟩,h.2⟩⟩
    rw [he]
    exact (convex_ball _ _).isPreconnected
  · have he : verticalFiber
        ((Metric.ball x ε ×ˢ Metric.ball a ε) ×ˢ Metric.ball ξ ε ×ˢ Metric.ball d ε)
        r c = ∅ := by
      ext t
      exact ⟨fun ht => (h ⟨ht.1.1,ht.2⟩).elim,False.elim⟩
    rw [he]
    exact isPreconnected_empty

def reinsertAt (a : ℝ) (z : Coordinates E) : Coordinates E :=
  insertPosition (retain z) a z.2.2

theorem reinsertAt_smooth (a : ℝ) : ContDiff ℝ ∞ (reinsertAt a : Coordinates E → Coordinates E) := by
  exact (contDiff_fst.fst.prodMk contDiff_const).prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)

omit [NormedSpace ℝ E] in
theorem reinsertAt_center_mapsTo_ball (z : Coordinates E) (ε : ℝ) (hε : 0 < ε) :
    MapsTo (reinsertAt z.1.2) (Metric.ball z ε) (Metric.ball z ε) := by
  obtain ⟨⟨x,a⟩,⟨ξ,d⟩⟩ := z
  rw [← ball_prod_same,← ball_prod_same,← ball_prod_same]
  intro w hw
  exact ⟨⟨hw.1.1,Metric.mem_ball_self hε⟩,hw.2⟩

theorem cyclic_independence_in_actual_neighboring_ball {U : Set (Coordinates E)}
    (hU : IsOpen U) {H : Coordinates E → ℝ} (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (positionDirection : Coordinates E) = 0)
    (z : Coordinates E) (hz : z ∈ U) :
    ∃ ε > 0, Metric.ball z ε ⊆ U ∧
      (∀ w ∈ Metric.ball z ε, H w = H (reinsertAt z.1.2 w)) ∧
      ContDiffOn ℝ ∞ (H ∘ reinsertAt z.1.2) (Metric.ball z ε) := by
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  have hr := reinsertAt_center_mapsTo_ball z ε hε
  refine ⟨ε,hε,hs,?_,hH.comp (reinsertAt_smooth z.1.2).contDiffOn (hr.mono_right hs)⟩
  intro w hw
  have hi : insertPosition (retain w) w.1.2 w.2.2 ∈ Metric.ball z ε := by
    simpa only [insertPosition,retain,Prod.mk.eta] using hw
  exact cyclic_const_on_verticalFiber Metric.isOpen_ball
    ((hH.differentiableOn (by simp)).mono hs) (fun y hy => hzero y (hs hy))
    (retain w) w.2.2 (verticalFiber_ball_preconnected z ε _ _) hi (hr hw)

def forgetPosition (z : Coordinates E) : (E × E) × ℝ := (retain z,z.2.2)

theorem cyclic_actual_smooth_factor_through_all_nearby_levels {U : Set (Coordinates E)}
    (hU : IsOpen U) {H : Coordinates E → ℝ} (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (positionDirection : Coordinates E) = 0)
    (z : Coordinates E) (hz : z ∈ U) :
    ∃ ε > 0, Metric.ball z ε ⊆ U ∧
      IsOpen (forgetPosition '' Metric.ball z ε) ∧
      ∃ F : (E × E) × ℝ → ℝ,
        ContDiffOn ℝ ∞ F (forgetPosition '' Metric.ball z ε) ∧
        EqOn H (F ∘ forgetPosition) (Metric.ball z ε) := by
  obtain ⟨ε,hε,hsub,he,_⟩ := cyclic_independence_in_actual_neighboring_ball hU hH hzero z hz
  let j : (E × E) × ℝ → Coordinates E := fun r => insertPosition r.1 z.1.2 r.2
  have hj : ContDiff ℝ ∞ j := by
    exact (contDiff_fst.fst.prodMk contDiff_const).prodMk (contDiff_fst.snd.prodMk contDiff_snd)
  have heq : forgetPosition '' Metric.ball z ε = j ⁻¹' Metric.ball z ε := by
    ext r
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact reinsertAt_center_mapsTo_ball z ε hε hw
    · intro hr
      exact ⟨j r,hr,by obtain ⟨⟨_,_⟩,_⟩ := r; rfl⟩
  refine ⟨ε,hε,hsub,heq.symm ▸ Metric.isOpen_ball.preimage hj.continuous,H ∘ j,?_,he⟩
  rw [heq]
  exact hH.comp hj.contDiffOn (fun _ hr => hsub hr)

#print axioms insertPosition_hasDerivAt
#print axioms verticalFiber_open
#print axioms cyclic_const_on_verticalFiber
#print axioms verticalFiber_ball_preconnected
#print axioms reinsertAt_center_mapsTo_ball
#print axioms cyclic_independence_in_actual_neighboring_ball
#print axioms cyclic_actual_smooth_factor_through_all_nearby_levels
end CannasHarness.Smooth.Ch24ActualCyclic
