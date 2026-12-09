import CannasHarness.CodexAIGCCircleReduction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Thm 30.8 PDF202:b005–203:b001: independent transition data of the
actual principal bundle, as a prerequisite for the integral first Chern
class. No identification with curvature cohomology is asserted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30Chern
variable {D E F G P B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace P] [ChartedSpace E P]
  [TopologicalSpace B] [ChartedSpace F B]

structure PrincipalChart (ψ : SmoothAction D G E P) (π : P → B) where
  patch : Set B
  open_patch : IsOpen patch
  chart : OpenPartialHomeomorph P (B × G)
  source_eq : chart.source = π ⁻¹' patch
  target_eq : chart.target = patch ×ˢ (univ : Set G)
  smooth : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,F).prod 𝓘(ℝ,D)) ∞ chart chart.source
  smooth_inv : ContMDiffOn (𝓘(ℝ,F).prod 𝓘(ℝ,D)) 𝓘(ℝ,E) ∞ chart.symm chart.target
  base : ∀ p ∈ chart.source, (chart p).1 = π p
  action : ∀ p ∈ chart.source, ∀ g : G, (chart (ψ.action g p)).2 = g * (chart p).2

variable {ψ : SmoothAction D G E P} {π : P → B}

theorem principalChart_cover (h : IsPrincipalBundle (F := F) ψ π) (x : B) :
    ∃ c : PrincipalChart (F := F) ψ π, x ∈ c.patch := by
  obtain ⟨U,hU,hx,e,hs,ht,hf,hi,hbase,hact⟩ := h.locally_trivial x
  exact ⟨⟨U,hU,e,hs,ht,hf,hi,hbase,hact⟩,hx⟩

def PrincipalChart.section (c : PrincipalChart (F := F) ψ π) (x : B) : P := c.chart.symm (x,1)

theorem PrincipalChart.section_target (c : PrincipalChart (F := F) ψ π) {x : B} (hx : x ∈ c.patch) :
    (x,(1:G)) ∈ c.chart.target := by
  rw [c.target_eq]
  exact ⟨hx,mem_univ _⟩

theorem PrincipalChart.section_project (c : PrincipalChart (F := F) ψ π) {x : B} (hx : x ∈ c.patch) :
    π (c.section x) = x := by
  have h := c.section_target hx
  exact (c.base (c.section x) (c.chart.map_target h)).symm.trans
    (congrArg Prod.fst (c.chart.right_inv h))

/-- For the left principal action, gᵢⱼ sends section i to section j. -/
def transition (c i : PrincipalChart (F := F) ψ π) (x : B) : G := (c.chart (i.section x)).2

private theorem projection_invariant (h : IsPrincipalBundle (F := F) ψ π) (g : G) (p : P) :
    π (ψ.action g p) = π p := by
  have hp : ψ.action g p ∈ ψ.orbit p := ⟨g,rfl⟩
  rw [← h.fibers p] at hp
  exact hp

theorem transition_action (h : IsPrincipalBundle (F := F) ψ π)
    (c i : PrincipalChart (F := F) ψ π) {x : B} (hc : x ∈ c.patch) (hi : x ∈ i.patch) :
    ψ.action (transition c i x) (c.section x) = i.section x := by
  have hsrc (p : P) (hp : π p = x) : p ∈ c.chart.source := by
    rw [c.source_eq]
    exact show π p ∈ c.patch from hp.symm ▸ hc
  have hbase := c.section_project hc
  have hi_base := i.section_project hi
  have hcsrc := hsrc (c.section x) hbase
  have has := hsrc (ψ.action (transition c i x) (c.section x))
    ((projection_invariant h _ _).trans hbase)
  have his := hsrc (i.section x) hi_base
  apply c.chart.injOn has his
  apply Prod.ext
  · rw [c.base _ has,c.base _ his,projection_invariant h,hbase,hi_base]
  · have hone : (c.chart (c.section x)).2 = 1 :=
      congrArg Prod.snd (c.chart.right_inv (c.section_target hc))
    rw [c.action _ hcsrc, hone, mul_one]
    rfl

theorem transition_cocycle (h : IsPrincipalBundle (F := F) ψ π)
    (c i j : PrincipalChart (F := F) ψ π) {x : B} (hc : x ∈ c.patch) (hi : x ∈ i.patch) (hj : x ∈ j.patch) :
    transition i j x * transition c i x = transition c j x := by
  have he : ψ.action (transition i j x * transition c i x) (c.section x) =
      ψ.action (transition c j x) (c.section x) := by
    rw [ψ.mul,transition_action h c i hc hi,transition_action h i j hi hj,transition_action h c j hc hj]
  have hsrc : c.section x ∈ c.chart.source := c.chart.map_target (c.section_target hc)
  have hh := congrArg (fun p : P => (c.chart p).2) he
  rw [c.action _ hsrc,c.action _ hsrc] at hh
  exact mul_right_cancel hh

theorem transition_contMDiffOn (c i : PrincipalChart (F := F) ψ π) :
    ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,D) ∞ (transition c i) (c.patch ∩ i.patch) := by
  intro x hx
  have hi := i.section_target hx.2
  have hinv : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i.section x :=
    ((i.smooth_inv _ hi).contMDiffAt (i.chart.open_target.mem_nhds hi)).comp x
      ((contMDiff_id.prodMk contMDiff_const :
        ContMDiff 𝓘(ℝ,F) (𝓘(ℝ,F).prod 𝓘(ℝ,D)) ∞ (fun y : B => (y,(1:G)))).contMDiffAt)
  have hs : i.section x ∈ c.chart.source := by
    rw [c.source_eq]
    exact show π (i.section x) ∈ c.patch from (i.section_project hx.2).symm ▸ hx.1
  have hf := ((c.smooth _ hs).contMDiffAt (c.chart.open_source.mem_nhds hs)).comp x hinv
  exact ((contMDiff_snd (I := 𝓘(ℝ,F)) (J := 𝓘(ℝ,D))).contMDiffAt.comp x hf).contMDiffWithinAt

/-- The period-one exponential defect of three real lifts of the circle
transition cocycle is an integer. This is pointwise, not yet a Čech class. -/
theorem transition_lift_defect_integer {gij gjk gik : Circle} (h : gjk*gij = gik)
    {a b c : ℝ} (ha : Circle.exp (2*Real.pi*a) = gij)
    (hb : Circle.exp (2*Real.pi*b) = gjk) (hc : Circle.exp (2*Real.pi*c) = gik) :
    ∃ m : ℤ, b+a-c = m := by
  have he : Circle.exp (2*Real.pi*(b+a)) = Circle.exp (2*Real.pi*c) := by
    rw [mul_add,Circle.exp_add,hb,ha,hc,h]
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp he
  refine ⟨m,?_⟩
  have hp : (2:ℝ)*Real.pi ≠ 0 := by positivity
  apply (mul_left_cancel₀ hp)
  linear_combination hm

/-- The integer defect for genuine Circle-valued principal chart transitions
with supplied real logarithms at the given overlap point. -/
theorem principalCircleTransition_lifts_integer [ChartedSpace D Circle]
    {σ : SmoothAction D Circle E P}
    (h : IsPrincipalBundle (F := F) σ π)
    (i j k : PrincipalChart (F := F) σ π) {x : B}
    (hi : x ∈ i.patch) (hj : x ∈ j.patch) (hk : x ∈ k.patch)
    {a b c : ℝ}
    (ha : Circle.exp (2*Real.pi*a) = transition i j x)
    (hb : Circle.exp (2*Real.pi*b) = transition j k x)
    (hc : Circle.exp (2*Real.pi*c) = transition i k x) :
    ∃! m : ℤ, b+a-c = (m:ℝ) := by
  obtain ⟨m,hm⟩ := transition_lift_defect_integer
    (transition_cocycle h i j k hi hj hk) ha hb hc
  refine ⟨m,hm,fun n hn => ?_⟩
  exact_mod_cast hn.symm.trans hm

#print axioms principalCircleTransition_lifts_integer
#print axioms principalChart_cover
#print axioms transition_action
#print axioms transition_cocycle
#print axioms transition_contMDiffOn
#print axioms transition_lift_defect_integer
end CannasHarness.Smooth.Ch30Chern
