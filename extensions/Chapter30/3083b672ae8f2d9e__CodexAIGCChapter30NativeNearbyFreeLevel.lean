import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalConnection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Proper.Basic

/-! Source p200:b009, existence of nearby free moment levels.
The actual compact finite torus has an explicit power-detecting open
identity neighborhood. No regular value or differentiability argument
is needed for freeness to persist; properness removes bad base values. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxSynthPendingDepth 6

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.Ch30NearbyFree

section compactAction

variable (G X : Type*) [Group G] [MulAction G X]

/-- The literal free locus of the given action, not a chosen regularity set. -/
def actionFreeSet : Set X := {x | ∀ g : G, g • x = x → g = 1}

variable {G X}

/-- If the chosen identity neighborhood detects nontrivial powers,
the nonfree locus is precisely the projection of pairs fixed by
an element uniformly outside that neighborhood. -/
theorem nonfreeSet_eq_projection (U : Set G) (hU : (1 : G) ∈ U)
    (hP : ∀ g : G, (∀ n : ℕ, 0 < n → g ^ n ∈ U) → g = 1) :
    (actionFreeSet G X)ᶜ =
      Prod.snd '' ((Prod.fst ⁻¹' Uᶜ) ∩ {gx : G × X | gx.1 • gx.2 = gx.2}) := by
  classical
  ext x
  constructor
  · intro hx
    change ¬∀ g : G, g • x = x → g = 1 at hx
    push Not at hx
    obtain ⟨g,hgx,hg⟩ := hx
    have he : ¬∀ n : ℕ, 0 < n → g ^ n ∈ U := fun hh => hg (hP g hh)
    push Not at he
    obtain ⟨n,_,hn⟩ := he
    have hpow : ∀ m : ℕ, g ^ m • x = x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ,mul_smul,hgx,ih]
    exact ⟨(g^n,x),⟨hn,hpow n⟩,rfl⟩
  · rintro ⟨⟨g,y⟩,⟨hg,hy⟩,rfl⟩ hxf
    have he : g = 1 := hxf g hy
    exact hg (he.symm ▸ hU)

variable [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [ContinuousSMul G X]

/-- Closedness comes from compact projection, not from taking an
unjustified infinite union of fixed loci of single group elements. -/
theorem actionFreeSet_isOpen_of_power (U : Set G) (hUo : IsOpen U) (hU : (1 : G) ∈ U)
    (hP : ∀ g : G, (∀ n : ℕ, 0 < n → g ^ n ∈ U) → g = 1) :
    IsOpen (actionFreeSet G X) := by
  apply isClosed_compl_iff.mp
  rw [nonfreeSet_eq_projection U hU hP]
  exact isClosedMap_snd_of_compactSpace _
    ((hUo.isClosed_compl.preimage continuous_fst).inter
      (isClosed_eq continuous_smul continuous_snd))

omit [TopologicalSpace G] [CompactSpace G] [T2Space X] [ContinuousSMul G X] in
/-- A proper map sends the entire closed nonfree locus to a
closed set, so every fiber wholly free has an open free range window. -/
theorem freeFiber_openNeighborhood_of_isOpen {Y : Type*} [TopologicalSpace Y]
    (hopen : IsOpen (actionFreeSet G X)) (μ : X → Y) (hμ : IsProperMap μ) (u : Y)
    (hu : μ ⁻¹' {u} ⊆ actionFreeSet G X) :
    ∃ W : Set Y, IsOpen W ∧ u ∈ W ∧ μ ⁻¹' W ⊆ actionFreeSet G X := by
  let W := (μ '' (actionFreeSet G X)ᶜ)ᶜ
  refine ⟨W,(hμ.isClosedMap _ hopen.isClosed_compl).isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,hxu⟩
    exact hx (hu (show μ x ∈ ({u} : Set Y) from hxu))
  · intro x hx
    by_contra hfree
    exact hx ⟨x,hfree,rfl⟩

end compactAction

section torus

variable (ι X : Type*) [Finite ι] [TopologicalSpace X] [T2Space X]
  [MulAction (ι → Circle) X] [ContinuousSMul (ι → Circle) X]

/-- The product of the actual open half-circle arcs is an identity
neighborhood in the specified finite product torus. -/
def torusDetectingNeighborhood : Set (ι → Circle) :=
  ⋂ i : ι, (fun g : ι → Circle => g i) ⁻¹' Circle.centeredArc (Real.pi / 2)

theorem torusDetectingNeighborhood_open : IsOpen (torusDetectingNeighborhood ι) :=
  isOpen_iInter_of_finite fun i => (Circle.isOpen_centeredArc _).preimage (continuous_apply i)

omit [Finite ι] in
theorem one_mem_torusDetectingNeighborhood : (1 : ι → Circle) ∈ torusDetectingNeighborhood ι := by
  apply mem_iInter.mpr
  intro i
  change (1 : Circle) ∈ Circle.centeredArc (Real.pi / 2)
  exact ⟨0,by simp [Real.pi_pos],Circle.exp_zero⟩

omit [Finite ι] in
/-- Mathlib's actual circle power lemma applies in each coordinate,
so a nontrivial torus element has a positive power outside the
chosen product half-arcs. -/
theorem torus_eq_one_of_pow_mem (g : ι → Circle)
    (hg : ∀ n : ℕ, 0 < n → g ^ n ∈ torusDetectingNeighborhood ι) : g = 1 := by
  funext i
  apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
  intro n hn
  have h := mem_iInter.mp (hg n hn) i
  simpa only [mem_preimage,Pi.pow_apply] using h

theorem torusActionFreeSet_isOpen : IsOpen (actionFreeSet (ι → Circle) X) :=
  actionFreeSet_isOpen_of_power (torusDetectingNeighborhood ι)
    (torusDetectingNeighborhood_open ι) (one_mem_torusDetectingNeighborhood ι)
    (torus_eq_one_of_pow_mem ι)

omit [Finite ι] [TopologicalSpace X] [T2Space X] [ContinuousSMul (ι → Circle) X] in
/-- A translate of a free point is free. The open free locus is
therefore an invariant neighborhood of each of its points. -/
theorem torusActionFreeSet_stable (g : ι → Circle) {x : X}
    (hx : x ∈ actionFreeSet (ι → Circle) X) :
    g • x ∈ actionFreeSet (ι → Circle) X := by
  intro k hk
  apply hx k
  apply MulAction.injective g
  simpa only [← mul_smul,mul_comm g k] using hk

/-- The set of bad moment values, not just the preimage of one
positive-radius interval, is genuinely closed. -/
theorem torusNonfreeValue_isClosed {Y : Type*} [TopologicalSpace Y]
    (μ : X → Y) (hμ : IsProperMap μ) :
    IsClosed (μ '' (actionFreeSet (ι → Circle) X)ᶜ) :=
  hμ.isClosedMap _ (torusActionFreeSet_isOpen ι X).isClosed_compl

/-- Genuine finite torus version of the nearby-free-fibers step.
The output includes precisely the free preimage of the chosen open
range window; no circular premise that nearby levels are regular. -/
theorem torusFreeFiber_openNeighborhood {Y : Type*} [TopologicalSpace Y]
    (μ : X → Y) (hμ : IsProperMap μ) (u : Y)
    (hf : μ ⁻¹' {u} ⊆ actionFreeSet (ι → Circle) X) :
    ∃ W : Set Y, IsOpen W ∧ u ∈ W ∧ μ ⁻¹' W ⊆ actionFreeSet (ι → Circle) X :=
  freeFiber_openNeighborhood_of_isOpen (torusActionFreeSet_isOpen ι X) μ hμ u hf

/-- Literal p200:b009: a whole Euclidean ball of nearby moment levels
is free when the zero level is free for the actual finite torus. -/
theorem torusFreeZero_exists_ball {Y : Type*} [NormedAddCommGroup Y]
    (μ : X → Y) (hμ : IsProperMap μ)
    (hzero : ∀ x : X, μ x = 0 → ∀ g : ι → Circle, g • x = x → g = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (u : Y), ‖u‖ < ε →
      ∀ x : X, μ x = u → ∀ g : ι → Circle, g • x = x → g = 1 := by
  obtain ⟨W,hW,hW₀,hWF⟩ := torusFreeFiber_openNeighborhood ι X μ hμ 0
    (fun x hx => hzero x (show μ x = 0 from hx))
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hW₀)
  refine ⟨ε,hε,?_⟩
  intro u hu x hx g hg
  have huv : u ∈ Metric.ball 0 ε := by simpa only [Metric.mem_ball,dist_zero_right] using hu
  have hF : x ∈ actionFreeSet (ι → Circle) X := hWF (show μ x ∈ W from hx.symm ▸ hb huv)
  exact hF g hg

end torus

section nativeCircle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [T2Space M] [ChartedSpace E M] (a : NativeCircleAction E M)

/-- Internal typeclass packaging of the original action map. -/
@[reducible] private def nativeCircleMulAction : MulAction Circle M where
  smul := a.act
  one_smul := a.unit
  mul_smul g h x := (a.mul g h x).symm

/-- Applications to the literal native circle action use its original
action, so the statement has no comparison to a substitute model. -/
theorem nativeCircleFreeZero_exists_interval (μ : M → ℝ) (hμ : IsProperMap μ)
    (hzero : ∀ x : M, μ x = 0 → ∀ g : Circle, a.act g x = x → g = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℝ, |u| < ε →
      ∀ x : M, μ x = u → ∀ g : Circle, a.act g x = x → g = 1 := by
  letI : MulAction Circle M := nativeCircleMulAction a
  haveI : ContinuousSMul Circle M := ⟨a.smooth.continuous⟩
  let U := Circle.centeredArc (Real.pi / 2)
  have hU₀ : (1 : Circle) ∈ U := ⟨0,by simp [Real.pi_pos],Circle.exp_zero⟩
  have hO := actionFreeSet_isOpen_of_power (G := Circle) (X := M) U
    (Circle.isOpen_centeredArc _) hU₀ (fun _ => Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two)
  obtain ⟨W,hW,hW₀,hWF⟩ := freeFiber_openNeighborhood_of_isOpen hO μ hμ 0
    (fun x hx => hzero x (show μ x = 0 from hx))
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hW₀)
  refine ⟨ε,hε,?_⟩
  intro u hu x hx g hg
  have huv : u ∈ Metric.ball 0 ε := by
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hu
  have hF : x ∈ actionFreeSet Circle M := hWF (show μ x ∈ W from hx.symm ▸ hb huv)
  exact hF g hg

end nativeCircle

end CannasHarness.Smooth.Ch30NearbyFree
