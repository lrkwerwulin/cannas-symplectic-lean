import CannasHarness.CodexAIGCChapter30NativeMoserContinuousLocalFlow

/-! Actual local overlapping-time gluing, restart and reversible
transition for the Cannas Lemma 30.6 Moser equation. All flow time and
initial domain restrictions are part of the statements. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.Ch30NativeMoser

section General

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M]

local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A genuine solution on an indicated time domain, including its
actual derivative and membership in the open nondegenerate domain. -/
def NativeMoserSolvedOn (A B : Form H M 2) (η : Form H M 1) (ζ : ℝ → M) (J : Set ℝ) : Prop :=
  ∀ t ∈ J,
    HasMFDerivAt IR IH ζ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B η (t,ζ t)).2) ∧
    (t,ζ t) ∈ nativeMoserRegularDomain A B

theorem NativeMoserSolvedOn.mono {A B : Form H M 2} {η : Form H M 1} {ζ : ℝ → M}
    {J K : Set ℝ} (h : NativeMoserSolvedOn A B η ζ J) (hK : K ⊆ J) :
    NativeMoserSolvedOn A B η ζ K := fun _ ht => h _ (hK ht)

theorem NativeMoserSolvedOn.continuousOn {A B : Form H M 2} {η : Form H M 1}
    {ζ : ℝ → M} {J : Set ℝ} (h : NativeMoserSolvedOn A B η ζ J) :
    ContinuousOn ζ J := fun t ht => (h t ht).1.continuousAt.continuousWithinAt

theorem NativeMoserSolvedOn.at_open {A B : Form H M 2} {η : Form H M 1}
    {ζ : ℝ → M} {J : Set ℝ} (h : NativeMoserSolvedOn A B η ζ J)
    (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) : nativeMoserLocalCurveAt A B η ζ t :=
  Filter.eventually_of_mem (hJ.mem_nhds ht) (fun u hu => (h u hu).1)

/-- Actual time-curve gluing from agreement on the true overlap.
Its derivative and nondegenerate image are valid on the union, not on an
unspecified enlargement. -/
theorem nativeMoserSolvedOn_glue {A B : Form H M 2} {η : Form H M 1}
    {ζ ζ' : ℝ → M} {J K : Set ℝ} (hJ : IsOpen J) (hK : IsOpen K)
    (hζ : NativeMoserSolvedOn A B η ζ J) (hζ' : NativeMoserSolvedOn A B η ζ' K)
    (hEq : EqOn ζ ζ' (J ∩ K)) :
    ∃ ψ : ℝ → M, EqOn ψ ζ J ∧ EqOn ψ ζ' K ∧ NativeMoserSolvedOn A B η ψ (J ∪ K) := by
  classical
  let ψ := J.piecewise ζ ζ'
  have hL : EqOn ψ ζ J := fun _ h => Set.piecewise_eq_of_mem _ _ _ h
  have hR : EqOn ψ ζ' K := by
    intro t ht
    by_cases hj : t ∈ J
    · exact (hL hj).trans (hEq ⟨hj,ht⟩)
    · exact Set.piecewise_eq_of_notMem _ _ _ hj
  have glue (D : Set ℝ) (hD : IsOpen D) (f : ℝ → M) (hEq' : EqOn ψ f D)
      (hf : NativeMoserSolvedOn A B η f D) (t : ℝ) (ht : t ∈ D) :
      HasMFDerivAt IR IH ψ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B η (t,ψ t)).2) ∧
      (t,ψ t) ∈ nativeMoserRegularDomain A B := by
    have hNear : ψ =ᶠ[𝓝 t] f :=
      Filter.eventually_of_mem (hD.mem_nhds ht) (fun _ ht' => hEq' ht')
    have h := ((hf t ht).1).congr_of_eventuallyEq hNear
    have he : ψ t = f t := hEq' ht
    rw [he]
    exact ⟨h,(hf t ht).2⟩
  refine ⟨ψ,hL,hR,?_⟩
  intro t ht
  rcases ht with hj | hk
  · exact glue J hJ ζ hL hζ t hj
  · exact glue K hK ζ' hR hζ' t hk

/-- One actual common continuous local solution map with its authentic
open initial domain and local time radius at physical starting time s. -/
structure NativeMoserFlowBox (A B : Form H M 2) (η : Form H M 1) (s : ℝ) where
  initial : Set M
  radius : ℝ
  eval : M × ℝ → M
  open_initial : IsOpen initial
  radius_pos : 0 < radius
  continuous_eval : ContinuousOn eval (initial ×ˢ Metric.ball s radius)
  initial_value : ∀ x ∈ initial, eval (x,s) = x
  solves : ∀ x ∈ initial,
    NativeMoserSolvedOn A B η (fun t => eval (x,t)) (Metric.ball s radius)

namespace NativeMoserFlowBox

variable {A B : Form H M 2} {η : Form H M 1} {s : ℝ}

/-- The literal open time interval of one local box. -/
abbrev interval (F : NativeMoserFlowBox A B η s) : Set ℝ :=
  Metric.ball s F.radius

theorem mem_initialTime (F : NativeMoserFlowBox A B η s) : s ∈ F.interval :=
  Metric.mem_ball_self F.radius_pos

theorem continuous_evaluation (F : NativeMoserFlowBox A B η s) {t : ℝ}
    (ht : t ∈ F.interval) : ContinuousOn (fun x => F.eval (x,t)) F.initial :=
  F.continuous_eval.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ⟨hx,ht⟩)

end NativeMoserFlowBox

variable [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H]

/-- A box exists at every genuine nondegenerate phase and physical time. -/
theorem nativeMoserFlowBox_exists (A B : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (s : ℝ) (p : M) (hp : (s,p) ∈ nativeMoserRegularDomain A B) :
    ∃ F : NativeMoserFlowBox A B η s, p ∈ F.initial := by
  obtain ⟨U,r,F,hU,hpU,hr,hF,hO,hD⟩ := nativeMoserContinuousLocalFlow A B η hA hB hη s p hp
  refine ⟨⟨U,r,F,hU,hr,hF,fun x hx => (hO x hx).1,?_⟩,hpU⟩
  intro x hx t ht
  exact ⟨(hO x hx).2 t ht,hD x hx t ht⟩

variable [T2Space M]

/-- Agreement at one time implies agreement on the entire true connected
open overlap, using genuine local ODE uniqueness and the Hausdorff diagonal. -/
theorem nativeMoserSolvedOn_eqOn (A B : Form H M 2) (η : Form H M 1)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    {J : Set ℝ} (hJ : IsOpen J) (hConn : IsPreconnected J) {ζ ζ' : ℝ → M}
    (hζ : NativeMoserSolvedOn A B η ζ J) (hζ' : NativeMoserSolvedOn A B η ζ' J)
    {s : ℝ} (hs : s ∈ J) (hStart : ζ s = ζ' s) : EqOn ζ ζ' J := by
  let D : Set J := {t | ζ t.val = ζ' t.val}
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hConn
  have hL : Continuous (fun t : J => ζ t.val) :=
    continuousOn_iff_continuous_restrict.mp hζ.continuousOn
  have hR : Continuous (fun t : J => ζ' t.val) :=
    continuousOn_iff_continuous_restrict.mp hζ'.continuousOn
  have hClosed : IsClosed D := isClosed_eq hL hR
  have hOpen : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hEq : ζ t.val = ζ' t.val := ht
    have h₁ := nativeMoserLocalCurve_lift A B η (hζ.at_open hJ t.property)
    have h₂ := nativeMoserLocalCurve_lift A B η (hζ'.at_open hJ t.property)
    have hp := (hζ t.val t.property).2
    have hh := nativeMoserAutonomous_unique A B η hA hB hη hp h₁ h₂ (Prod.ext rfl hEq)
    have he : ζ =ᶠ[𝓝 t.val] ζ' := hh.fun_comp Prod.snd
    have hT : Tendsto (Subtype.val : J → ℝ) (𝓝 t) (𝓝 t.val) :=
      continuous_subtype_val.continuousAt
    exact hT.eventually he
  have hFull : D = univ := IsClopen.eq_univ ⟨hClosed,hOpen⟩ ⟨⟨s,hs⟩,hStart⟩
  intro t ht
  have h : (⟨t,ht⟩ : J) ∈ D := by rw [hFull]; exact mem_univ _
  exact h

namespace NativeMoserFlowBox

variable {A B : Form H M 2} {η : Form H M 1} {s u : ℝ}

/-- Restarting at u gives exactly the same trajectory at every actual
shared time, provided the reached point is a genuine initial point of
the second box. -/
theorem restart (F : NativeMoserFlowBox A B η s) (G : NativeMoserFlowBox A B η u)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    {x : M} (hx : x ∈ F.initial) (hu : u ∈ F.interval)
    (hG : F.eval (x,u) ∈ G.initial) :
    EqOn (fun t => F.eval (x,t)) (fun t => G.eval (F.eval (x,u),t)) (F.interval ∩ G.interval) := by
  have hOpen : IsOpen (F.interval ∩ G.interval) := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hConn : IsPreconnected (F.interval ∩ G.interval) :=
    ((convex_ball s F.radius).inter (convex_ball u G.radius)).isPreconnected
  exact nativeMoserSolvedOn_eqOn A B η hA hB hη hOpen hConn
    ((F.solves x hx).mono inter_subset_left)
    ((G.solves (F.eval (x,u)) hG).mono inter_subset_right)
    ⟨hu,G.mem_initialTime⟩ (G.initial_value _ hG).symm

/-- The actual stitched solution on the union of both time intervals.
No claim is made at other times. -/
theorem glueRestart (F : NativeMoserFlowBox A B η s) (G : NativeMoserFlowBox A B η u)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    {x : M} (hx : x ∈ F.initial) (hu : u ∈ F.interval)
    (hy : F.eval (x,u) ∈ G.initial) :
    ∃ ψ : ℝ → M, EqOn ψ (fun t => F.eval (x,t)) F.interval ∧
      EqOn ψ (fun t => G.eval (F.eval (x,u),t)) G.interval ∧
      NativeMoserSolvedOn A B η ψ (F.interval ∪ G.interval) :=
  nativeMoserSolvedOn_glue Metric.isOpen_ball Metric.isOpen_ball
    (F.solves x hx) (G.solves _ hy) (F.restart G hA hB hη hx hu hy)

/-- On the actual overlap of the starting times the backward box undoes
the forward box, whenever both initial-domain membership conditions hold. -/
theorem backward_forward (F : NativeMoserFlowBox A B η s) (G : NativeMoserFlowBox A B η u)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (hu : u ∈ F.interval) (hs : s ∈ G.interval)
    {x : M} (hx : x ∈ F.initial) (hy : F.eval (x,u) ∈ G.initial) :
    G.eval (F.eval (x,u),s) = x :=
  ((F.restart G hA hB hη hx hu hy) ⟨F.mem_initialTime,hs⟩).symm.trans
    (F.initial_value x hx)

/-- The real continuous forward/backward evaluations are inverse between
explicit open subsets. These domains may be empty; an actual traversable
initial point belongs to the source exactly when the shared-domain
conditions above are satisfied. No differentiability of the transition
in the initial point is claimed. -/
def reversibleTransition (F : NativeMoserFlowBox A B η s) (G : NativeMoserFlowBox A B η u)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)
    (hu : u ∈ F.interval) (hs : s ∈ G.interval) : OpenPartialHomeomorph M M where
  toFun := fun x => F.eval (x,u)
  invFun := fun y => G.eval (y,s)
  source := F.initial ∩ (fun x => F.eval (x,u)) ⁻¹' G.initial
  target := G.initial ∩ (fun y => G.eval (y,s)) ⁻¹' F.initial
  map_source' x hx := by
    refine ⟨hx.2,?_⟩
    change G.eval (F.eval (x,u),s) ∈ F.initial
    rw [F.backward_forward G hA hB hη hu hs hx.1 hx.2]
    exact hx.1
  map_target' y hy := by
    refine ⟨hy.2,?_⟩
    change F.eval (G.eval (y,s),u) ∈ G.initial
    rw [G.backward_forward F hA hB hη hs hu hy.1 hy.2]
    exact hy.1
  left_inv' _ hx := F.backward_forward G hA hB hη hu hs hx.1 hx.2
  right_inv' _ hy := G.backward_forward F hA hB hη hs hu hy.1 hy.2
  open_source := (F.continuous_evaluation hu).isOpen_inter_preimage F.open_initial G.open_initial
  open_target := (G.continuous_evaluation hs).isOpen_inter_preimage G.open_initial F.open_initial
  continuousOn_toFun := (F.continuous_evaluation hu).mono inter_subset_left
  continuousOn_invFun := (G.continuous_evaluation hs).mono inter_subset_left

end NativeMoserFlowBox
end General

section Strip

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z]

local instance overlapMoserCylinderChart : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance overlapMoserCylinderManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

variable (ε : ℝ) [FiniteDimensional ℝ E]
local notation "S" => NativeMoserStripType (Z := Z) ε
local notation "V" => E × ℝ

/-- The genuine preceding flow boxes exist on the actual open strip,
including any initial time in the closed comparison interval. -/
theorem nativeStripMoserFlowBox_exists (A B : Form V S 2)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hΔ : (B-A).IsSmooth)
    (hND : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ p : S,
      nondegenerateTensor (show NativeAlt V 2 from nativeAffineTwoForms A B s p))
    (s : Set.Icc (0:ℝ) 1) (p : S) :
    ∃ F : NativeMoserFlowBox A B (nativeStripRelativePrimitive ε (B-A)) s.val, p ∈ F.initial :=
  nativeMoserFlowBox_exists A B _ hA hB (nativeStripRelativePrimitive_smooth ε _ hΔ)
    s.val p (hND s.val s.property p)

end Strip
end CannasHarness.Smooth.Ch30NativeMoser
