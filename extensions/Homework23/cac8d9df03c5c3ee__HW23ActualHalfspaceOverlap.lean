import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Actual halfspace restrictions of ambient native charts and their
literal overlaps. Smoothness is by real ambient extensions, not a
registered global manifold-with-boundary structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualHalfspaceOverlap

local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ,P)
abbrev ClosedRadialHalfPlane := {z : P // 0 ≤ z.1}
local notation "HP" => ClosedRadialHalfPlane

variable {M : Type*} [TopologicalSpace M]

/-- Precisely the side-agreement already proved for the native
excision charts: membership of A on the actual source is first coordinate ≥0. -/
def IsHalfspaceChartFor (A : Set M) (H : OpenPartialHomeomorph M P) : Prop :=
  ∀ x ∈ H.source, x ∈ A ↔ 0 ≤ (H x).1

private def halfForward {A : Set M} (H : OpenPartialHomeomorph M P)
    (h : IsHalfspaceChartFor A H) (x : A) : HP := by
  classical
  exact if hx : (x : M) ∈ H.source then ⟨H x,(h x hx).mp x.property⟩
    else ⟨(0,0),le_rfl⟩

private theorem halfForward_val {A : Set M} (H : OpenPartialHomeomorph M P)
    (h : IsHalfspaceChartFor A H) (x : A) (hx : (x : M) ∈ H.source) :
    (halfForward H h x : P) = H x := by
  simp only [halfForward,dif_pos hx]

private def halfBackward {A : Set M} (a₀ : A) (H : OpenPartialHomeomorph M P)
    (h : IsHalfspaceChartFor A H) (z : HP) : A := by
  classical
  exact if hz : (z : P) ∈ H.target then ⟨H.symm z,(h _ (H.map_target hz)).mpr
    (by rw [H.right_inv hz]; exact z.property)⟩ else a₀

private theorem halfBackward_val {A : Set M} (a₀ : A) (H : OpenPartialHomeomorph M P)
    (h : IsHalfspaceChartFor A H) (z : HP) (hz : (z : P) ∈ H.target) :
    (halfBackward a₀ H h z : M) = H.symm z := by
  simp only [halfBackward,dif_pos hz]

/-- The actual intrinsically open chart of the subtype A onto the
closed real half-plane subtype. Both total functions restrict their
original ambient chart on their prescribed relative domains. -/
def restrictAmbientHalfspace {A : Set M} (a₀ : A) (H : OpenPartialHomeomorph M P)
    (h : IsHalfspaceChartFor A H) : OpenPartialHomeomorph A HP where
  toPartialEquiv := {
    toFun := halfForward H h
    invFun := halfBackward a₀ H h
    source := {x | (x : M) ∈ H.source}
    target := {z | (z : P) ∈ H.target}
    map_source' := by
      intro x hx
      change (halfForward H h x : P) ∈ H.target
      rw [halfForward_val H h x hx]
      exact H.map_source hx
    map_target' := by
      intro z hz
      change (halfBackward a₀ H h z : M) ∈ H.source
      rw [halfBackward_val a₀ H h z hz]
      exact H.map_target hz
    left_inv' := by
      intro x hx
      have ht : (halfForward H h x : P) ∈ H.target := by
        rw [halfForward_val H h x hx]
        exact H.map_source hx
      apply Subtype.ext
      rw [halfBackward_val a₀ H h _ ht,halfForward_val H h x hx,H.left_inv hx]
    right_inv' := by
      intro z hz
      have hs : (halfBackward a₀ H h z : M) ∈ H.source := by
        rw [halfBackward_val a₀ H h z hz]
        exact H.map_target hz
      apply Subtype.ext
      rw [halfForward_val H h _ hs,halfBackward_val a₀ H h z hz,H.right_inv hz]
  }
  open_source := H.open_source.preimage continuous_subtype_val
  open_target := H.open_target.preimage continuous_subtype_val
  continuousOn_toFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (H.continuousOn_toFun.comp continuous_subtype_val.continuousOn
      (fun (_ : A) hx => hx)).congr (fun x hx => halfForward_val H h x hx)
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (H.continuousOn_invFun.comp continuous_subtype_val.continuousOn
      (fun (_ : HP) hz => hz)).congr (fun z hz => halfBackward_val a₀ H h z hz)

theorem restrictAmbientHalfspace_apply_val {A : Set M} (a₀ : A) (H : OpenPartialHomeomorph M P)
    (h : IsHalfspaceChartFor A H) (x : A) (hx : (x : M) ∈ H.source) :
    (restrictAmbientHalfspace a₀ H h x : P) = H x :=
  halfForward_val H h x hx

theorem restrictAmbientHalfspace_symm_val {A : Set M} (a₀ : A) (H : OpenPartialHomeomorph M P)
    (h : IsHalfspaceChartFor A H) (z : HP) (hz : (z : P) ∈ H.target) :
    ((restrictAmbientHalfspace a₀ H h).symm z : M) = H.symm z :=
  halfBackward_val a₀ H h z hz

/-- The native full ambient coordinate change, before restricting its
genuine domain to the actual half-plane. -/
def ambientHalfspaceTransition (H K : OpenPartialHomeomorph M P) :
    OpenPartialHomeomorph P P := H.symm.trans K

theorem ambientHalfspaceTransition_source (H K : OpenPartialHomeomorph M P) :
    (ambientHalfspaceTransition H K).source = H.target ∩ H.symm ⁻¹' K.source :=
  H.symm.trans_source K

theorem ambientHalfspaceTransition_symm (H K : OpenPartialHomeomorph M P) :
    (ambientHalfspaceTransition H K).symm = ambientHalfspaceTransition K H := by
  rw [ambientHalfspaceTransition,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm]
  rfl

theorem ambientHalfspaceTransition_nonneg {A : Set M} (H K : OpenPartialHomeomorph M P)
    (hH : IsHalfspaceChartFor A H) (hK : IsHalfspaceChartFor A K)
    (w : P) (hw : w ∈ (ambientHalfspaceTransition H K).source) :
    0 ≤ w.1 ↔ 0 ≤ (ambientHalfspaceTransition H K w).1 := by
  rw [ambientHalfspaceTransition_source] at hw
  have h := (hH (H.symm w) (H.map_target hw.1)).symm.trans (hK (H.symm w) hw.2)
  rw [H.right_inv hw.1] at h
  exact h

private theorem first_pos_of_eventually_nonneg {w : P}
    (h : ∀ᶠ z : P in 𝓝 w, 0 ≤ z.1) : 0 < w.1 := by
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp h
  let z : P := (w.1-ε/2,w.2)
  have hz : z ∈ ball w ε := by
    rcases w with ⟨x,y⟩
    change dist (x-ε/2,y) (x,y) < ε
    rw [dist_prod_same_right,Real.dist_eq,show x-ε/2-x = -(ε/2) by ring,
      abs_neg,abs_of_pos (half_pos hε)]
    linarith
  have hh := hB hz
  change 0 ≤ w.1-ε/2 at hh
  linarith

private theorem overlap_pos_pull (T : OpenPartialHomeomorph P P)
    (hSide : ∀ z ∈ T.source, 0 ≤ z.1 ↔ 0 ≤ (T z).1)
    (w : P) (hw : w ∈ T.source) (hpos : 0 < (T w).1) :
    0 < w.1 := by
  have hc : ContinuousAt T w :=
    (T.continuousOn_toFun w hw).continuousAt (T.open_source.mem_nhds hw)
  have he : ∀ᶠ z : P in 𝓝 w, 0 < (T z).1 :=
    (continuous_fst.continuousAt.comp hc).tendsto.eventually (Ioi_mem_nhds hpos)
  apply first_pos_of_eventually_nonneg
  filter_upwards [he,T.open_source.mem_nhds hw] with z hz hs
  exact (hSide z hs).mpr hz.le

/-- An actual overlap preserves both the open positive side and the
boundary plane itself; the latter is not assumed. -/
theorem ambientHalfspaceTransition_preservesSideAndBoundary {A : Set M}
    (H K : OpenPartialHomeomorph M P)
    (hH : IsHalfspaceChartFor A H) (hK : IsHalfspaceChartFor A K)
    (w : P) (hw : w ∈ (ambientHalfspaceTransition H K).source) :
    (0 ≤ w.1 ↔ 0 ≤ (ambientHalfspaceTransition H K w).1) ∧
    (0 < w.1 ↔ 0 < (ambientHalfspaceTransition H K w).1) ∧
    (w.1 = 0 ↔ (ambientHalfspaceTransition H K w).1 = 0) := by
  let T := ambientHalfspaceTransition H K
  let S := ambientHalfspaceTransition K H
  have hNonneg : 0 ≤ w.1 ↔ 0 ≤ (T w).1 :=
    ambientHalfspaceTransition_nonneg H K hH hK w hw
  have hSwap : T.symm = S := ambientHalfspaceTransition_symm H K
  have hSrc : T w ∈ S.source := by
    rw [← hSwap,OpenPartialHomeomorph.symm_source]
    exact T.map_source hw
  have hInv : S (T w) = w := by
    rw [← hSwap]
    exact T.left_inv hw
  have hPos : 0 < w.1 ↔ 0 < (T w).1 := by
    constructor
    · intro hz
      apply overlap_pos_pull S (ambientHalfspaceTransition_nonneg K H hK hH) (T w) hSrc
      rwa [hInv]
    · exact overlap_pos_pull T (ambientHalfspaceTransition_nonneg H K hH hK) w hw
  refine ⟨hNonneg,hPos,?_⟩
  constructor
  · intro hw0
    apply le_antisymm
    · exact le_of_not_gt (fun hp => (ne_of_gt (hPos.mpr hp)) hw0)
    · exact hNonneg.mp (le_of_eq hw0.symm)
  · intro ht0
    apply le_antisymm
    · exact le_of_not_gt (fun hp => (ne_of_gt (hPos.mp hp)) ht0)
    · exact hNonneg.mpr (le_of_eq ht0.symm)

/-- Literal source of the relative overlap, with the identical ambient
parameter on the model half-plane subtype. -/
theorem restrictedHalfspaceTransition_source {A : Set M}
    (a₀ : A) (H K : OpenPartialHomeomorph M P)
    (hH : IsHalfspaceChartFor A H) (hK : IsHalfspaceChartFor A K) :
    ((restrictAmbientHalfspace a₀ H hH).symm.trans (restrictAmbientHalfspace a₀ K hK)).source =
      {w : HP | (w : P) ∈ (ambientHalfspaceTransition H K).source} := by
  ext w
  rw [OpenPartialHomeomorph.trans_source,ambientHalfspaceTransition_source]
  change ((w : P) ∈ H.target ∧
      ((restrictAmbientHalfspace a₀ H hH).symm w : M) ∈ K.source) ↔
    ((w : P) ∈ H.target ∧ H.symm (w : P) ∈ K.source)
  exact and_congr_right (fun hw => by
    rw [restrictAmbientHalfspace_symm_val a₀ H hH w hw])

theorem restrictedHalfspaceTransition_apply {A : Set M}
    (a₀ : A) (H K : OpenPartialHomeomorph M P)
    (hH : IsHalfspaceChartFor A H) (hK : IsHalfspaceChartFor A K)
    (w : HP) (hw : (w : P) ∈ (ambientHalfspaceTransition H K).source) :
    (((restrictAmbientHalfspace a₀ H hH).symm.trans
      (restrictAmbientHalfspace a₀ K hK)) w : P) =
        ambientHalfspaceTransition H K (w : P) := by
  rw [ambientHalfspaceTransition_source] at hw
  have ht : ((restrictAmbientHalfspace a₀ H hH).symm w : M) ∈ K.source := by
    rw [restrictAmbientHalfspace_symm_val a₀ H hH w hw.1]
    exact hw.2
  rw [OpenPartialHomeomorph.trans_apply,restrictAmbientHalfspace_apply_val a₀ K hK _ ht,
    restrictAmbientHalfspace_symm_val a₀ H hH w hw.1]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

/-- An actual ambient transition has a smooth real extension over its
whole open overlap, hence also on the relative halfspace overlap. -/
theorem ambientHalfspaceTransition_smooth (H K : OpenPartialHomeomorph M P)
    (hH : ContMDiffOn IP 𝓘(ℝ,E) ∞ H.symm H.target)
    (hK : ContMDiffOn 𝓘(ℝ,E) IP ∞ K K.source) :
    ContDiffOn ℝ ∞ (ambientHalfspaceTransition H K : P → P)
      (ambientHalfspaceTransition H K).source := by
  have hsub : (ambientHalfspaceTransition H K).source ⊆ H.target := by
    rw [ambientHalfspaceTransition_source]
    exact inter_subset_left
  have hm : MapsTo H.symm (ambientHalfspaceTransition H K).source K.source := by
    rw [ambientHalfspaceTransition_source]
    exact fun _ hx => hx.2
  exact (hK.comp (hH.mono hsub) hm).contDiffOn

/-- The actual relative overlap and its two smooth open ambient
extensions, with equality to the real transition on the model
subtype. No convex proxy or replacement transition is used. -/
theorem restrictedHalfspaceTransition_compatible {A : Set M}
    (a₀ : A) (H K : OpenPartialHomeomorph M P)
    (hH : IsHalfspaceChartFor A H) (hK : IsHalfspaceChartFor A K)
    (hHs : ContMDiffOn 𝓘(ℝ,E) IP ∞ H H.source)
    (hHi : ContMDiffOn IP 𝓘(ℝ,E) ∞ H.symm H.target)
    (hKs : ContMDiffOn 𝓘(ℝ,E) IP ∞ K K.source)
    (hKi : ContMDiffOn IP 𝓘(ℝ,E) ∞ K.symm K.target) :
    let T := ambientHalfspaceTransition H K
    let R := (restrictAmbientHalfspace a₀ H hH).symm.trans (restrictAmbientHalfspace a₀ K hK)
    R.source = {w : HP | (w : P) ∈ T.source} ∧
    R.target = {w : HP | (w : P) ∈ T.target} ∧
    (∀ w ∈ R.source, (R w : P) = T (w : P) ∧
      ((w : P).1 = 0 ↔ (R w : P).1 = 0)) ∧
    (∀ z ∈ R.target, (R.symm z : P) = T.symm (z : P)) ∧
    ContDiffOn ℝ ∞ T T.source ∧ ContDiffOn ℝ ∞ T.symm T.target := by
  let T := ambientHalfspaceTransition H K
  let R := (restrictAmbientHalfspace a₀ H hH).symm.trans (restrictAmbientHalfspace a₀ K hK)
  have hs : R.source = {w : HP | (w : P) ∈ T.source} :=
    restrictedHalfspaceTransition_source a₀ H K hH hK
  have hTs : T.symm = ambientHalfspaceTransition K H := ambientHalfspaceTransition_symm H K
  have hRsw : R.symm = (restrictAmbientHalfspace a₀ K hK).symm.trans
      (restrictAmbientHalfspace a₀ H hH) := by
    rw [show R = _ from rfl,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  have ht : R.target = {z : HP | (z : P) ∈ T.target} := by
    rw [← OpenPartialHomeomorph.symm_source,← OpenPartialHomeomorph.symm_source,hRsw,hTs]
    exact restrictedHalfspaceTransition_source a₀ K H hK hH
  refine ⟨hs,ht,?_,?_,ambientHalfspaceTransition_smooth H K hHi hKs,?_⟩
  · intro w hw
    have hw' : (w : P) ∈ T.source := by
      rw [hs] at hw
      exact hw
    have he := restrictedHalfspaceTransition_apply a₀ H K hH hK w hw'
    refine ⟨he,?_⟩
    rw [he]
    exact (ambientHalfspaceTransition_preservesSideAndBoundary H K hH hK w hw').2.2
  · intro w hw
    have hw' : (w : P) ∈ T.target := by
      rw [ht] at hw
      exact hw
    have hwS : (w : P) ∈ (ambientHalfspaceTransition K H).source := by
      rw [← hTs,OpenPartialHomeomorph.symm_source]
      exact hw'
    rw [hRsw,hTs]
    exact restrictedHalfspaceTransition_apply a₀ K H hK hH w hwS
  · rw [hTs,← OpenPartialHomeomorph.symm_source,hTs]
    exact ambientHalfspaceTransition_smooth K H hKi hHs

#print axioms restrictAmbientHalfspace
#print axioms ambientHalfspaceTransition_preservesSideAndBoundary
#print axioms restrictedHalfspaceTransition_compatible
end CannasHarness.Smooth.HW23ActualHalfspaceOverlap
