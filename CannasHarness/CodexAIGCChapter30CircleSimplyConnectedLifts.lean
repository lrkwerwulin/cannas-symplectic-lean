import Mathlib.Topology.Homotopy.Lifting
import CannasHarness.CodexAIGCChapter30GlobalCechAddGroup

/-! Simultaneous transition logarithms on actual chart covers with
simply connected, locally path connected nonempty double overlaps. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology

namespace CannasHarness.Smooth.Ch30Chern

/-- Lift a genuine continuous map on a nonempty simply-connected overlap
through the unit-circle covering, then divide by the period 2π. -/
theorem exists_periodOneLog_of_simplyConnected {B : Type*} [TopologicalSpace B]
    {U : Set B} [SimplyConnectedSpace U] [LocPathConnectedSpace U]
    (u : B → Circle) (hu : ContinuousOn u U) (hne : U.Nonempty) :
    ∃ f : B → ℝ, ContinuousOn f U ∧
      ∀ x ∈ U, Circle.exp (2*Real.pi*f x) = u x := by
  classical
  obtain ⟨x,hx⟩ := hne
  let a : U := ⟨x,hx⟩
  let p : C(U,Circle) := ⟨fun y => u y, hu.restrict⟩
  have he : Circle.exp (Complex.arg (p a : ℂ)) = p a := Circle.exp_arg _
  obtain ⟨F, ⟨_, hF⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    p a (Complex.arg (p a : ℂ)) he
  let f : B → ℝ := fun y => if hy : y ∈ U then F ⟨y, hy⟩ / (2*Real.pi) else 0
  refine ⟨f, ?_, ?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    have hs : Continuous (fun z : U => F z / (2*Real.pi)) := F.continuous.div_const _
    exact hs.congr (fun z => by simp [f,z.2])
  · intro y hy
    have hpi : (2:ℝ)*Real.pi ≠ 0 := by positivity
    simp only [f,dif_pos hy,mul_div_cancel₀ _ hpi]
    exact congrFun hF ⟨y,hy⟩

variable {D E F P B ι : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D Circle]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace E P]
  [TopologicalSpace B] [ChartedSpace F B]
  {act : SmoothAction D Circle E P} {π : P → B}

/-- The genuine double-overlap hypothesis needed for the covering-map
construction. Empty overlaps require no log condition. -/
def SimplyConnectedPrincipalOverlaps
    (C : ι → PrincipalChart (F := F) act π) : Prop :=
  ∀ i j, (C i).patch ∩ (C j).patch = ∅ ∨
    (SimplyConnectedSpace ↥((C i).patch ∩ (C j).patch) ∧
      LocPathConnectedSpace ↥((C i).patch ∩ (C j).patch))

theorem exists_realTransitionLifts_of_simplyConnectedOverlaps
    (C : ι → PrincipalChart (F := F) act π) (h : SimplyConnectedPrincipalOverlaps C) :
    Nonempty (RealTransitionLifts C) := by
  classical
  have hg (i j : ι) : ∃ f : B → ℝ, ContinuousOn f ((C i).patch ∩ (C j).patch) ∧
      ∀ x ∈ (C i).patch ∩ (C j).patch, Circle.exp (2*Real.pi*f x) = transition (C i) (C j) x := by
    rcases h i j with hE | ⟨h₁,h₂⟩
    · refine ⟨fun _ => 0,continuousOn_const,?_⟩
      simp [hE]
    · letI := h₁
      letI := h₂
      exact exists_periodOneLog_of_simplyConnected _ (transition_contMDiffOn _ _).continuousOn
        (nonempty_iff_ne_empty.mpr (by
          obtain ⟨x⟩ := (inferInstance : Nonempty ↥((C i).patch ∩ (C j).patch))
          exact fun he => by simpa [he] using x.2))
  choose f hf he using hg
  exact ⟨⟨f,hf,fun i j x hi hj => he i j x ⟨hi,hj⟩⟩⟩

/-- A supplied actual chart cover with good double overlaps now gives a
canonical globally comparable class without any log input. -/
theorem exists_globalClass_of_simplyConnectedChartCover
    (h : IsPrincipalBundle (F := F) act π)
    (C : B → PrincipalChart (F := F) act π) (hC : ∀ x, x ∈ (C x).patch)
    (hg : SimplyConnectedPrincipalOverlaps C) :
    ∃! c : GlobalCechTwo B,
      ∃ f : RealTransitionLifts C, principalGlobalCechClass h C hC f = c := by
  obtain ⟨f⟩ := exists_realTransitionLifts_of_simplyConnectedOverlaps C hg
  refine ⟨principalGlobalCechClass h C hC f, ⟨f, rfl⟩, ?_⟩
  rintro _ ⟨f', rfl⟩
  exact principalGlobalCechClass_eq h C C hC hC f' f

#print axioms exists_globalClass_of_simplyConnectedChartCover
#print axioms exists_periodOneLog_of_simplyConnected
#print axioms exists_realTransitionLifts_of_simplyConnectedOverlaps

end CannasHarness.Smooth.Ch30Chern
