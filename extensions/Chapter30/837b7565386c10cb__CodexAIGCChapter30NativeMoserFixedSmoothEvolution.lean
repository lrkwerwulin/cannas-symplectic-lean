import CannasHarness.CodexAIGCChapter30NativeMoserJointTime
import CannasHarness.CodexAIGCChapter30NativeMoserPatchSmoothGerm

/-! For each fixed physical start time, the actual Moser comparison
evolution is smooth on the whole closed comparison band, in its
true time and initial-point variables. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Module ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeConnectionComparison

namespace CannasHarness.Smooth.Ch30NativeMoser

section FixedComparison

variable {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace M] [ChartedSpace H M]

local notation "IH" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,H)) 𝓘(ℝ,ℝ))
local notation "IX" => (ModelWithCorners.prod 𝓘(ℝ,H) 𝓘(ℝ,ℝ))
local notation "T" => NativeMoserComparisonTime

namespace NativeMoserComparisonCurves

variable {A B : Form H M 2} {η : Form H M 1}

/-- The actual fixed-start comparison evaluator on the closed band.
The assigned value outside the legal band is not part of the ODE. -/
def fixedEvolution (F : NativeMoserComparisonCurves A B η) (s : T) (z : M × ℝ) : M :=
  if ht : z.2 ∈ Set.Icc (0:ℝ) 1
  then F.eval ((s,z.1),⟨z.2,ht⟩)
  else z.1

@[simp] theorem fixedEvolution_at_legal (F : NativeMoserComparisonCurves A B η)
    (s t : T) (p : M) : F.fixedEvolution s (p,t.val) = F.eval ((s,p),t) := by
  simp only [fixedEvolution,dif_pos t.property]

@[simp] theorem fixedEvolution_at_start (F : NativeMoserComparisonCurves A B η)
    (s : T) (p : M) : F.fixedEvolution s (p,s.val) = p := by
  rw [fixedEvolution_at_legal]
  exact F.initial (s,p)

/-- On the closed band the same chosen curves satisfy the literal
Moser differential equation within legal times, also at both
endpoints. No derivative of the convention outside the band is used. -/
theorem fixedEvolution_solvedWithin (F : NativeMoserComparisonCurves A B η)
    (s t : T) (p : M) :
    HasMFDerivWithinAt IR IH (fun u => F.fixedEvolution s (p,u)) (Set.Icc (0:ℝ) 1) t.val
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (nativeMoserJointSection A B η (t.val,F.fixedEvolution s (p,t.val))).2) ∧
    (t.val,F.fixedEvolution s (p,t.val)) ∈ nativeMoserRegularDomain A B := by
  obtain ⟨J,ζ,_,_,hJI,hζ,he⟩ := F.realizes (s,p)
  have heq (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : F.fixedEvolution s (p,u) = ζ u :=
    (F.fixedEvolution_at_legal s ⟨u,hu⟩ p).trans (he ⟨u,hu⟩).symm
  have hD := hζ t.val (hJI t.property)
  have hraw := hD.1.hasMFDerivWithinAt (s := Set.Icc (0:ℝ) 1)
  have hD' := hraw.congr_of_eventuallyEq
    (Filter.eventually_of_mem self_mem_nhdsWithin heq) (heq t.val t.property)
  have heL : ((1 : ℝ →L[ℝ] ℝ).smulRight (nativeMoserJointSection A B η (t.val,ζ t.val)).2 :
      ℝ →L[ℝ] H) =
      (1 : ℝ →L[ℝ] ℝ).smulRight
        (nativeMoserJointSection A B η (t.val,F.fixedEvolution s (p,t.val))).2 := by
    exact congrArg (fun z : M => (1 : ℝ →L[ℝ] ℝ).smulRight
      (show H from (nativeMoserJointSection A B η (t.val,z)).2)) (heq t.val t.property).symm
  refine ⟨(congrArg (fun L : ℝ →L[ℝ] H => HasMFDerivWithinAt IR IH
    (fun u => F.fixedEvolution s (p,u)) (Set.Icc (0:ℝ) 1) t.val L) heL).mp hD',?_⟩
  rw [heq t.val t.property]
  exact hD.2

variable [IsManifold 𝓘(ℝ,H) ∞ M] [FiniteDimensional ℝ H] [T2Space M]

variable (F : NativeMoserComparisonCurves A B η)
    (hA : A.IsSmooth) (hB : B.IsSmooth) (hη : η.IsSmooth)

include hA hB hη

/-- The original physical restart identifies the two true evaluations
on the whole closed comparison interval. -/
theorem fixedEvolution_restart (s u t : T) (p : M) :
    F.fixedEvolution u (F.fixedEvolution s (p,u.val),t.val) =
      F.fixedEvolution s (p,t.val) := by
  simp only [fixedEvolution_at_legal]
  exact F.eval_restart hA hB hη (s,p) u t

omit [T2Space M] in
private theorem finite_patch_at_phase (s t : T) (p : M) (n : ℕ) :
    ∃ (P : NativeMoserRelativePatch A B η) (O : Set ((ℝ × M) × ℝ)),
      IsOpen O ∧ ((t.val,F.eval ((s,p),t)),(0:ℝ)) ∈ O ∧
        O ⊆ P.source ×ˢ Metric.ball 0 P.radius ∧ ContMDiffOn IT IH n P.eval O := by
  obtain ⟨J,ζ,_,_,hJI,hζ,he⟩ := F.realizes (s,p)
  have hreg := (hζ t.val (hJI t.property)).2
  rw [he t] at hreg
  obtain ⟨P,hP⟩ := nativeMoserRelativePatch_exists A B η hA hB hη
    (t.val,F.eval ((s,p),t)) hreg
  obtain ⟨O,hOo,hOc,hOs,hOsmooth⟩ :=
    P.exists_eval_contMDiffOn_near_zero hA hB hη hP n
  exact ⟨P,O,hOo,hOc,hOs,hOsmooth⟩

/-- Fixing two physical times gives a genuine smooth time map.
For a fixed finite order, the valid restart phases are open and
closed: at a limit of good phases, restart at a nearby good phase
in one actual open finite-order patch of the target phase. -/
theorem fixedTime_contMDiffAt_finite (s t : T) (p : M) (n : ℕ) :
    ContMDiffAt IH IH n (fun y => F.eval ((s,y),t)) p := by
  let Y : T → M → M := fun u y => F.eval ((s,y),u)
  let G : Set T := {u | ContMDiffAt IH IH n (Y u) p}
  have propagate (P : NativeMoserRelativePatch A B η) (O : Set ((ℝ × M) × ℝ))
      (hOo : IsOpen O) (hOD : O ⊆ P.source ×ˢ Metric.ball 0 P.radius)
      (hOs : ContMDiffOn IT IH n P.eval O)
      (u v : T) (hu : u ∈ G) (hv : ((u.val,Y u p),v.val-u.val) ∈ O) : v ∈ G := by
    let Q : M → (ℝ × M) × ℝ := fun y => ((u.val,Y u y),v.val-u.val)
    have h1 : ContMDiffAt IH IR n (fun _ : M => u.val) p := contMDiffAt_const
    have h2 : ContMDiffAt IH IH n (Y u) p := hu
    have h3 : ContMDiffAt IH IR n (fun _ : M => v.val-u.val) p := contMDiffAt_const
    have hQ : ContMDiffAt IH IT n Q p := (h1.prodMk h2).prodMk h3
    have hqO : Q p ∈ O := hv
    have hp : ContMDiffAt IT IH n P.eval (Q p) :=
      (hOs _ hqO).contMDiffAt (hOo.mem_nhds hqO)
    have he : Y v =ᶠ[𝓝 p] P.eval ∘ Q := by
      filter_upwards [hQ.continuousAt (hOo.mem_nhds hqO)] with y hy
      have hq := hOD (show Q y ∈ O from hy)
      exact F.eval_patch hA hB hη P (s,y) u v hq.1 hq.2
    exact (hp.comp p hQ).congr_of_eventuallyEq he
  have hs : s ∈ G := by
    have hy : Y s = id := funext (fun y => F.initial (s,y))
    change ContMDiffAt IH IH n (Y s) p
    rw [hy]
    exact contMDiffAt_id
  have hGo : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨P,O,hOo,hOc,hOD,hOs⟩ := F.finite_patch_at_phase hA hB hη s u p n
    let Q : T → (ℝ × M) × ℝ := fun v => ((u.val,Y u p),v.val-u.val)
    have hQ : Continuous Q := continuous_const.prodMk (continuous_subtype_val.sub continuous_const)
    have hOq : Q u ∈ O := by
      change ((u.val,Y u p),u.val-u.val) ∈ O
      rw [sub_self]
      exact hOc
    refine Filter.mem_of_superset ((hOo.preimage hQ).mem_nhds hOq) ?_
    intro v hv
    exact propagate P O hOo hOD hOs u v hu hv
  have hGc : IsClosed G := by
    apply closure_subset_iff_isClosed.mp
    intro v hv
    obtain ⟨P,O,hOo,hOc,hOD,hOs⟩ := F.finite_patch_at_phase hA hB hη s v p n
    let Q : T → (ℝ × M) × ℝ := fun u => ((u.val,Y u p),v.val-u.val)
    have hQ : Continuous Q :=
      (continuous_subtype_val.prodMk (F.continuous_time (s,p))).prodMk
        (continuous_const.sub continuous_subtype_val)
    have hOq : Q v ∈ O := by
      change ((v.val,Y v p),v.val-v.val) ∈ O
      rw [sub_self]
      exact hOc
    obtain ⟨u,hu,huG⟩ := mem_closure_iff.mp hv (Q ⁻¹' O) (hOo.preimage hQ) hOq
    exact propagate P O hOo hOD hOs u v huG hu
  letI : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Icc
  have hG : G = Set.univ := (isClopen_iff.mp ⟨hGc,hGo⟩).resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨s,hs⟩)
  have ht : t ∈ G := hG.symm ▸ Set.mem_univ t
  exact ht

/-- Each time map on the actual comparison interval is smooth,
not only continuous. The starting time is a fixed parameter. -/
theorem fixedTime_contMDiff (s t : T) :
    ContMDiff IH IH ∞ (fun p => F.eval ((s,p),t)) := by
  intro p
  exact contMDiffAt_infty.mpr (fun n => F.fixedTime_contMDiffAt_finite hA hB hη s t p n)

/-- At each fixed initial time, the true evaluator is jointly smooth
in the initial point and evaluation time on the closed comparison
band. Endpoint smoothness is within that band, not a claim about
an arbitrary extension outside it. -/
theorem fixedEvolution_contMDiffOn (s : T) :
    ContMDiffOn IX IH ∞ (F.fixedEvolution s) ((Set.univ : Set M) ×ˢ Set.Icc (0:ℝ) 1) := by
  apply contMDiffOn_infty.mpr
  intro n
  rintro ⟨p,t⟩ hpt
  let D := (Set.univ : Set M) ×ˢ Set.Icc (0:ℝ) 1
  have hD : (p,t) ∈ D := hpt
  let v : T := ⟨t,hD.2⟩
  let Y : M → M := fun y => F.eval ((s,y),v)
  have hY : ContMDiffAt IH IH n Y p := F.fixedTime_contMDiffAt_finite hA hB hη s v p n
  obtain ⟨P,O,hOo,hOc,hOD,hOs⟩ := F.finite_patch_at_phase hA hB hη s v p n
  let Q : M × ℝ → (ℝ × M) × ℝ := fun z => ((t,Y z.1),z.2-t)
  have h1 : ContMDiffAt IX IR n (fun _ : M × ℝ => t) (p,t) := contMDiffAt_const
  have h2 : ContMDiffAt IX IH n (fun z : M × ℝ => Y z.1) (p,t) := by
    have hfst : ContMDiffAt IX IH n (@Prod.fst M ℝ) (p,t) := contMDiffAt_fst
    exact ContMDiffAt.comp (f := @Prod.fst M ℝ) (g := Y) (p,t) hY hfst
  have h3 : ContMDiffAt IX IR n (fun z : M × ℝ => z.2-t) (p,t) := by
    have hShift : ContMDiff IR IR n (fun u : ℝ => u-t) :=
      (show ContDiff ℝ n (fun u : ℝ => u-t) from contDiff_id.sub contDiff_const).contMDiff
    have hsnd : ContMDiffAt IX IR n (@Prod.snd M ℝ) (p,t) := contMDiffAt_snd
    exact ContMDiffAt.comp (f := @Prod.snd M ℝ) (g := fun u : ℝ => u-t)
      (p,t) (hShift t) hsnd
  have hQ : ContMDiffAt IX IT n Q (p,t) := (h1.prodMk h2).prodMk h3
  have hqO : Q (p,t) ∈ O := by
    change ((t,Y p),t-t) ∈ O
    rw [sub_self]
    exact hOc
  have hp : ContMDiffAt IT IH n P.eval (Q (p,t)) :=
    (hOs _ hqO).contMDiffAt (hOo.mem_nhds hqO)
  have hOut : ContMDiffAt IX IH n (P.eval ∘ Q) (p,t) := hp.comp (p,t) hQ
  apply hOut.contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hD
  have hqN : ∀ᶠ z in 𝓝 (p,t), Q z ∈ O := hQ.continuousAt (hOo.mem_nhds hqO)
  have hqD : ∀ᶠ z in 𝓝[D] (p,t), Q z ∈ O := hqN.filter_mono nhdsWithin_le_nhds
  have hDmem : ∀ᶠ z in 𝓝[D] (p,t), z ∈ D := self_mem_nhdsWithin
  filter_upwards [hqD,hDmem] with z hz hzD
  let w : T := ⟨z.2,hzD.2⟩
  have hq := hOD hz
  have he := F.eval_patch hA hB hη P (s,z.1) v w hq.1 hq.2
  change F.fixedEvolution s (z.1,w.val) = P.eval (Q z)
  rw [fixedEvolution_at_legal]
  exact he

/-- The previously verified actual time-map homeomorphism has
smooth forward and inverse maps. Its inverse is exactly the
fixed-start comparison run from the other physical time. -/
theorem timeHomeomorph_contMDiff (s t : T) :
    ContMDiff IH IH ∞ (F.timeHomeomorph hA hB hη s t) ∧
      ContMDiff IH IH ∞ (F.timeHomeomorph hA hB hη s t).symm :=
  ⟨F.fixedTime_contMDiff hA hB hη s t,F.fixedTime_contMDiff hA hB hη t s⟩

end NativeMoserComparisonCurves
end FixedComparison
end CannasHarness.Smooth.Ch30NativeMoser
