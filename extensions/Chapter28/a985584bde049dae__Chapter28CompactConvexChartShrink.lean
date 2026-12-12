import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Linarith

/-! Actual compact convex chart shrink: a closed-cone/open-ball
homeomorphism for the literal normalized map constructs a compact
moment-injective patch with convex image and with the base point in
its interior. This supplies closed patches for a global length route;
it is not a local-to-global convexity theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28CompactConvexChartShrink
variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (f : X→V) (hf : Continuous f) (p : X) (W : TopologicalSpace.Opens X) (hp : p∈W)
  (C : Set V) (hC : IsClosed C) (hConv : Convex ℝ C) (r : ℝ) (hr : 0<r)
  (e : W ≃ₜ {v : V | v∈C ∧ v∈Metric.ball 0 r})
  (he : ∀q : W,(e q).val=f q.val-f p)
include hf hp hC hConv hr he in
theorem exists_compact_convex_chart_shrink :
    ∃K : Set X,IsCompact K ∧ p∈interior K ∧ Convex ℝ (f '' K) ∧ Set.InjOn f K := by
  have hhalf : r/2<r := by linarith
  have hpos : 0<r/2 := by linarith
  let A : Set V := C ∩ Metric.closedBall 0 (r/2)
  have hA : IsCompact A := (isCompact_closedBall (0 : V) (r/2)).inter_left hC
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let into : A→{v : V | v∈C ∧ v∈Metric.ball 0 r} := fun a ↦
    ⟨a.val,a.property.1,lt_of_le_of_lt (Metric.mem_closedBall.mp a.property.2) hhalf⟩
  have hInto : Continuous into := continuous_subtype_val.subtype_mk _
  let s : A→X := fun a ↦ (e.symm (into a)).val
  have hs : Continuous s := continuous_subtype_val.comp (e.symm.continuous.comp hInto)
  let K : Set X := Set.range s
  have hKW : K⊆(W : Set X) := by rintro x ⟨a,rfl⟩;exact (e.symm (into a)).property
  have hImage : f '' K=(fun v : V ↦ f p+v) '' A := by
    ext v
    constructor
    · rintro ⟨x,⟨a,rfl⟩,rfl⟩
      refine ⟨a.val,a.property,?_⟩
      have hex : (e (e.symm (into a))).val=a.val := congrArg Subtype.val (e.apply_symm_apply (into a))
      have hm : f (s a)-f p=a.val := (he (e.symm (into a))).symm.trans hex
      exact (add_comm (f p) a.val).trans (eq_add_of_sub_eq hm).symm
    · rintro ⟨a,ha,rfl⟩
      refine ⟨s ⟨a,ha⟩,⟨⟨a,ha⟩,rfl⟩,?_⟩
      have hex : (e (e.symm (into ⟨a,ha⟩))).val=a := congrArg Subtype.val (e.apply_symm_apply (into ⟨a,ha⟩))
      have hm : f (s ⟨a,ha⟩)-f p=a := (he (e.symm (into ⟨a,ha⟩))).symm.trans hex
      exact (eq_add_of_sub_eq hm).trans (add_comm a (f p))
  have hOpen : IsOpen ((W : Set X) ∩ (fun x : X ↦ f x-f p) ⁻¹' Metric.ball 0 (r/2)) :=
    W.isOpen.inter ((hf.sub continuous_const).isOpen_preimage _ Metric.isOpen_ball)
  have hpO : p∈(W : Set X) ∩ (fun x : X ↦ f x-f p) ⁻¹' Metric.ball 0 (r/2) :=
    ⟨hp,by change f p-f p∈Metric.ball 0 (r/2);rw [sub_self];exact Metric.mem_ball_self hpos⟩
  have hOK : (W : Set X) ∩ (fun x : X ↦ f x-f p) ⁻¹' Metric.ball 0 (r/2)⊆K := by
    intro x hx
    have hCone : f x-f p∈C := (he ⟨x,hx.1⟩) ▸ (e ⟨x,hx.1⟩).property.1
    let a : A := ⟨f x-f p,hCone,Metric.ball_subset_closedBall hx.2⟩
    have hin : into a=e ⟨x,hx.1⟩ := Subtype.ext (he ⟨x,hx.1⟩).symm
    refine ⟨a,?_⟩
    change (e.symm (into a)).val=x
    rw [hin,e.symm_apply_apply]
  refine ⟨K,isCompact_range hs,interior_maximal hOK hOpen hpO,?_,?_⟩
  · rw [hImage]
    exact (hConv.inter (convex_closedBall (0 : V) (r/2))).translate (f p)
  · intro x hx y hy hm
    have heq : e ⟨x,hKW hx⟩=e ⟨y,hKW hy⟩ := Subtype.ext (by rw [he,he,hm])
    exact congrArg Subtype.val (e.injective heq)

end CannasHarness.Chapter28CompactConvexChartShrink
