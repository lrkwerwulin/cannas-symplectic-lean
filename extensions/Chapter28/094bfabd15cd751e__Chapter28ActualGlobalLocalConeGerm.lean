import CannasHarness.Chapter28RawOriginalGlobalMomentConvexity

/-! Upgrade a true source orbit chart to a genuine germ of the GLOBAL
moment image. Compactness and global injectivity construct a target
ball excluding all remote source points outside the chart. No global
moment-saturation of the old local comparison image is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28ActualGlobalLocalConeGerm
variable {X V : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (f : X→V) (hf : Continuous f) (hInj : Function.Injective f)
  (q : X) (W : TopologicalSpace.Opens X) (hq : q∈W)
  (C : Set V) (r : ℝ) (hr : 0<r)
  (e : W ≃ₜ {v : V | v∈C ∧ v∈Metric.ball 0 r})
  (he : ∀z : W,(e z).val=f z.val-f q)
omit [NormedSpace ℝ V] in
include hf hInj hq hr he in
theorem actual_global_image_local_cone_ball :
    ∃delta : ℝ,0<delta ∧
      Set.range f ∩ Metric.ball (f q) delta=
        {v : V | v-f q∈C} ∩ Metric.ball (f q) delta := by
  have hClosed : IsClosed (f '' (W : Set X)ᶜ) :=
    ((W.isOpen.isClosed_compl).isCompact.image hf).isClosed
  have hbase : f q∈(f '' (W : Set X)ᶜ)ᶜ := by
    rintro ⟨z,hz,heq⟩
    exact hz ((hInj heq).symm ▸ hq)
  have hOpen : IsOpen ((f '' (W : Set X)ᶜ)ᶜ ∩ Metric.ball (f q) r) :=
    hClosed.isOpen_compl.inter Metric.isOpen_ball
  obtain ⟨delta,hd,hBall⟩ := Metric.mem_nhds_iff.mp
    (hOpen.mem_nhds ⟨hbase,Metric.mem_ball_self hr⟩)
  refine ⟨delta,hd,?_⟩
  ext v
  constructor
  · rintro ⟨⟨z,rfl⟩,hzBall⟩
    have hzW : z∈W := by
      by_contra hnot
      exact (hBall hzBall).1 ⟨z,hnot,rfl⟩
    refine ⟨?_,hzBall⟩
    change f z-f q∈C
    rw [← he ⟨z,hzW⟩]
    exact (e ⟨z,hzW⟩).property.1
  · rintro ⟨hvC,hvBall⟩
    have hvR : v∈Metric.ball (f q) r := (hBall hvBall).2
    let vv : {v : V | v∈C ∧ v∈Metric.ball 0 r} := ⟨v-f q,hvC,by
      simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hvR⟩
    let z : W := e.symm vv
    have hvv : (e z).val=v-f q := congrArg Subtype.val (e.apply_symm_apply vv)
    have hz : f z.val-f q=v-f q := (he z).symm.trans hvv
    have hz' : f z.val=v := by
      have h := congrArg (fun w : V ↦ w+f q) hz
      simpa only [sub_add_cancel] using h
    exact ⟨⟨z.val,hz'⟩,hvBall⟩

end CannasHarness.Chapter28ActualGlobalLocalConeGerm
