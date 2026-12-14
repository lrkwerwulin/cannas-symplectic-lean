import CannasHarness.Chapter11HoferNativeLemma20C0ActualAngleTransfer

/-! One compact relative C⁰ homotopy of actual nonzero boundary
loops preserves their genuine angular increment. Intermediate
boundary loops are not assumed differentiable. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Metric Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

local notation "J" => (Icc (0:ℝ) 1)

theorem native_hofer_nonzero_C0_boundary_family_uniform_relative_closeness
    {X : Type*} [MetricSpace X] {S : Set X} (hS : IsCompact S)
    (q : X→ℝ→ℂ) (hCont : ContinuousOn (fun z : X×ℝ=>q z.1 z.2) (S×ˢJ))
    (hN : ∀ s∈S,∀ t∈J,q s t≠0) :
    ∃ δ>0,∀ u∈S,∀ v∈S,dist v u<δ→∀ t∈J,‖q v t-q u t‖<‖q u t‖ := by
  let T := S×ˢJ
  let Q := fun z : X×ℝ=>q z.1 z.2
  have hT : IsCompact T := hS.prod isCompact_Icc
  have hPos (z : X×ℝ) (hz : z∈T) : 0<‖Q z‖ :=
    norm_pos_iff.mpr (hN z.1 hz.1 z.2 hz.2)
  obtain ⟨ε,hε,hL⟩ := hT.exists_forall_le' hCont.norm hPos
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp
    (hT.uniformContinuousOn_of_continuous hCont) ε hε
  refine ⟨δ,hδ,?_⟩
  intro u hu v hv huv t ht
  have hProd : dist (v,t) (u,t)<δ := by
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    exact huv
  have hD := hU (v,t) ⟨hv,ht⟩ (u,t) ⟨hu,ht⟩ hProd
  change dist (q v t) (q u t)<ε at hD
  rw [dist_eq_norm] at hD
  exact hD.trans_le (hL (u,t) ⟨hu,ht⟩)

theorem native_hofer_actual_C0_nonzero_boundary_homotopy_preserves_angle_class
    {X : Type*} [MetricSpace X] {S : Set X} (hS : IsCompact S) (hConn : IsPreconnected S)
    (q : X→ℝ→ℂ) (hCont : ContinuousOn (fun z : X×ℝ=>q z.1 z.2) (S×ˢJ))
    (hLoop : ∀ s∈S,q s 1=q s 0) (hN : ∀ s∈S,∀ t∈J,q s t≠0)
    {u v : X} (hu : u∈S) (hv : v∈S) (m : ℝ) :
    nativeHoferBoundaryHasActualAngleIncrement (q u) m ↔
      nativeHoferBoundaryHasActualAngleIncrement (q v) m := by
  obtain ⟨δ,hδ,hUniform⟩ := native_hofer_nonzero_C0_boundary_family_uniform_relative_closeness hS q hCont hN
  have hRow (u : X) (hu : u∈S) : ContinuousOn (q u) J :=
    hCont.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun t ht=>⟨hu,ht⟩)
  let F := fun s : X=>nativeHoferBoundaryHasActualAngleIncrement (q s) m
  have hLocal (a : X) (ha : a∈S) : ∃ ε>0,∀ b∈S,dist b a<ε→F b=F a := by
    refine ⟨δ,hδ,?_⟩
    intro b hb hDist
    exact propext ⟨native_hofer_boundary_transfer_actual_angle_increment_of_close
      (hRow b hb) (hRow a ha) (hLoop b hb) (hLoop a ha)
      (hUniform b hb a ha (by simpa only [dist_comm] using hDist)),
      native_hofer_boundary_transfer_actual_angle_increment_of_close
        (hRow a ha) (hRow b hb) (hLoop a ha) (hLoop b hb)
        (hUniform a ha b hb hDist)⟩
  have he : F u=F v := native_hofer_metric_relatively_local_constant_preconnected hConn F hLocal hu hv
  exact Iff.of_eq he

#print axioms native_hofer_nonzero_C0_boundary_family_uniform_relative_closeness
#print axioms native_hofer_actual_C0_nonzero_boundary_homotopy_preserves_angle_class
end CannasHarness.Smooth.Ch11HoferNativeBubble
