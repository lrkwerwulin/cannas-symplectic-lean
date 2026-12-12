import CannasHarness.Chapter28CompactPatchSegmentLift
import Mathlib.Topology.Order.Compact

/-! A genuine local supporting linear halfspace of a convex set
supports the ENTIRE set. Actual positive small parameter is
constructed; no global support is silently assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28ConvexLocalHalfspaceGlobal
open CannasHarness.Chapter28CompactPatchSegmentLift
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem actual_convex_local_halfspace_supports_global (P : Set V) (hP : Convex ℝ P)
    (x : V) (hx : x∈P) (L : V→L[ℝ]ℝ) (r : ℝ) (hr : 0<r)
    (hLocal : ∀z : V,z∈P→z∈Metric.ball x r→L (z-x)≤0) :
    ∀y : V,y∈P→L (y-x)≤0 := by
  intro y hy
  let gamma := Path.segment x y
  obtain ⟨t,ht0,ht1,hball,_hball'⟩ := exists_common_positive_path_time gamma gamma
    (Metric.ball x r) Metric.isOpen_ball (Metric.mem_ball_self hr)
  have ht : t∈Icc (0 : ℝ) 1 := ⟨ht0.le,ht1.le⟩
  let z := AffineMap.lineMap x y t
  have hzP : z∈P := hP.lineMap_mem hx hy ht
  have hzBall : z∈Metric.ball x r := by
    change (Path.segment x y).extend t∈Metric.ball x r at hball
    rw [Path.extend_apply _ ht,Path.segment_apply] at hball
    exact hball
  have hlin : L (z-x)=t*L (y-x) := by
    change L (AffineMap.lineMap x y t-x)=t*L (y-x)
    rw [AffineMap.lineMap_apply_module',add_sub_cancel_right,L.map_smul,smul_eq_mul]
  have h := hLocal z hzP hzBall
  rw [hlin] at h
  exact (mul_le_mul_iff_right₀ ht0).mp (by simpa only [mul_zero] using h)

/-- From actual convex local pieces, a CLOSED nonempty set equals the
intersection of its genuinely supporting pieces. Finite indexing is
NOT needed for this lemma; compactness later extracts finite pieces. -/
theorem actual_closed_set_eq_inter_supporting_pieces {I : Type*}
    (P : Set V) (hP : IsClosed P) (hne : P.Nonempty)
    (C U : I→Set V) (hC : ∀i,Convex ℝ (C i)) (hU : ∀i,IsOpen (U i))
    (hSupport : ∀i,P⊆C i) (hLocal : ∀i,C i∩U i⊆P) (hCover : P⊆⋃i,U i) :
    P=⋂i,C i := by
  apply Set.Subset.antisymm
  · intro v hv
    exact mem_iInter.mpr (fun i ↦ hSupport i hv)
  · intro v hv
    by_contra hvP
    obtain ⟨p,hp⟩ := hne
    have hCont : Continuous (fun t : ℝ ↦ AffineMap.lineMap p v t) := by
      simp only [AffineMap.lineMap_apply_module']
      fun_prop
    let T : Set ℝ := Icc 0 1 ∩ (fun t : ℝ ↦ AffineMap.lineMap p v t) ⁻¹' P
    have hT : IsCompact T := isCompact_Icc.inter_right (hP.preimage hCont)
    have hTne : T.Nonempty := ⟨0,⟨by simp,by simpa only [Set.mem_preimage,AffineMap.lineMap_apply_zero] using hp⟩⟩
    obtain ⟨t,ht⟩ := hT.exists_isGreatest hTne
    have ht1 : t<1 := by
      rcases lt_or_eq_of_le ht.1.1.2 with hlt|heq
      · exact hlt
      · exact False.elim (hvP (by simpa only [Set.mem_preimage,heq,AffineMap.lineMap_apply_one] using ht.1.2))
    let b := AffineMap.lineMap p v t
    have hbP : b∈P := ht.1.2
    obtain ⟨i,hbi⟩ := mem_iUnion.mp (hCover hbP)
    let gamma := Path.segment b v
    obtain ⟨e,he0,he1,hUi,_hUi'⟩ := exists_common_positive_path_time gamma gamma (U i) (hU i) hbi
    have he : e∈Icc (0 : ℝ) 1 := ⟨he0.le,he1.le⟩
    have hcC : AffineMap.lineMap b v e∈C i := (hC i).lineMap_mem (hSupport i hbP) (mem_iInter.mp hv i) he
    have hcU : AffineMap.lineMap b v e∈U i := by
      change (Path.segment b v).extend e∈U i at hUi
      rw [Path.extend_apply _ he,Path.segment_apply] at hUi
      exact hUi
    have hcP : AffineMap.lineMap b v e∈P := hLocal i ⟨hcC,hcU⟩
    let s : ℝ := 1-(1-e)*(1-t)
    have hst : t<s := by dsimp [s];nlinarith
    have hs0 : 0≤s := ht.1.1.1.trans hst.le
    have hs1 : s≤1 := by dsimp [s];nlinarith [mul_nonneg (sub_nonneg.mpr he1.le) (sub_nonneg.mpr ht1.le)]
    have hsP : AffineMap.lineMap p v s∈P := by
      change AffineMap.lineMap (AffineMap.lineMap p v t) v e∈P at hcP
      rw [AffineMap.lineMap_lineMap_left] at hcP
      exact hcP
    have hmax : s≤t := ht.2 ⟨⟨hs0,hs1⟩,hsP⟩
    exact (not_le_of_gt hst) hmax

end CannasHarness.Chapter28ConvexLocalHalfspaceGlobal
