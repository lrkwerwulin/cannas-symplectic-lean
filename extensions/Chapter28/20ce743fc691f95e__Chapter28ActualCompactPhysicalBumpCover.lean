import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7500000
noncomputable section
open Set Function Metric
open scoped ContDiff Topology BigOperators
namespace CannasHarness.Chapter28ActualCompactPhysicalBumpCover

variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- An actual finite smooth bump completion. Its value is one on
an ordinary open neighborhood of a compact set, takes values in
[0,1] and has actual compact support inside the specified open
physical window. Compactness is used for a genuine finite choice. -/
theorem exists_actualCompactPhysicalBumpCover
    (K W:Set V) (hK:IsCompact K) (hW:IsOpen W) (hKW:K⊆W) :
    ∃(χ:V→ℝ) (O:Set V),ContDiff ℝ ∞ χ ∧ IsOpen O ∧ K⊆O ∧ O⊆W ∧
      IsCompact (tsupport χ) ∧ tsupport χ⊆W ∧ EqOn χ (fun _↦1) O ∧
      (∀x:V,χ x∈Icc (0:ℝ) 1) := by
  classical
  have chooseB (x:K) : ∃B:ContDiffBump x.val,closedBall x.val B.rOut⊆W := by
    obtain ⟨ε,he,hε⟩ := Metric.isOpen_iff.mp hW x.val (hKW x.property)
    let B : ContDiffBump x.val := ⟨ε/4,ε/2,by linarith,by linarith⟩
    exact ⟨B,(closedBall_subset_ball (by dsimp [B]; linarith)).trans hε⟩
  choose B hBW using chooseB
  let U (i:K) := ball i.val (B i).rIn
  have hU (i:K) : IsOpen (U i) := isOpen_ball
  have hUC (i:K) : U i⊆tsupport (B i:V→ℝ) := by
    rw [(B i).tsupport_eq]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall (B i).rIn_lt_rOut.le)
  have hcover : K⊆⋃ i:K,U i := fun x hx↦mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (B ⟨x,hx⟩).rIn_pos⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU hcover
  let L := ⋃ i∈s,tsupport (B i:V→ℝ)
  let O := ⋃ i∈s,U i
  let χ := fun v:V↦1-∏ i∈s,(1-(B i) v)
  have hp : ContDiff ℝ ∞ (fun v:V↦∏ i∈s,(1-(B i) v)) :=
    contDiff_prod (fun i _↦contDiff_const.sub (B i).contDiff)
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub hp
  have hL : IsCompact L := s.isCompact_biUnion (fun i _↦by
    rw [(B i).tsupport_eq]
    exact isCompact_closedBall _ _)
  have hLW : L⊆W := by
    intro v hv
    obtain ⟨i,_,hvi⟩ := mem_iUnion₂.mp hv
    exact hBW i ((B i).tsupport_eq ▸ hvi)
  have hOL : O⊆L := fun _ hv↦by
    obtain ⟨i,hi,hvi⟩ := mem_iUnion₂.mp hv
    exact mem_iUnion₂.mpr ⟨i,hi,hUC i hvi⟩
  have hS : tsupport χ⊆L := by
    refine closure_minimal ?_ hL.isClosed
    intro v hv
    by_contra hn
    have hZ (i:K) (hi:i∈s) : (B i) v=0 :=
      image_eq_zero_of_notMem_tsupport (fun h↦hn (mem_iUnion₂.mpr ⟨i,hi,h⟩))
    have he : (∏ i∈s,(1-(B i) v))=1 :=
      Finset.prod_eq_one (fun i hi↦by rw [hZ i hi,sub_zero])
    change χ v≠0 at hv
    exact hv (sub_eq_zero.mpr he.symm)
  refine ⟨χ,O,hχ,isOpen_biUnion (fun i _↦hU i),hs,hOL.trans hLW,
    hL.of_isClosed_subset isClosed_closure hS,hS.trans hLW,?_,?_⟩
  · intro v hv
    obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp hv
    have hBi : (B i) v=1 := (B i).one_of_mem_closedBall (ball_subset_closedBall hv)
    have hzero : (∏ j∈s,(1-(B j) v))=0 := Finset.prod_eq_zero hi (sub_eq_zero.mpr hBi.symm)
    change 1-(∏ j∈s,(1-(B j) v))=1
    rw [hzero,sub_zero]
  · intro v
    have hN (i:K) (_:i∈s) : 0≤1-(B i) v := sub_nonneg.mpr (B i).le_one
    have hU (i:K) (_:i∈s) : 1-(B i) v≤1 := sub_le_self _ (B i).nonneg
    exact ⟨sub_nonneg.mpr (Finset.prod_le_one hN hU),sub_le_self _ (Finset.prod_nonneg hN)⟩

#print axioms exists_actualCompactPhysicalBumpCover
end CannasHarness.Chapter28ActualCompactPhysicalBumpCover
