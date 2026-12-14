import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualRelativeAffineSlope

variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option backward.isDefEq.respectTransparency true in
theorem actualCenteredAffine_hasFDerivAt (L:V→L[ℝ]ℝ) (q x:V) (c:ℝ) :
    HasFDerivAt (fun v↦c+L (v-q)) L x := by
  have hL := ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=V) (F:=ℝ) (x:=x) L
  exact ((hL.sub_const (L q)).const_add c).congr_of_eventuallyEq
    (Eventually.of_forall fun v↦congrArg (c+·) (_root_.map_sub L v q))

/-- A genuine zero within differential on a relatively open part
of a full-dimensional convex physical set gives local constancy
there. Only the local ball intersections are required convex. -/
theorem actualRelativeZeroWithinDerivative_locallyConstant
    (P U:Set V) (hP:Convex ℝ P) (hi:(interior P).Nonempty) (hU:IsOpen U)
    (f:V→ℝ) (hF:∀v∈P∩U,HasFDerivWithinAt f (0:V→L[ℝ]ℝ) (P∩U) v) :
    IsLocallyConstant (fun x:↥(P∩U)↦f x) := by
  refine (IsLocallyConstant.iff_exists_open _).2 ?_
  intro x
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hU x.val x.property.2
  let B := ball x.val ε
  have hB : IsOpen B := isOpen_ball
  have hxB : x.val∈B := mem_ball_self hε
  have hD : ∀z∈P∩B,HasFDerivWithinAt f (0:V→L[ℝ]ℝ) (P∩B) z := by
    intro z hz
    exact (hF z ⟨hz.1,he hz.2⟩).mono (fun _ hu↦⟨hu.1,he hu.2⟩)
  have hn := (uniqueDiffOn_convex hP hi).inter hB
  refine ⟨(Subtype.val:↥(P∩U)→V) ⁻¹' B,hB.preimage continuous_subtype_val,hxB,?_⟩
  intro y hy
  exact (hP.inter (convex_ball x.val ε)).is_const_of_fderivWithin_eq_zero
    (fun z hz↦(hD z hz).differentiableWithinAt)
    (fun z hz↦(hD z hz).fderivWithin (hn z hz))
    ⟨y.property.1,hy⟩ ⟨x.property.1,hxB⟩

set_option backward.isDefEq.respectTransparency true in
/-- The true affine comparison holds on a preconnected relative
open overlap, even if the overlap itself is not convex. -/
theorem actualRelativeConstantWithinSlope_affine
    (P U:Set V) (hP:Convex ℝ P) (hi:(interior P).Nonempty) (hU:IsOpen U)
    (hC:IsPreconnected (P∩U)) (q:V) (hq:q∈P∩U) (f:V→ℝ) (L:V→L[ℝ]ℝ)
    (hF:∀v∈P∩U,HasFDerivWithinAt f L (P∩U) v) :
    EqOn f (fun v↦f q+L (v-q)) (P∩U) := by
  let g := fun v↦f v-L (v-q)
  have hg : ∀v∈P∩U,HasFDerivWithinAt g (0:V→L[ℝ]ℝ) (P∩U) v := by
    intro v hv
    have hL : HasFDerivWithinAt (fun z:V↦L (z-q)) L (P∩U) v := by
      simpa only [zero_add] using (actualCenteredAffine_hasFDerivAt L q v 0).hasFDerivWithinAt
    have h := (hF v hv).sub hL
    rw [sub_self] at h
    exact h
  have hl := actualRelativeZeroWithinDerivative_locallyConstant P U hP hi hU g hg
  letI : PreconnectedSpace ↥(P∩U) := isPreconnected_iff_preconnectedSpace.mp hC
  intro v hv
  have he : g v=g q := hl.apply_eq_of_preconnectedSpace ⟨v,hv⟩ ⟨q,hq⟩
  change f v=f q+L (v-q)
  dsimp [g] at he
  rw [sub_self,_root_.map_zero,sub_zero] at he
  linarith

#print axioms actualRelativeZeroWithinDerivative_locallyConstant
#print axioms actualRelativeConstantWithinSlope_affine
end CannasHarness.Chapter28ActualRelativeAffineSlope
