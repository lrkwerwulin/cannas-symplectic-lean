import CannasHarness.Chapter28OriginalMultiSheetRadialSupport
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Set.Finite.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1350000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28OriginalOrbitFiniteConeLocalization
open CannasHarness.Chapter28OriginalMultiSheetRadialSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal open-segment definition of extreme points of the same
original range. This predicate has the defining expression of stock
Set.extremePoints, without importing that unavailable module. -/
def originalRangeExtremePoints (P : Set E) : Set E :=
  {x ∈ P | ∀ ⦃x₁⦄, x₁ ∈ P → ∀ ⦃x₂⦄, x₂ ∈ P →
    x ∈ openSegment ℝ x₁ x₂ → x₁ = x}

/-- The only possible true extreme point of P inside an actual cone
ball is its centre. Every other point is strictly inside a segment
of two physical points of P obtained by moving both ways on its ray. -/
theorem originalRangeExtremePoint_eq_cone_center (P C : Set E) (p : E) (ρ : ℝ)
    (hScale : ∀ ⦃d : E⦄, d ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • d ∈ C)
    (hG : ∀ d ∈ Metric.ball (0 : E) ρ, (p+d ∈ P ↔ d ∈ C))
    {q : E} (hq : q ∈ originalRangeExtremePoints P) (hBall : q ∈ Metric.ball p ρ) :
    q = p := by
  let d := q-p
  have hpd : p+d = q := by dsimp [d]; abel
  have hn : ‖d‖ < ρ := by simpa only [Metric.mem_ball,dist_eq_norm,d] using hBall
  have hdB : d ∈ Metric.ball (0 : E) ρ := mem_ball_zero_iff.mpr hn
  have hdP : p+d ∈ P := hpd.symm ▸ hq.1
  have hdC : d ∈ C := (hG d hdB).mp hdP
  obtain ⟨t,ht,ht₁,hT⟩ := exists_small_positive_ray_time d (ρ - ‖d‖) (sub_pos.mpr hn)
  have hTn : ‖t • d‖ < ρ - ‖d‖ := mem_ball_zero_iff.mp hT
  have htb : 0 < 1-t := sub_pos.mpr ht₁
  have htplus : 0 < 1+t := by linarith
  have hminusNorm : ‖(1-t) • d‖ < ρ := by
    rw [sub_smul,one_smul]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hplusNorm : ‖(1+t) • d‖ < ρ := by
    rw [add_smul,one_smul]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hmP : p+(1-t) • d ∈ P :=
    (hG _ (mem_ball_zero_iff.mpr hminusNorm)).mpr (hScale hdC htb)
  have hsP : p+(1+t) • d ∈ P :=
    (hG _ (mem_ball_zero_iff.mpr hplusNorm)).mpr (hScale hdC htplus)
  rw [sub_smul,one_smul,← add_sub_assoc,hpd] at hmP
  rw [add_smul,one_smul,← add_assoc,hpd] at hsP
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hseg : q ∈ openSegment ℝ (q-t • d) (q+t • d) :=
    mem_openSegment_sub_add (𝕜 := ℝ) q (t • d)
  have he := hq.2 hmP hsP hseg
  have hz : t • d = 0 := sub_eq_self.mp he
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left ht.ne')

section Generic
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Finiteness of the actual global vertex set follows directly from
all-center localizations, even if individual same-fibre cones are
not synchronized. No given finite H-description is used. -/
theorem actualRange_extremePoints_finite_of_allCenteredConeCharts
    (f : X → E) (hf : Continuous f) (w : ∀ x : X, OriginalOrbitCenteredConeChart f x) :
    (originalRangeExtremePoints (range f)).Finite := by
  classical
  let P := range f
  have hLocal (p : P) : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ q : E, q ∈ originalRangeExtremePoints P → q ∈ Metric.ball p.val ρ → q = p.val := by
    obtain ⟨s,_,ρ,hρ,hLoc⟩ := exists_actualFiniteOrbitConeLocalization f p.val hf (fun x => w x.val)
    let C : Set E := ⋃ i : s, (w i.val.val).cone
    have hScale (d : E) (hd : d ∈ C) (t : ℝ) (ht : 0 < t) : t • d ∈ C := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hd
      exact mem_iUnion.mpr ⟨i,(w i.val.val).cone_smul hi ht⟩
    refine ⟨ρ,hρ,fun q hq hqB => ?_⟩
    refine originalRangeExtremePoint_eq_cone_center P C p.val ρ
      (by
        intro d hd t ht
        exact hScale d hd t ht) ?_ hq hqB
    intro d hd
    exact (hLoc d hd).trans mem_iUnion.symm
  choose ρ hρ hCentre using hLocal
  have hCover : P ⊆ ⋃ p : P, Metric.ball p.val (ρ p) := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,Metric.mem_ball_self (hρ ⟨p,hp⟩)⟩
  have hComp : IsCompact P := isCompact_range hf
  obtain ⟨s,hs⟩ := hComp.elim_finite_subcover
    (fun p : P => Metric.ball p.val (ρ p)) (fun _ => Metric.isOpen_ball) hCover
  refine (s.finite_toSet.image (Subtype.val : P → E)).subset ?_
  intro q hq
  obtain ⟨p,hp,hBall⟩ := mem_iUnion₂.mp (hs hq.1)
  exact ⟨p,hp,(hCentre p q hq hBall).symm⟩
end Generic

section Original
variable {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]

/-- Finiteness on the literal original moment image after forming
the same genuine orbit quotient, with every native local cone
chart supplied there. No orbit-fibre connectedness is assumed. -/
theorem originalActualMoment_extremeValues_finite
    (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x) (hμ : Continuous μ)
    (w : ∀ x : MulAction.orbitRel.Quotient G M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x) :
    (originalRangeExtremePoints (range μ)).Finite := by
  have h := actualRange_extremePoints_finite_of_allCenteredConeCharts
    (originalOrbitMomentReadout μ hInv) (originalOrbitMomentReadout_continuous μ hInv hμ) w
  rwa [originalOrbitMomentReadout_range] at h
end Original

#print axioms originalRangeExtremePoint_eq_cone_center
#print axioms actualRange_extremePoints_finite_of_allCenteredConeCharts
#print axioms originalActualMoment_extremeValues_finite
end CannasHarness.Chapter28ActualRangeConeVertexFiniteness
