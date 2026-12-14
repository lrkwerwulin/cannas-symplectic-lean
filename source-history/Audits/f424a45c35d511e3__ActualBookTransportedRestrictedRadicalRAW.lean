import CannasHarness.Chapter30ActualTransportedRestrictedRadical
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace RankTwoRestrictedOrbitAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem ha : |(1/2:ℝ)| < (1:ℝ) := by norm_num
private def t : ↥(bookActualClockOpens Y 1) := bookActualMarkedAxisClock (1/2) ha 1
private def a : Y := Pi.single 0 2 + Pi.single 1 (-3)

variable {G E F M : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : M → Y} {hInv : ∀ (g : G) x, μ (g • x)=μ x} {c : Y}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualRankTwoRestrictedRadicalProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c) Y (↥(bookActualClockOpens Y 1))

/-- The real nonzero mixed marked direction gives a nonzero
radical vector at the genuine nonreference physical rank-two
level, not at a separately supplied quotient tensor. -/
theorem audit_rank_two_nonzero_actual_radical_direction
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace G] [ChartedSpace V G]
    (m : Y ≃L[ℝ] V) (P : BookActualMomentBandHomeo μ hInv c 1)
    (Ω : BookNativeTwoForm E M)
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c 1,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun y : U => (P.physical.symm y).1))
    (y : Lt)
    (hOrbit : ContMDiffAt 𝓘(ℝ,V) IE ∞ (fun g : G => g • y.val) (1:G))
    (hΩ : ∀ v : E, (∀ w : E, Ω y.val ![v,w] = 0) → v = 0)
    (hHam : ∀ (a' : Y) (v : E),
      Ω y.val ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val a',v] =
        ∑ k, a' k * (show Y from mfderiv IE IY μ y.val v) k) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    let X := bookActualTransportedMarkedOrbitJet (F:=F) t P m y
    μ y.val = c + Pi.single 1 (1/2:ℝ) ∧ X a ≠ 0 ∧
      ∀ w : F, bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω y ![X a,w] = 0 := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let X := bookActualTransportedMarkedOrbitJet (F:=F) t P m y
  obtain ⟨hX,hRad⟩ := book_actual_transported_restricted_radical t P m Ω hμ hF hB y hOrbit hΩ hHam (X a)
  refine ⟨y.property,?_,hRad.mpr ⟨a,rfl⟩⟩
  intro h
  have h0 : a = 0 := hX (h.trans X.map_zero.symm)
  have hAxis := congrFun h0 (0:Fin 2)
  norm_num [a,Pi.single_apply] at hAxis

/-- A literal translated tangent-pair evaluation of the true
transported restriction, in the ambient invariant case. -/
theorem audit_rank_two_actual_restriction_translation
    (P : BookActualMomentBandHomeo μ hInv c 1) (Ω : BookNativeTwoForm E M)
    (hμ : Continuous μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c 1,Metric.isOpen_ball.preimage hμ⟩
      ContMDiff IE IF ∞ (fun y : U => (P.physical.symm y).1))
    (g : G) (hg : ContMDiff IE IE ∞ (fun x : M => g • x))
    (hΩg : bookNativeTwoPullback (E:=E) (F:=E) (fun x : M => g • x) Ω = Ω)
    (y : Lt) (v : Fin 2 → F) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω (g • y)
        ((mfderiv IF IF (fun y' : Lt => g • y') y : F →L[ℝ] F) ∘ v) =
      bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω y v := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  have h := book_actual_transported_restricted_translation_invariant t P Ω hμ hF hB g hg hΩg
  exact congrArg (fun S : BookNativeTwoForm F Lt => S y v) h

end RankTwoRestrictedOrbitAudit

#print axioms bookTwoTensorLeftContraction
#print axioms book_two_tensor_left_contraction_apply
#print axioms book_marked_clock_covector_axis_sum
#print axioms book_marked_hamiltonian_kernel_orthogonal
#print axioms book_marked_hamiltonian_orbit_injective
#print axioms book_actual_transported_level_local_retraction
#print axioms book_actual_transported_level_smooth_factor_at
#print axioms bookActualMarkedAmbientOrbitJet
#print axioms bookActualTransportedMarkedOrbitJet
#print axioms book_actual_transported_orbit_smooth_at_one
#print axioms book_actual_transported_marked_orbit_inclusion_jet
#print axioms bookActualTransportedRestrictedTwoTensor
#print axioms book_actual_transported_restricted_two_pair
#print axioms book_actual_transported_restricted_radical
#print axioms book_actual_transported_restricted_translation_invariant
#print axioms RankTwoRestrictedOrbitAudit.audit_rank_two_nonzero_actual_radical_direction
#print axioms RankTwoRestrictedOrbitAudit.audit_rank_two_actual_restriction_translation
end Cannas.ActualBookNearbyFree
