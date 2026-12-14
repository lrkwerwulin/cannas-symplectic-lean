import CannasHarness.Chapter30ActualTransportedReducedTwoTensor
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace ActualRankTwoReducedTensorAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem ht : |(1/2:ℝ)| < (1:ℝ) := by norm_num
private def t : ↥(bookActualClockOpens Y 1) := bookActualMarkedAxisClock (1/2) ht 1

variable {G E F H V M : Type*} [Group G] [TopologicalSpace M] [T2Space M] [MulAction G M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G]
  {μ : M → Y} {hInv : ∀ (g : G) x, μ (g • x)=μ x} {c : Y}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "p" => (bookBandOrbitClass G : Lt → Qt)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IV" => 𝓘(ℝ,V)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualRankTwoReducedTensorAuditProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c) Y (↥(bookActualClockOpens Y 1))

/-- On the original nonzero rank-two clock slice, the constructed
tensor is nondegenerate and testing any two actual split lifts at
any representatives gives precisely the same signed ambient
pairing. Neither lifted pairing is a supplied reduced tensor. -/
theorem audit_rank_two_actual_reduced_pair_original_representatives
    (m : Y ≃L[ℝ] V) (P : BookActualMomentBandHomeo μ hInv c 1)
    (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (hFree₀ : ∀ (g : G) (z : L₀), g • z = z → g = 1)
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c 1,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun y : U => (P.physical.symm y).1))
    (hAct : ContMDiff ((IV).prod IE) IE ∞ (fun z : G×M => z.1 • z.2))
    (hInvΩ : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : M => g • x) Ω = Ω)
    (hΩ : ∀ (y : Lt) (v : E), (∀ w : E, Ω y.val ![v,w] = 0) → v = 0)
    (hHam : ∀ (y : Lt) (a : Y) (v : E),
      Ω y.val ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val a,v] =
        ∑ k, a k * (show Y from mfderiv IE IY μ y.val v) k) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    let γ := bookActualTransportedReducedTwoTensor t P Ω A₀
    let D : Lt → (F →L[ℝ] E) := mfderiv IF IE (Subtype.val : Lt → M)
    (∀ (b : Qt) (v : H), (∀ w : H, γ b ![v,w] = 0) → v = 0) ∧
    ∀ (b : Qt) (L L' : BookActualOrbitTangentLift (E:=F) (H:=H) G b) (v w : H),
      μ L.point.val = c + Pi.single 1 (1/2:ℝ) ∧
      μ L'.point.val = c + Pi.single 1 (1/2:ℝ) ∧
      Ω L.point.val ![D L.point (L.lift v),D L.point (L.lift w)] =
        γ b ![v,w] ∧
      γ b ![v,w] = Ω L'.point.val ![D L'.point (L'.lift v),D L'.point (L'.lift w)] := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let γ := bookActualTransportedReducedTwoTensor t P Ω A₀
  let β := bookActualTransportedRestrictedTwoTensor (F:=F) t P Ω
  obtain ⟨hg,hND,_⟩ := book_actual_transported_reduced_two_tensor t P m Ω A₀
    hFree₀ hμ hF hB hAct hInvΩ hΩ hHam
  refine ⟨hND,?_⟩
  intro b L L' v w
  have hh (K : BookActualOrbitTangentLift (E:=F) (H:=H) G b) :
      γ b ![v,w] = β K.point ![K.lift v,K.lift w] := by
    let B : F →L[ℝ] H := mfderiv IF IH p K.point
    have h := congrArg (fun Z : BookNativeTwoForm F Lt => Z K.point ![K.lift v,K.lift w]) hg
    change (γ (p K.point)).compContinuousLinearMap B
        ![K.lift v,K.lift w] = β K.point ![K.lift v,K.lift w] at h
    rw [book_actual_two_tensor_comp_pair] at h
    change γ (p K.point) ![mfderiv IF IH p K.point (K.lift v),mfderiv IF IH p K.point (K.lift w)] = _ at h
    simpa only [K.right_apply,K.class_eq] using h
  exact ⟨L.point.property,L'.point.property,
    (book_actual_transported_restricted_two_pair t P Ω _ _ _).symm.trans (hh L).symm,
    (hh L').trans (book_actual_transported_restricted_two_pair t P Ω _ _ _)⟩

end ActualRankTwoReducedTensorAudit

section NativeLiftAudit
variable {G E H X : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)

/-- Calibrate the local-section evaluation at an arbitrary truly
centered native germ, using its literal derivative, not an arbitrary
replacement of the representative or horizontal space. -/
theorem audit_centered_section_original_derivative_pair
    (A : BookFixedOrbitProjection (E:=E) (F:=H) G (X:=X)) (β : BookNativeTwoForm E X)
    (hT : ∀ g : G, ContMDiff IX IX ∞ (fun x : X => g • x))
    (hInv : ∀ g : G, bookNativeTwoPullback (E:=E) (F:=E) (fun x : X => g • x) β = β)
    (hRad : ∀ (x : X) (u : E), (∀ w : E, β x ![u,w] = 0) ↔ mfderiv IX IQ p x u = 0)
    (x : X) (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x) (v w : H) :
    let J : H →L[ℝ] E := mfderiv IQ IX S.germ (p x)
    mfderiv IX IQ p x (J v) = v ∧
      bookActualFixedOrbitReducedTwoTensor A β (p x) ![v,w] = β x ![J v,J w] :=
  ⟨(S.tangentLift A).right_apply v,
    book_actual_fixed_orbit_reduced_pair_of_lift A β hT hInv hRad (S.tangentLift A) v w⟩

end NativeLiftAudit

#print axioms BookActualOrbitTangentLift.right_apply
#print axioms bookActualFixedOrbitChosenTangentLift
#print axioms BookActualCenteredOrbitSection.germ_derivative_right
#print axioms BookActualCenteredOrbitSection.tangentLift
#print axioms book_actual_fixed_orbit_projection_translation_jet
#print axioms book_actual_two_tensor_comp_pair
#print axioms bookActualFixedOrbitReducedTwoTensor
#print axioms book_actual_fixed_orbit_pair_transport
#print axioms book_actual_fixed_orbit_reduced_two_pullback
#print axioms book_actual_fixed_orbit_reduced_two_unique
#print axioms book_actual_fixed_orbit_reduced_two_nondegenerate
#print axioms book_actual_fixed_orbit_reduced_pair_of_lift
#print axioms bookActualTransportedReducedTwoTensor
#print axioms book_actual_transported_restriction_radical_eq_ker_class
#print axioms book_actual_transported_reduced_two_tensor
#print axioms ActualRankTwoReducedTensorAudit.audit_rank_two_actual_reduced_pair_original_representatives
#print axioms audit_centered_section_original_derivative_pair
end Cannas.ActualBookNearbyFree
