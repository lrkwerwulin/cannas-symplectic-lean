import CannasHarness.Chapter30ActualFixedPrincipalOverlapDiffeomorph
import CannasHarness.Chapter30ActualTransportedWholePrincipalPatch

/-! The exact two-chart transition on the original transported
individual regular moment level, using the separately verified
whole principal patches, not a supplied transition or a total
smooth-band structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1750000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

variable {ι G E F H M V : Type*} [Fintype ι] [DecidableEq ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [T2Space M]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "p" => (bookBandOrbitClass G : Lt → BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IV IH)
local instance bookActualNativeOverlapProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

omit [DecidableEq ι] in
/-- For any two centers in the same original physical level,
the two genuinely centered fixed-section patches have a smooth
literal gauge, and their restricted maps to their physical
intersection yield the indicated smooth, actual left-equivariant
transition and inverse. The common open need not be nonempty
unless the specified base opens actually meet. -/
theorem book_actual_transported_two_native_principal_overlap
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : ι → L₀ → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (hMul : ContMDiff ((IV).prod IV) IV ∞ (fun a : G×G => a.1*a.2)) (x y : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    let hFree := book_actual_transported_level_free t P D.freeReference
    ∃ (S : BookActualCenteredOrbitSection (E:=F) (H:=H) G x)
      (T : BookActualCenteredOrbitSection (E:=F) (H:=H) G y),
      let U := S.overlapBase T
      let W := bookNativeOrbitPreimage G U
      ∃ (eS eT : Diffeomorph IP IF (G × U) W ∞)
        (ψ : Diffeomorph IP IP (G × U) (G × U) ∞),
        W = S.saturation ⊓ T.saturation ∧
        ContMDiff IH IV ∞ (S.overlapGauge T hFree) ∧
        (∀ a : G × U,
          (eS a).val = a.1 • S.lift (Opens.inclusion inf_le_left a.2) ∧
          (eT a).val = a.1 • T.lift (Opens.inclusion inf_le_right a.2) ∧
          p (eS a).val = a.2.val ∧ p (eT a).val = a.2.val) ∧
        (∀ a : G × U,
          ψ a = (a.1 * S.overlapGauge T hFree a.2,a.2) ∧
          ψ.symm a = (a.1 * (S.overlapGauge T hFree a.2)⁻¹,a.2) ∧
          eT (ψ a) = eS a) ∧
        ∀ (g : G) (a : G × U), ψ (g*a.1,a.2) = (g*(ψ a).1,(ψ a).2) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let hFree := book_actual_transported_level_free t P D.freeReference
  let A := book_actual_transported_fixed_orbit_projection t P A₀
  have hAct : ContMDiff ((IV).prod IF) IF ∞ (fun z : G×Lt => z.1 • z.2) :=
    book_actual_transported_level_action_smooth t P D.smoothMoment.continuous
      K.smoothPhysical D.smoothInverseFirst D.smoothAction
  obtain ⟨S,eS,_,hS,_,_⟩ := book_actual_transported_whole_native_principal_patch P t m Ω A₀ D K hMul x
  obtain ⟨T,eT,_,hT,_,_⟩ := book_actual_transported_whole_native_principal_patch P t m Ω A₀ D K hMul y
  have hs : ContMDiff IF IV ∞ (S.phase hFree) := by
    have e : (Prod.fst ∘ eS.symm) = S.phase hFree :=
      funext fun z => congrArg Prod.fst (hS z)
    rw [← e]
    exact contMDiff_fst.comp eS.symm.contMDiff
  have ht : ContMDiff IF IV ∞ (T.phase hFree) := by
    have e : (Prod.fst ∘ eT.symm) = T.phase hFree :=
      funext fun z => congrArg Prod.fst (hT z)
    rw [← e]
    exact contMDiff_fst.comp eT.symm.contMDiff
  let fS := S.restrictedPhaseDiffeomorph hFree hAct A.smoothClass hs (U:=S.overlapBase T) inf_le_left
  let fT := T.restrictedPhaseDiffeomorph hFree hAct A.smoothClass ht (U:=S.overlapBase T) inf_le_right
  let ψ := S.overlapDiffeomorph T hFree hAct A.smoothClass hs ht
  refine ⟨S,T,fS,fT,ψ,S.overlap_preimage_eq T,S.overlap_gauge_smooth T hFree ht,?_,?_,?_⟩
  · intro a
    exact ⟨rfl,rfl,S.restricted_phase_class inf_le_left a,T.restricted_phase_class inf_le_right a⟩
  · intro a
    exact ⟨S.overlap_diffeomorph_at T hFree hAct A.smoothClass hs ht a,
      S.overlap_diffeomorph_symm_at T hFree hAct A.smoothClass hs ht a,
      S.overlap_diffeomorph_same_point T hFree hAct A.smoothClass hs ht a⟩
  · exact S.overlap_diffeomorph_left_action T hFree hAct A.smoothClass hs ht

end Cannas.ActualBookNearbyFree
