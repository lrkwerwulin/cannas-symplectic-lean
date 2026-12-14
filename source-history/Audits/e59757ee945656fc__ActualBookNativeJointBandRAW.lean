import CannasHarness.Chapter30ActualNativeAnchoredBandSection
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1850000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace ActualRankTwoNativeJointBandAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem neg_half_mem : |(-1/2:ℝ)| < (1:ℝ) := by norm_num
private abbrev anchor := bookActualMarkedAxisClock (-1/2) neg_half_mem (1:Fin 2)

variable {G E F H M V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [MulAction G M]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G]
variable {μ : M → Y} {hInv : ∀ (g : G) x, μ (g • x) = μ x}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv 0)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv 0)]
  (P : BookActualMomentBandHomeo μ hInv 0 1)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv 0)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (0+anchor.val))
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (0+anchor.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv 0 1)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "pt" => (bookBandOrbitClass G : Lt → Qt)
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "ν" => (bookPhysicalBandOrbitMoment (μ:=μ) (hInv:=hInv) (c:=0) (r:=1))
local notation "IE" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local instance bookActualRankTwoNativeBandProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0) Y (↥(bookActualClockOpens Y 1))

omit [FiniteDimensional ℝ F] [CompleteSpace H] [CompleteSpace V] [T2Space M] [CompactSpace G] in
/-- The exact negative rank-two fixed level includes smoothly into
the actual native band quotient, and the true original class and
clock are recovered, with no second quotient structure presumed. -/
theorem audit_actual_rank_two_native_band_quotient_at_negative_clock
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (z : Lt) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) anchor P
    let W := bookActualNativePhysicalBandOpens (c:=0) (r:=1) D.smoothMoment.continuous
    ContMDiff (M:=↥W) (M':=Q_U) IE IQ ∞ p_U ∧
    ContMDiff IQ IY ∞ ν ∧
    ContMDiff IH IQ ∞ (bookActualNativeJointOrbitLayerIncl P anchor) ∧
    (bookActualNativeJointOrbitLayerIncl P anchor (pt z) =
      p_U (bookActualBandLayerIncl anchor z)) ∧
    ν (p_U (bookActualBandLayerIncl anchor z)) = 0+anchor.val := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) anchor P
  exact ⟨book_actual_native_joint_band_projection_smooth P D.smoothMoment K.smoothPhysical
      D.smoothInverseFirst A₀,
    book_actual_native_joint_band_moment_smooth P,
    (book_actual_native_joint_orbit_layer_smooth_embedding P anchor).1,
    book_actual_native_joint_orbit_layer_class P anchor z,z.property⟩

/-- Use the exact previously verified principal section at the
actual fixed center, not another section through another orbit.
The extended joint section returns that point on the anchor
clock, and at every other clock hits the actual original level. -/
theorem audit_actual_native_joint_band_same_fixed_center
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (hMul : ContMDiff ((IV).prod IV) IV ∞ (fun a : G×G => a.1*a.2)) (y : Lt) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let W := bookActualNativePhysicalBandOpens (c:=0) (r:=1) D.smoothMoment.continuous
    ∃ (O : Opens (BookPhysicalMomentQuotient μ hInv 0)) (s : O → L₀) (q : O),
      ContMDiff (M:=↥(bookActualNativeBandSectionBase P O)) (M':=↥W) IQ IE ∞
        (bookActualNativeJointBandSection P O s) ∧
      ((bookActualNativeBandSectionBasePoint P O q anchor).val =
        p_U (bookActualBandLayerIncl anchor y)) ∧
      (bookActualNativeJointBandSection P O s (bookActualNativeBandSectionBasePoint P O q anchor) =
        bookActualBandLayerIncl anchor y) ∧
      ∀ t : bookActualClockOpens Y 1,
        μ (bookActualNativeJointBandSection P O s (bookActualNativeBandSectionBasePoint P O q t)).val =
          0+t.val := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := bookActualTransportedLevelAtlas (F:=F) anchor P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) anchor P
  let B := bookActualTransportedNativePrincipalAtlas P anchor m Ω A₀ D K hMul
  let S := B.sectionAt y
  let b : S.base := ⟨pt y,S.memCenter⟩
  obtain ⟨O,s,_,_,_,hSmooth,_,hExtend⟩ :=
    book_actual_native_joint_band_extend_fixed_section P D.smoothMoment K.smoothPhysical
      D.smoothInverseFirst anchor y S
  obtain ⟨q,_,hBase,hValue⟩ := hExtend b
  have hy : S.lift b = y := S.center
  refine ⟨O,s,q,hSmooth,hBase.trans (book_actual_native_joint_orbit_layer_class P anchor y),
    hValue.trans (congrArg (bookActualBandLayerIncl anchor) hy),?_⟩
  intro t
  have he := book_actual_native_joint_band_section_fixed_value (F:=F) P O t s q
  exact (congrArg (fun u : U₀ => μ u.val) he).trans
    (bookActualTransportedLevelDiffeomorph (F:=F) t P (s q)).property

end ActualRankTwoNativeJointBandAudit

#print axioms BookActualPhysicalBandCarrier
#print axioms bookActualNativePhysicalBandOpens
#print axioms book_actual_exact_band_inverse_clock
#print axioms bookActualExactNativePhysicalBandDiffeomorph
#print axioms book_actual_exact_native_band_same_homeomorph
#print axioms book_actual_exact_native_band_layer_inverse
#print axioms book_actual_exact_native_band_layer_inclusion_smooth
#print axioms bookActualNativeJointOrbitBandAtlas
#print axioms book_actual_native_joint_orbit_band_manifold
#print axioms bookActualNativeJointOrbitBandDiffeomorph
#print axioms book_actual_native_joint_orbit_band_same_homeomorph
#print axioms book_actual_native_joint_band_moment_smooth
#print axioms bookActualNativeJointOrbitLayerIncl
#print axioms book_actual_native_joint_orbit_layer_coordinates
#print axioms book_actual_native_joint_orbit_layer_smooth_embedding
#print axioms book_actual_native_joint_orbit_layer_class
#print axioms book_actual_native_action_const_smul
#print axioms book_actual_native_joint_band_projection_smooth
#print axioms book_actual_native_physical_band_action_smooth
#print axioms bookActualNativeBandSectionBase
#print axioms bookActualNativeJointBandSection
#print axioms bookActualNativeBandSectionBasePoint
#print axioms book_actual_native_joint_band_section_projection
#print axioms book_actual_native_joint_band_section_smooth
#print axioms book_actual_native_joint_band_section_fixed_value
#print axioms book_actual_native_joint_band_section_fixed_base
#print axioms bookActualNativeJointBandProjectionWithSections
#print axioms book_actual_native_joint_band_extend_fixed_section
#print axioms ActualRankTwoNativeJointBandAudit.audit_actual_rank_two_native_band_quotient_at_negative_clock
#print axioms ActualRankTwoNativeJointBandAudit.audit_actual_native_joint_band_same_fixed_center

end Cannas.ActualBookNearbyFree
