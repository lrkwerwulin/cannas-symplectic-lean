import CannasHarness.Chapter30ActualBandNativeOrbitClockSeparation
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2450000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped Bundle ContDiff Manifold

namespace ActualRankTwoOrbitBandTangentAudit

private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem half_mem : |(-1/2:ℝ)| < (1:ℝ) := by norm_num
private theorem third_mem : |(1/3:ℝ)| < (1:ℝ) := by norm_num
private abbrev a := bookActualMarkedAxisClock (-1/2) half_mem (1:Fin 2)
private abbrev t := bookActualMarkedAxisClock (1/3) third_mem (0:Fin 2)
local notation "C" => (bookActualClockOpens Y 1)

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
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv 0 1)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local instance actualRankTwoOrbitBandTangentReferenceProduct :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0) Y (↥(bookActualClockOpens Y 1))

variable (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
  (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=BookPhysicalMomentFibre μ hInv 0))
  (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
  {α : Fin 2 → BookPhysicalMomentFibre μ hInv 0 → F →L[ℝ] ℝ}
  {κ : Fin 2 → BookNativeTwoForm F (BookPhysicalMomentFibre μ hInv 0)}
  (K : BookActualSignedCouplingEval P Ω
    (bookNativeTwoPullback (E:=F) (F:=E) (Subtype.val : BookPhysicalMomentFibre μ hInv 0 → M) Ω) α κ)
  (hMul : ContMDiff ((𝓘(ℝ,V)).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞ (fun z : G×G => z.1*z.2))
  (hProper : IsProperMap μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "ν" => (bookPhysicalBandOrbitMoment (μ:=μ) (hInv:=hInv) (c:=(0:Y)) (r:=1))
local notation "X" => (H×Y)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IY" => 𝓘(ℝ,Y)
local notation "DP" => (fun u : U => (mfderiv IE IQ (fun b : U => p_U b) u : E →L[ℝ] X))
local notation "Dν" => (fun q : Q_U => (mfderiv IQ IY ν q : X →L[ℝ] Y))
local notation "DO" => (BookActualNativeFiniteAnchoredPhaseCover.literalBandOrbitTangent
  (E:=E) (V:=V) (hInv:=hInv) (c:=(0:Y)) (r:=1) (hμ:=D.smoothMoment.continuous))

/-- Use a genuine selected stock chart on an actual
original phase-translated physical point at the marked
positive clock. Its horizontal derivative really splits
the original projection and its actual orbit jet is the
full kernel, in the actual right phase derivative order. -/
theorem audit_actual_original_band_stock_tangent_split (x : L₀) (g : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    let u : U := P.physical (g • x,t)
    ∃ (j : ↥A.centers) (hu : u∈(A.stockAt j).source),
      let W := bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt j.val) D.smoothMoment.continuous
      let w : W := ⟨u,hu⟩
      let H₁ := A.literalBandStockHorizontalTangent j w
      let S := A.literalBandStockPhaseTangent j w
      let b := ((A.chart j).stockCoordinates w).2
      (DP u).comp H₁ = ContinuousLinearMap.id ℝ X ∧
        (DP u).ker = (DO u).range ∧ Function.Injective (DO u) ∧
        DO u = S.comp (mfderiv IV IV (fun k : G => k*b) (1:G)) ∧ μ u.val = t.val := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  let u : U := P.physical (g • x,t)
  obtain ⟨j,hj⟩ := A.stock_at_covers_original_whole_reference_orbit x
  have hu : u∈(A.stockAt j).source := (hj g t).1
  let W := bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt j.val) D.smoothMoment.continuous
  let w : W := ⟨u,hu⟩
  obtain ⟨hker,hinj⟩ := A.literal_band_stock_projection_kernel_actual_orbit j hMul w
  exact ⟨j,hu,(A.literal_band_stock_projection_split_and_phase_kernel j w).1,hker,hinj,
    A.literal_band_stock_phase_tangent_matches_orbit j hMul w,(P.clock (g • x) t).trans (zero_add _)⟩

include A₀ K in
omit [FiniteDimensional ℝ F] [CompleteSpace H] [CompleteSpace V] [T2Space M] [CompactSpace G] in
/-- The same original rank-two band at the actual marked
clock: differentiating the true descended moment after
the actual pushed clock jet gives the positive original
clock component. A physical clock direction cannot be
an original orbit direction unless its velocity is zero. -/
theorem audit_actual_original_quotient_clock_and_orbit_separation (x : L₀) (g : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let q : BookActualPhysicalBandDomain μ hInv 0 1 := (g • x,t)
    let u : U := P.physical q
    let T := bookActualBandOriginalQuotientClockLift (H:=H) (F:=F) P D.smoothMoment q
    (Dν (p_U u)).comp (DP u) = (mfderiv IE IY μ u.val : E→L[ℝ]Y) ∧
      (Dν (p_U u)).comp T = ContinuousLinearMap.id ℝ Y ∧
      ((Dν (p_U u)) (T t.val)) (0:Fin 2) = (1/3:ℝ) ∧
      ∀ (d : V) (y : Y),
        bookActualPhysicalClockTangentLift (F:=F) (E:=E) P q y = DO u d → y = 0 := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let q : BookActualPhysicalBandDomain μ hInv 0 1 := (g • x,t)
  let u : U := P.physical q
  have hp : ContMDiff (M:=↥U) (M':=Q_U) IE IQ ∞ (fun v : U => p_U v) :=
    book_actual_native_joint_band_projection_smooth P D.smoothMoment K.smoothPhysical D.smoothInverseFirst A₀
  have hν : ContMDiff IQ IY ∞ ν := book_actual_native_joint_band_moment_smooth (H:=H) P
  have hd := book_actual_band_projection_jet_moment_factor D.smoothMoment hp hν u
  have ht := book_actual_band_original_quotient_clock_right_split P D.smoothMoment K.smoothPhysical hp hν q
  have hmark : t.val (0:Fin 2) = (1/3:ℝ) := book_actual_marked_axis_clock_at _ _ _
  exact ⟨hd,ht,(congrArg (fun v : Y => v (0:Fin 2)) (DFunLike.congr_fun ht t.val)).trans hmark,
    book_actual_band_native_orbit_clock_separated P D.smoothMoment K.smoothPhysical D.smoothAction q⟩

end ActualRankTwoOrbitBandTangentAudit

#print axioms book_hasMFDerivAt_native_open_subtype_val
#print axioms book_native_mfderiv_two_sided_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandStockWrite
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_stock_write_base
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_stock_write_center
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_stock_write_smooth
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandStockTangentWrite
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandStockTangentRead
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_stock_tangent_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_stock_projection_mfderiv
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandStockHorizontalTangent
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandStockPhaseTangent
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_stock_projection_split_and_phase_kernel
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_projection_has_tangent_right_split
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandOrbitTangent
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_stock_phase_tangent_matches_orbit
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_stock_projection_kernel_actual_orbit
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_projection_vertical_actual_orbit
#print axioms book_actual_band_moment_restriction_derivative
#print axioms book_actual_band_projection_jet_moment_factor
#print axioms bookActualBandOriginalQuotientClockLift
#print axioms book_actual_band_original_quotient_clock_right_split
#print axioms book_actual_band_descended_clock_has_tangent_right_split
#print axioms book_actual_band_moment_kills_native_orbit
#print axioms book_actual_band_native_orbit_clock_separated
#print axioms ActualRankTwoOrbitBandTangentAudit.audit_actual_original_band_stock_tangent_split
#print axioms ActualRankTwoOrbitBandTangentAudit.audit_actual_original_quotient_clock_and_orbit_separation

end Cannas.ActualBookNearbyFree
