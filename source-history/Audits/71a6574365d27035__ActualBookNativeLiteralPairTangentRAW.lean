import CannasHarness.Chapter30ActualBandLiteralPairTangentExact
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

namespace ActualRankTwoLiteralPairTangentAudit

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
local instance actualRankTwoLiteralPairTangentReferenceProduct :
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
variable (hI : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (Inv.inv : G→G))
local notation "U" => (bookActualNativePhysicalBandOpens (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "L" =>
  (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)

local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IA" => 𝓘(ℝ,V×E)
local notation "IU₂" => (ModelWithCorners.prod IE IE)
local notation "X" => (H×Y)
local notation "fromAction" =>
  (bookActualBandFibrePairFromAction (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "DP" => (fun u : U => (mfderiv IE IQ (fun b : U => p_U b) u : E→L[ℝ]X))
local notation "Δ" => (BookActualNativeFiniteAnchoredPhaseCover.literalBandPairProjectionDifference
  (H:=H) (hInv:=hInv) (c:=(0:Y)) (r:=1) (hμ:=D.smoothMoment.continuous))

/-- In the literal original physical fibre at +e₀/3, use a
true action pair with one actual shared stock patch. The diagonal
horizontal direction lies in the true inclusion range, a single
nonzero horizontal leg does not, and the two single-leg differences
have the opposite signs +1/3 and -1/3. -/
theorem audit_actual_literal_pair_exact_tangent_signed_clock (x : L₀) (g : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    letI := A.literalFibrePairInducedAtlas hMul hI D.smoothAction.continuous
    let z : L := fromAction (g,P.physical (x,t))
    let J : V×E →L[ℝ] E×E := mfderiv IA IU₂ (Subtype.val : L → U×U) z
    let s : X := (0,t.val)
    let dp₁ : E →L[ℝ] X := DP z.val.1
    let dp₂ : E →L[ℝ] X := DP z.val.2
    ∃ (j : ↥A.centers) (hz : z ∈ A.literalFibrePairWindow j),
      let w : A.literalFibrePairWindow j := ⟨z,hz⟩
      let u := A.literalBandPairStockFirst j w
      let v := A.literalBandPairStockSecond j w
      let H₁ := A.literalBandStockHorizontalTangent j u
      let H₂ := A.literalBandStockHorizontalTangent j v
      Injective J ∧
      J.range = (dp₁.comp (ContinuousLinearMap.fst ℝ E E) -
        dp₂.comp (ContinuousLinearMap.snd ℝ E E)).ker ∧
      (H₁ s,H₂ s) ∈ J.range ∧ (H₁ s,0) ∉ J.range ∧
      (Δ z (H₁ s,0)).2 (0:Fin 2) = (1/3:ℝ) ∧
      (Δ z (0,H₂ s)).2 (0:Fin 2) = (-1/3:ℝ) ∧
      μ z.val.1.val (0:Fin 2) = (1/3:ℝ) ∧ μ z.val.2.val (0:Fin 2) = (1/3:ℝ) := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  letI := A.literalFibrePairInducedAtlas hMul hI D.smoothAction.continuous
  let z : L := fromAction (g,P.physical (x,t))
  let J : V×E →L[ℝ] E×E := mfderiv IA IU₂ (Subtype.val : L → U×U) z
  let s : X := (0,t.val)
  obtain ⟨j,hj⟩ := A.literal_fibre_pair_stock_window_cover z
  let w : A.literalFibrePairWindow j := ⟨z,hj⟩
  let u := A.literalBandPairStockFirst j w
  let v := A.literalBandPairStockSecond j w
  let H₁ := A.literalBandStockHorizontalTangent j u
  let H₂ := A.literalBandStockHorizontalTangent j v
  let d₁ : E →L[ℝ] X := DP u.val
  let d₂ : E →L[ℝ] X := DP v.val
  have he : Injective J ∧ J.range = (Δ z).ker :=
    A.literal_band_pair_inclusion_tangent_exact hMul hI D.smoothAction.continuous z
  have h₁ : DP u.val (H₁ s) = s :=
    DFunLike.congr_fun (A.literal_band_stock_projection_split_and_phase_kernel j u).1 s
  have h₂ : DP v.val (H₂ s) = s :=
    DFunLike.congr_fun (A.literal_band_stock_projection_split_and_phase_kernel j v).1 s
  have hd := A.literal_band_pair_projection_difference_stock_sign j w
  have hf : Δ z (H₁ s,0) = s := DFunLike.congr_fun hd.1 s
  have hg : Δ z (0,H₂ s) = -s := DFunLike.congr_fun hd.2 s
  have ht : t.val (0:Fin 2) = (1/3:ℝ) := book_actual_marked_axis_clock_at _ _ _
  let q (v : X) : ℝ := v.2 (0:Fin 2)
  have hpos : q (Δ z (H₁ s,0)) = (1/3:ℝ) := (congrArg q hf).trans ht
  have hneg₀ : q (Δ z (0,H₂ s)) = -(t.val (0:Fin 2)) := congrArg q hg
  have hneg : q (Δ z (0,H₂ s)) = (-1/3:ℝ) := by rw [hneg₀,ht]; norm_num
  have hdiag : (H₁ s,H₂ s) ∈ J.range := by
    rw [he.2]
    change d₁ (H₁ s) - d₂ (H₂ s) = 0
    exact sub_eq_zero.mpr (h₁.trans h₂.symm)
  have hnot : (H₁ s,0) ∉ J.range := by
    intro h
    rw [he.2] at h
    have hzero : Δ z (H₁ s,0) = 0 := h
    have hc : (0:ℝ) = 1/3 := (congrArg q hzero).symm.trans hpos
    norm_num at hc
  have hm₁ : μ z.val.1.val = t.val := (P.clock x t).trans (zero_add _)
  have hm₂ : μ z.val.2.val = t.val := (hInv g z.val.1.val).trans hm₁
  exact ⟨j,hj,he.1,he.2,hdiag,hnot,hpos,hneg,
    (congrArg (fun y : Y => y (0:Fin 2)) hm₁).trans ht,
    (congrArg (fun y : Y => y (0:Fin 2)) hm₂).trans ht⟩

end ActualRankTwoLiteralPairTangentAudit

#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStockFirst
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStockSecond
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStockWrite
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_stock_write_smooth
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_stock_write_center
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_stock_write_legs
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_stock_read_at_legs
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_stock_first_select_jet
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_stock_second_select_jet
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairInclusionTangent
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStockTangentWrite
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStockTangentRead
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_stock_tangent_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_inclusion_tangent_stock
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairProjectionDifference
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_inclusion_tangent_exact_on_stock
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_inclusion_tangent_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_projection_difference_stock_sign
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_projection_difference_right_split
#print axioms ActualRankTwoLiteralPairTangentAudit.audit_actual_literal_pair_exact_tangent_signed_clock

end Cannas.ActualBookNearbyFree
