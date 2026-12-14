import CannasHarness.Chapter30ActualPairStraightSignedTangentModel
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

namespace ActualRankTwoLiteralPairSignedTangentModelAudit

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
  [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv 0)]
  (P : BookActualMomentBandHomeo μ hInv 0 1)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv 0)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv 0 1)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local instance actualRankTwoLiteralPairSignedTangentModelReferenceProduct :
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

local notation "E_Q" => (H×Y)
local notation "fromAction" =>
  (bookActualBandFibrePairFromAction (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)

local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IU₂" => (ModelWithCorners.prod IE IE)
local notation "Δ" => (BookActualNativeFiniteAnchoredPhaseCover.literalBandPairProjectionDifference
  (H:=H) (hInv:=hInv) (c:=(0:Y)) (r:=1) (hμ:=D.smoothMoment.continuous))

/-- An actual original pair on the positive rank-two band. A
nonzero positive original second-leg clock lift is the inverse
normal axis (with no intrinsic tangent component). Adding that
axis to any genuine old inclusion velocity reads back the SAME
old intrinsic velocity and the nonzero native chart normal. -/
theorem audit_actual_literal_pair_signed_tangent_mixed_axes (x : L₀) (g : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    letI := book_actual_native_joint_orbit_band_manifold (H:=H) P
    let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    let z : L := fromAction (g,P.physical (x,t))
    ∃ (j : ↥A.centers)
      (q : bookActualAnchoredPhaseBase P a (B.sectionAt j.val))
      (w : A.literalBandPairStraightLocalPair j q),
      let y := A.literalBandPairStraightLocalPairIntoAmbient j q w
      let Jn := A.literalBandPairStraightNormalJet j q y
      let qb := A.literalBandPairStraightLocalPairQuotientPoint j q w
      let τ := A.literalBandPairStraightQuotientTangentEquiv j q qb
      let e := A.literalBandPairStraightSignedTangentModel j q hMul hI D.smoothAction.continuous w
      let v := A.literalBandPairStockSecond j (A.literalBandPairStraightStockPoint j q w)
      let b : E_Q := (0,t.val)
      let n := τ b
      let dd : E×E := (0,A.literalBandStockHorizontalTangent j v b)
      w.val = z ∧ μ z.val.1.val (0:Fin 2) = (1/3:ℝ) ∧ n≠0 ∧
      e.symm (0,n) = dd ∧ Jn dd = n ∧
      ∀ u : V×E,
        e (A.literalBandPairInclusionTangent hMul hI D.smoothAction.continuous z u + dd) = (u,n) := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := book_actual_native_joint_orbit_band_manifold (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  let z : L := fromAction (g,P.physical (x,t))
  obtain ⟨j,q,o,ho,_⟩ := A.literal_band_pair_straight_chart_at_every_original_pair z
  have hh : z.val ∈ A.literalBandPairStraightAmbientOpen j q := ho ▸ o.property
  let w : A.literalBandPairStraightLocalPair j q := ⟨z,hh⟩
  let y := A.literalBandPairStraightLocalPairIntoAmbient j q w
  let Jn := A.literalBandPairStraightNormalJet j q y
  let qb := A.literalBandPairStraightLocalPairQuotientPoint j q w
  let τ := A.literalBandPairStraightQuotientTangentEquiv j q qb
  let e := A.literalBandPairStraightSignedTangentModel j q hMul hI D.smoothAction.continuous w
  let v := A.literalBandPairStockSecond j (A.literalBandPairStraightStockPoint j q w)
  let H₂ := A.literalBandStockHorizontalTangent j v
  let b : E_Q := (0,t.val)
  let n := τ b
  let dd : E×E := (0,H₂ b)
  have ht : t.val (0:Fin 2) = (1/3:ℝ) := book_actual_marked_axis_clock_at _ _ _
  have hm : μ z.val.1.val = t.val := (P.clock x t).trans (zero_add _)
  have hb : b≠0 := by
    intro h
    have h' := congrArg (fun v : E_Q => v.2 (0:Fin 2)) h
    change t.val (0:Fin 2) = 0 at h'
    rw [ht] at h'
    norm_num at h'
  have hn : n≠0 := fun hn₀ => hb (τ.map_eq_zero_iff.mp hn₀)
  have he := A.literal_band_pair_straight_signed_tangent_normal_inverse j q hMul hI D.smoothAction.continuous w n
  change e.symm (0,n) = (0,H₂ (τ.symm n)) at he
  have hd : e.symm (0,n) = dd := he.trans
    (congrArg (fun x : E_Q => ((0:E),H₂ x)) (τ.symm_apply_apply b))
  have hr : e dd = (0,n) := (congrArg e hd).symm.trans (e.apply_symm_apply (0,n))
  have hj := A.literal_band_pair_straight_signed_tangent_axes j q hMul hI D.smoothAction.continuous w
  have hdj : (e dd).2 = Jn dd := DFunLike.congr_fun hj.2 dd
  have hd' : Jn dd = n := hdj.symm.trans (congrArg Prod.snd hr)
  refine ⟨j,q,w,rfl,(congrArg (fun w : Y => w (0:Fin 2)) hm).trans ht,hn,hd,hd',?_⟩
  intro u
  have hu : e (A.literalBandPairInclusionTangent hMul hI D.smoothAction.continuous z u) = (u,0) :=
    DFunLike.congr_fun hj.1 u
  change e (A.literalBandPairInclusionTangent hMul hI D.smoothAction.continuous z u + dd) = (u,n)
  rw [e.map_add,hu,hr]
  exact Prod.ext (add_zero _) (zero_add _)

end ActualRankTwoLiteralPairSignedTangentModelAudit

#print axioms SignedPairTangentModel.stockLegSignedShear
#print axioms SignedPairTangentModel.stock_leg_signed_shear_apply
#print axioms SignedPairTangentModel.stock_leg_signed_shear_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandStockTangentModelEquiv
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_stock_tangent_model_base
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStockTangentModelEquiv
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStockTangentModelComparison
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_stock_tangent_model_tangential_axis
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_stock_tangent_model_normal
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_stock_tangent_model_normal_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightStockPoint
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightQuotientTangentEquiv
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_quotient_tangent_equiv_apply
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightSignedTangentModel
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_signed_tangent_axes
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_signed_tangent_normal_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_signed_tangent_model_exists_everywhere
#print axioms ActualRankTwoLiteralPairSignedTangentModelAudit.audit_actual_literal_pair_signed_tangent_mixed_axes

end Cannas.ActualBookNearbyFree
