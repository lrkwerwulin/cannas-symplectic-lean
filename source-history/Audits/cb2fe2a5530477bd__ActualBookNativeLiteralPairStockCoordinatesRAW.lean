import CannasHarness.Chapter30ActualBandLiteralPairInducedAtlas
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

namespace ActualRankTwoLiteralPairChartsAudit

private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem half_mem : |(-1/2:ℝ)| < (1:ℝ) := by norm_num
private theorem third_mem : |(1/3:ℝ)| < (1:ℝ) := by norm_num
private theorem quarter_mem : |(1/4:ℝ)| < (1:ℝ) := by norm_num
private abbrev a := bookActualMarkedAxisClock (-1/2) half_mem (1:Fin 2)
private abbrev t := bookActualMarkedAxisClock (1/3) third_mem (0:Fin 2)
private abbrev s := bookActualMarkedAxisClock (1/4) quarter_mem (1:Fin 2)
local notation "C" => (bookActualClockOpens Y 1)

private theorem clocks_distinct : t ≠ s := by
  intro h
  have he := congrArg (fun x : C => x.val (0:Fin 2)) h
  change t.val (0:Fin 2) = s.val (0:Fin 2) at he
  have ht : t.val (0:Fin 2) = (1/3:ℝ) := book_actual_marked_axis_clock_at _ _ _
  have hs : s.val (0:Fin 2) = 0 := book_actual_marked_axis_clock_off _ _ (by decide)
  rw [ht,hs] at he
  norm_num at he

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
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (0+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv 0 1)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "ρa" => (bookActualAnchoredOrbitBandReadoutHomeo P a)
local instance actualRankTwoLiteralPairChartsReferenceProduct :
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

/-- Two distinct positive marked clocks in one actual stock
overlap give literal physical pairs. Their two labels use
the same original diagonal right gauge, but the quotient
points are distinct and the original joint phase is unchanged. -/
theorem audit_actual_literal_pair_stock_diagonal_two_clocks (g₁ g₂ : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    ∀ (i j : ↥A.centers) (v : (B.sectionAt i.val).overlapBase (B.sectionAt j.val)),
      let qt := A.literalStockOverlapLift i j v t
      let qs := A.literalStockOverlapLift i j v s
      let e := A.literalFibrePairStockOverlapDiffeomorph i j hMul
      let J := A.literalFibrePairStockCommonCoordinates i j
      let zt := J.symm (qt,(g₁,g₂))
      let zs := J.symm (qs,(g₁,g₂))
      let d := (B.sectionAt i.val).overlapGauge (B.sectionAt j.val) B.free v
      p_U zt.val.val.1 ≠ p_U zs.val.val.1 ∧
        (e (qt,(g₁,g₂))).2 = (g₁*d,g₂*d) ∧ (e (qs,(g₁,g₂))).2 = (g₁*d,g₂*d) ∧
        e.symm (e (qt,(g₁,g₂))) = (qt,(g₁,g₂)) ∧
        A.literalFibreDivision zt.val = g₂*g₁⁻¹ ∧
        (d ≠ 1 → (e (qt,(g₁,g₂))).2.1 ≠ g₁) := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  dsimp only
  intro i j v
  let qt := A.literalStockOverlapLift i j v t
  let qs := A.literalStockOverlapLift i j v s
  let e := A.literalFibrePairStockOverlapDiffeomorph i j hMul
  let J := A.literalFibrePairStockCommonCoordinates i j
  let zt := J.symm (qt,(g₁,g₂))
  let zs := J.symm (qs,(g₁,g₂))
  let d := (B.sectionAt i.val).overlapGauge (B.sectionAt j.val) B.free v
  let Q := A.literalStockJointOverlap i j
  let Q' := A.literalStockJointOverlap j i
  have ht : ((ρa) qt.val).2 = t :=
    congrArg (Prod.snd : Qa×C → C) ((ρa).apply_symm_apply (v.val,t))
  have hs : ((ρa) qs.val).2 = s :=
    congrArg (Prod.snd : Qa×C → C) ((ρa).apply_symm_apply (v.val,s))
  obtain ⟨hct,h₁,h₂⟩ := A.literal_fibre_pair_stock_common_coordinates_exact i j zt
  have hcs := (A.literal_fibre_pair_stock_common_coordinates_exact i j zs).1
  have hqt : qt.val = p_U zt.val.val.1 :=
    (congrArg (fun p : Q×(G×G) => p.1.val) (J.apply_symm_apply (qt,(g₁,g₂)))).symm.trans hct
  have hqs : qs.val = p_U zs.val.val.1 :=
    (congrArg (fun p : Q×(G×G) => p.1.val) (J.apply_symm_apply (qs,(g₁,g₂)))).symm.trans hcs
  have ht' : (e (qt,(g₁,g₂))).2 = (g₁*d,g₂*d) :=
    (congrArg (Prod.snd : Q'×(G×G) → G×G)
      (A.literal_fibre_pair_stock_overlap_diagonal i j (qt,(g₁,g₂)))).trans
        (congrArg (fun g => (g₁*g,g₂*g)) (A.literal_stock_overlap_gauge_at_clock i j v t))
  have hs' : (e (qs,(g₁,g₂))).2 = (g₁*d,g₂*d) :=
    (congrArg (Prod.snd : Q'×(G×G) → G×G)
      (A.literal_fibre_pair_stock_overlap_diagonal i j (qs,(g₁,g₂)))).trans
        (congrArg (fun g => (g₁*g,g₂*g)) (A.literal_stock_overlap_gauge_at_clock i j v s))
  refine ⟨?_,ht',hs',e.symm_apply_apply (qt,(g₁,g₂)),?_,?_⟩
  · intro h
    exact clocks_distinct (ht.symm.trans ((congrArg (fun q : Q_U => ((ρa) q).2)
      (hqt.trans (h.trans hqs.symm))).trans hs))
  · have hh : p_U zt.val.val.1∈(A.stockAt i).baseSet := hqt ▸ qt.property.1
    have f₁ := h₁.symm.trans (congrArg (fun p : Q×(G×G) => p.2.1) (J.apply_symm_apply (qt,(g₁,g₂))))
    have f₂ := h₂.symm.trans (congrArg (fun p : Q×(G×G) => p.2.2) (J.apply_symm_apply (qt,(g₁,g₂))))
    exact (A.literal_fibre_division_stock_formula i zt.val hh).trans (congrArg₂ (fun y x : G => y*x⁻¹) f₂ f₁)
  · intro hn he
    exact hn (mul_left_cancel ((congrArg (Prod.fst : G×G→G) ht').symm.trans (he.trans (mul_one g₁).symm)))

/-- At an actual arbitrary positive phase translate in the
whole physical band, the actual stock diffeomorphism in the
induced pair atlas reads the literal quotient and the exact
positive left relation between the two phases. -/
theorem audit_actual_literal_pair_native_stock_chart (x : L₀) (g : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    letI := A.literalFibrePairInducedAtlas hMul hI D.smoothAction.continuous
    let J := A.literalFibrePairNativeActionDiffeomorph hMul hI D.smoothAction.continuous
    let u : U := P.physical (x,t)
    let z := J (g,u)
    ∃ (j : ↥A.centers) (hz : z∈A.literalFibrePairWindow j),
      let e := A.literalFibrePairNativeStockChart j hMul hI D.smoothAction.continuous
      let p := e ⟨z,hz⟩
      p.1.val = p_U u ∧ p.2.2 = g*p.2.1 ∧
        e.symm p = ⟨z,hz⟩ ∧ μ z.val.2.val = t.val ∧
        (g ≠ 1 → p.2.2 ≠ p.2.1) := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  letI := A.literalFibrePairInducedAtlas hMul hI D.smoothAction.continuous
  let J := A.literalFibrePairNativeActionDiffeomorph hMul hI D.smoothAction.continuous
  let u : U := P.physical (x,t)
  let z := J (g,u)
  obtain ⟨j,hj⟩ := A.stock_at_covers_original_band.1 u
  have hz : z∈A.literalFibrePairWindow j := hj
  let z' : A.literalFibrePairWindow j := ⟨z,hz⟩
  let e := A.literalFibrePairNativeStockChart j hMul hI D.smoothAction.continuous
  let p := e z'
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let W := bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt j.val) D.smoothMoment.continuous
  let w : G×W := (g,⟨u,hj⟩)
  let K' := A.literalFibrePairStockActionDiffeomorph j hMul hI
  have he := (A.literal_fibre_pair_native_stock_chart_exact j hMul hI D.smoothAction.continuous z' p).1
  have hw : A.literalFibrePairStockFromAction j w = z' := rfl
  have hf : p = K' w := he.trans ((congrArg (A.literalFibrePairStockCoordinates j) hw.symm).trans
    (A.literal_fibre_pair_stock_action_forward_exact j hMul hI w))
  have hp : p.2.2 = g*p.2.1 := (congrArg (fun b => b.2.2) hf).trans
    (congrArg (fun b => g*b.2.1) hf.symm)
  have hμ : μ z.val.2.val = t.val := (hInv g u.val).trans ((P.clock x t).trans (zero_add _))
  exact ⟨j,hz,(congrArg (fun b => b.1.val) he).trans
    (A.literal_fibre_pair_stock_coordinates_exact j z').1,hp,e.symm_apply_apply z',
    hμ,
    fun hn hh => hn (mul_right_cancel (hp.symm.trans (hh.trans (one_mul p.2.1).symm)))⟩

end ActualRankTwoLiteralPairChartsAudit

#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibrePairStockCoordinates
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_stock_coordinates_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_stock_coordinates_inverse_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_stock_coordinate_division
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_other_stock_window_iff
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_stock_window_cover
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibrePairStockCommonCoordinates
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_stock_common_coordinates_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibrePairStockOverlap
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_stock_overlap_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_stock_overlap_diagonal
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_stock_overlap_smooth
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibrePairStockOverlapDiffeomorph
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibrePairStockActionDiffeomorph
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibrePairStockFromAction
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_stock_action_forward_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_stock_action_inverse_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibrePairInducedAtlas
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibrePairNativeActionDiffeomorph
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_native_action_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_induced_manifold
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibrePairNativeStockChart
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_native_stock_chart_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_native_division
#print axioms ActualRankTwoLiteralPairChartsAudit.audit_actual_literal_pair_stock_diagonal_two_clocks
#print axioms ActualRankTwoLiteralPairChartsAudit.audit_actual_literal_pair_native_stock_chart

end Cannas.ActualBookNearbyFree
