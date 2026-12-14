import CannasHarness.Chapter30ActualBandLiteralFibreDivisionNative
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

namespace ActualRankTwoLiteralDivisionAudit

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
local instance actualRankTwoLiteralDivisionReferenceProduct :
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
local notation "aU" =>
  (bookActualBandOriginalSmul (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "fA" =>
  (bookActualBandFibrePairFromAction (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)

/-- At a positive nonzero original marked clock, two actual
left translates are tested under the whole physical
homeomorphism and the true target-after-source group law.
A stated nonidentity element gives distinct physical points. -/
theorem audit_actual_literal_fibre_pair_homeomorph (x : L₀) (g k : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    let hg := BookActualNativeFiniteAnchoredPhaseCover.book_actual_native_phase_division_smooth hMul hI
    let J := A.literalFibrePairHomeomorph D.smoothAction.continuous hg.continuous
    let u : U := P.physical (x,t)
    let v := J (g,u)
    let w := J (k,v.val.2)
    v.val.1 = u ∧ J.symm v = (g,u) ∧ J.symm w = (k,v.val.2) ∧
      μ v.val.2.val = t.val ∧ μ w.val.2.val = t.val ∧
      A.literalFibreDivision ⟨(u,w.val.2),v.property.trans w.property⟩ = k*g ∧
      (g ≠ 1 → v.val.1 ≠ v.val.2) := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  let hg := BookActualNativeFiniteAnchoredPhaseCover.book_actual_native_phase_division_smooth hMul hI
  let J := A.literalFibrePairHomeomorph D.smoothAction.continuous hg.continuous
  let u : U := P.physical (x,t)
  let v := J (g,u)
  let w := J (k,v.val.2)
  have hv : μ v.val.2.val = t.val := (hInv g u.val).trans ((P.clock x t).trans (zero_add _))
  have hw : μ w.val.2.val = t.val := (hInv k v.val.2.val).trans hv
  have hdv : A.literalFibreDivision v = g := (A.literal_fibre_division_eq_iff v g).2 rfl
  have hdw : A.literalFibreDivision w = k := (A.literal_fibre_division_eq_iff w k).2 rfl
  refine ⟨rfl,J.symm_apply_apply (g,u),J.symm_apply_apply (k,v.val.2),hv,hw,?_,?_⟩
  · exact (A.literal_fibre_division_comp u v.val.2 w.val.2 v.property w.property).trans
      (congrArg₂ (· * ·) hdw hdv)
  · intro hg h
    exact hg (hdv.symm.trans ((A.literal_fibre_division_eq_iff v 1).2
      ((one_smul (α:=U₀) G u).trans h)))

include hI in
/-- One selected genuine physical chart serves both distinct
marked clocks of the same reference orbit. At the first clock
the local native theorem is used for the actual varying group
family of physical pairs, and it reads exactly the varied group
element at BOTH clocks (not just a constant phase). -/
theorem audit_actual_literal_fibre_division_native_two_clocks (x : L₀) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    let u : U := P.physical (x,t)
    let v : U := P.physical (x,s)
    let pu (g : G) : L := fA (g,u)
    let pv (g : G) : L := fA (g,v)
    ∃ j : ↥A.centers,
      u∈(A.stockAt j).source ∧ v∈(A.stockAt j).source ∧
      p_U u ≠ p_U v ∧
      ContMDiff IV IV ∞ (fun g : G => A.literalFibreDivision (pu g)) ∧
      ∀ g : G, A.literalFibreDivision (pu g) = g ∧
        A.literalFibreDivision (pv g) = g := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  let u : U := P.physical (x,t)
  let v : U := P.physical (x,s)
  let pu (g : G) : L := fA (g,u)
  let pv (g : G) : L := fA (g,v)
  obtain ⟨j,hj⟩ := A.stock_at_covers_original_whole_reference_orbit x
  have hU : u∈(A.stockAt j).source := by simpa only [one_smul] using (hj 1 t).1
  have hV : v∈(A.stockAt j).source := by simpa only [one_smul] using (hj 1 s).1
  refine ⟨j,hU,hV,?_,?_,?_⟩
  · intro hp
    obtain ⟨g,hg⟩ := (book_band_orbit_class_eq_iff (Y:=U₀) G v u).mp hp.symm
    have he : μ v.val = μ u.val :=
      (congrArg (fun u' : U => μ u'.val) hg).symm.trans (hInv g u.val)
    have hu : μ u.val = t.val := (P.clock x t).trans (zero_add _)
    have hv : μ v.val = s.val := (P.clock x s).trans (zero_add _)
    exact clocks_distinct (Subtype.ext (hu.symm.trans (he.symm.trans hv)))
  · have hA : ContMDiff (ModelWithCorners.prod IV IE) IE ∞ (fun w : G×U => aU w.1 w.2) :=
      book_actual_native_physical_band_action_smooth (c:=(0:Y)) (r:=1) (hInv:=hInv) D.smoothMoment D.smoothAction
    have hU' : ContMDiff IV IE ∞ (fun _ : G => u) := contMDiff_const
    have hf : ContMDiff IV IE ∞ (fun g : G => aU g u) :=
      hA.comp (contMDiff_id.prodMk hU')
    have hg := BookActualNativeFiniteAnchoredPhaseCover.book_actual_native_phase_division_smooth hMul hI
    apply contMDiffOn_univ.mp
    exact A.literal_fibre_division_native_along IV (Z:=Set.univ) j (fun _ => u)
      (fun g => aU g u) (fun g => (pu g).property) hU'.contMDiffOn hf.contMDiffOn
      (fun _ _ => hU) hg
  · exact fun g => ⟨(A.literal_fibre_division_eq_iff (pu g) g).2 rfl,
      (A.literal_fibre_division_eq_iff (pv g) g).2 rfl⟩

end ActualRankTwoLiteralDivisionAudit

#print axioms BookActualBandLiteralFibrePair
#print axioms bookActualBandFibrePairFromAction
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_exists_unique
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibreDivision
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_division_acts
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_division_eq_iff
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_division_comp
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_division_stock_formula
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_division_overlap_cancellation
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibrePairEquiv
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibrePairWindow
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_window_membership
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibreDivisionStockReadout
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_division_readout_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_division_readout_continuous
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_division_continuous
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibrePairHomeomorph
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_homeomorph_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.book_actual_native_phase_division_smooth
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_division_readout_native
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_division_native_along
#print axioms ActualRankTwoLiteralDivisionAudit.audit_actual_literal_fibre_pair_homeomorph
#print axioms ActualRankTwoLiteralDivisionAudit.audit_actual_literal_fibre_division_native_two_clocks

end Cannas.ActualBookNearbyFree
