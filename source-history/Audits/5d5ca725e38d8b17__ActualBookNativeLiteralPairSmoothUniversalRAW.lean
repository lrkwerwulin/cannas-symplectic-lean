import CannasHarness.Chapter30ActualBandLiteralPairSmoothUniversal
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

namespace ActualRankTwoLiteralPairUniversalAudit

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
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv 0 1)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local instance actualRankTwoLiteralPairUniversalReferenceProduct :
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

local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IN" => (ModelWithCorners.prod IV IY)
local notation "IA" => 𝓘(ℝ,V×E)
local notation "IP" => (ModelWithCorners.prod IV IE)
local notation "aU" =>
  (bookActualBandOriginalSmul (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)

local instance actualRankTwoPairUniversalMovingProduct : ChartedSpace (V×Y) (G×C) :=
  prodChartedSpace V G Y ↥C

/-- The actual original band generates two genuinely smooth
leg maps indexed by BOTH the native group and the native
clock. The unique smooth lift has the original quotient
and phase, and the two prescribed nonzero clocks still
give distinct actual original quotient classes. -/
theorem audit_actual_literal_pair_smooth_universal_moving_family (x : L₀) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    letI := A.literalFibrePairInducedAtlas hMul hI D.smoothAction.continuous
    let u (w : G×C) : U := P.physical (x,w.2)
    let v (w : G×C) : U := aU w.1 (u w)
    ∃! f : (G×C) → L,
      ContMDiff IN IA ∞ f ∧
        (∀ w, (f w).val = (u w,v w)) ∧
        (∀ w, A.literalFibreDivision (f w) = w.1 ∧
          μ (f w).val.1.val = w.2.val ∧ μ (f w).val.2.val = w.2.val) ∧
        (∀ g : G, p_U (f (g,t)).val.1 ≠ p_U (f (g,s)).val.1) := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  letI := A.literalFibrePairInducedAtlas hMul hI D.smoothAction.continuous
  let u (w : G×C) : U := P.physical (x,w.2)
  let v (w : G×C) : U := aU w.1 (u w)
  let J : Diffeomorph 𝓘(ℝ,F×Y) IE (L₀×C) (↥U) ∞ :=
    bookActualExactNativePhysicalBandDiffeomorph P D.smoothMoment K.smoothPhysical D.smoothInverseFirst
  have hx : ContMDiff IN IF ∞ (fun _ : G×C => x) := contMDiff_const
  have ht : ContMDiff (M:=G×↥C) (M':=↥C) IN IY ∞ Prod.snd := contMDiff_snd
  let k (w : G×↥C) : L₀×↥C := (x,w.2)
  have hk : ContMDiff IN 𝓘(ℝ,F×Y) ∞ k := by
    rw [modelWithCornersSelf_prod]
    exact hx.prodMk ht
  have hu : ContMDiff IN IE ∞ u := J.contMDiff.comp hk
  have hA : ContMDiff IP IE ∞ (fun w : G×U => aU w.1 w.2) :=
    book_actual_native_physical_band_action_smooth (c:=(0:Y)) (r:=1) (hInv:=hInv) D.smoothMoment D.smoothAction
  have hv : ContMDiff IN IE ∞ v := hA.comp (contMDiff_fst.prodMk hu)
  have hq (w : G×C) : p_U (u w) = p_U (v w) :=
    (book_actual_band_original_smul_class D.smoothMoment.continuous w.1 (u w)).symm
  obtain ⟨f,⟨hf,h₁,h₂⟩,hun⟩ :=
    A.literal_fibre_pair_native_smooth_lift_unique IN hMul hI D.smoothAction.continuous u v hq hu hv
  have hm₁ (w : G×C) : μ (f w).val.1.val = w.2.val :=
    (congrArg (fun b : U => μ b.val) (h₁ w)).trans ((P.clock x w.2).trans (zero_add _))
  have hm₂ (w : G×C) : μ (f w).val.2.val = w.2.val :=
    (congrArg (fun b : U => μ b.val) (h₂ w)).trans ((hInv w.1 (u w).val).trans
      ((P.clock x w.2).trans (zero_add _)))
  refine ⟨f,⟨hf,fun w => Prod.ext (h₁ w) (h₂ w),?_,?_⟩,?_⟩
  · intro w
    exact ⟨(A.literal_fibre_division_eq_iff (f w) w.1).2
      ((congrArg (aU w.1) (h₁ w)).trans (h₂ w).symm),hm₁ w,hm₂ w⟩
  · intro g h
    let z := (f (g,t)).val.1
    let z' := (f (g,s)).val.1
    obtain ⟨k,hk⟩ := (book_band_orbit_class_eq_iff (Y:=U₀) G z' z).mp h.symm
    have hm : μ z'.val = μ z.val :=
      (congrArg (fun b : U => μ b.val) hk).symm.trans (hInv k z.val)
    exact clocks_distinct (Subtype.ext ((hm₁ (g,t)).symm.trans (hm.symm.trans (hm₁ (g,s)))))
  · intro f' hf'
    exact hun f' ⟨hf'.1,fun w => congrArg Prod.fst (hf'.2.1 w),fun w => congrArg Prod.snd (hf'.2.1 w)⟩

end ActualRankTwoLiteralPairUniversalAudit

#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_native_inclusion
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_native_projections
#print axioms bookActualLiteralPairLift
#print axioms book_actual_literal_pair_lift_unique
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_division_along_native_legs
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_native_smooth_lift
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_native_smooth_iff_projections
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_pair_native_smooth_lift_unique
#print axioms ActualRankTwoLiteralPairUniversalAudit.audit_actual_literal_pair_smooth_universal_moving_family

end Cannas.ActualBookNearbyFree
