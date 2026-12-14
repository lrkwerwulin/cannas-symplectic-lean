import CannasHarness.Chapter30ActualFixedNativePrincipalAtlas
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace ActualRankTwoNativePrincipalAtlasAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem neg_third_mem : |(-1/3:ℝ)| < (1:ℝ) := by norm_num
private abbrev clock := bookActualMarkedAxisClock (-1/3) neg_third_mem (1:Fin 2)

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
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (0+clock.val))
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (0+clock.val))
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "p" => (bookBandOrbitClass G : Lt → Qt)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IH IV)
local instance bookActualRankTwoPrincipalAtlasProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0) Y (↥(bookActualClockOpens Y 1))

/-- The original proper rank-two moment at an actual negative
nonzero marked time supplies finitely many true stock charts on
its same physical level, with native smooth forward/inverse and
the literal left action at every point of each source. -/
theorem audit_actual_rank_two_proper_native_principal_finite_cover
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (hMul : ContMDiff ((IV).prod IV) IV ∞ (fun a : G×G => a.1*a.2)) (hProper : IsProperMap μ) :
    letI := bookActualTransportedLevelAtlas (F:=F) clock P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) clock P
    let A := bookActualTransportedNativePrincipalAtlas P clock m Ω A₀ D K hMul
    ∃ C : Finset Lt, (∀ z : Lt, ∃ x ∈ C, z ∈ (A.stockAt x).source) ∧
      ∀ q : Qt, ∃ x ∈ C,
        let e := A.stockAt x
        q ∈ e.baseSet ∧ ContMDiffOn IF IP ∞ e e.source ∧
          ContMDiffOn IP IF ∞ e.toOpenPartialHomeomorph.symm e.target ∧
          ∀ (g : G) (z : Lt), z ∈ e.source →
            g • z ∈ e.source ∧ e (g • z) = (p z,g * (e z).2) := by
  letI := bookActualTransportedLevelAtlas (F:=F) clock P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) clock P
  let A := bookActualTransportedNativePrincipalAtlas P clock m Ω A₀ D K hMul
  obtain ⟨C,hf,hb⟩ :=
    book_actual_transported_native_principal_finite_subcover P clock m Ω A₀ D K hMul hProper
  refine ⟨C,hf,?_⟩
  intro q
  obtain ⟨x,hx,hq⟩ := hb q
  have hs := A.stock_at_native x
  exact ⟨x,hx,hq,hs.1,hs.2,fun g z hz => A.stock_at_positive_action x ⟨z,hz⟩ g⟩

end ActualRankTwoNativePrincipalAtlasAudit

section ThreeCenteredOrbitAudit

variable {G E H X V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [TopologicalSpace G] [ChartedSpace V G] [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "p" => (bookBandOrbitClass G : X → BookBandOrbitQuotient G X)

variable (A : BookActualFixedNativePrincipalAtlas (E:=E) (H:=H) (V:=V) (X:=X) G)

/-- Three genuinely distinct physical centers on a single
original orbit give the actual common base point and the three
ordered, independently calibrated phases. In particular the
middle-to-third factor is k·l⁻¹, not l⁻¹·k. -/
theorem audit_actual_three_center_stock_transition_calibration
    (x : X) (k l : G) (hk : k ≠ 1) (hl : l ≠ 1) (hkl : k ≠ l) :
    x ≠ k • x ∧ x ≠ l • x ∧ k • x ≠ l • x ∧
    ∃ q : (A.sectionAt x).triplePrincipalBase (A.sectionAt (k • x)) (A.sectionAt (l • x)),
      q.val = p x ∧
      ∀ a : G,
        (A.stockAt x).coordChange (A.stockAt (k • x)) q.val a = a*k⁻¹ ∧
        (A.stockAt (k • x)).coordChange (A.stockAt (l • x)) q.val a = a*(k*l⁻¹) ∧
        (A.stockAt x).coordChange (A.stockAt (l • x)) q.val a = a*l⁻¹ ∧
        (A.stockAt (k • x)).coordChange (A.stockAt (l • x)) q.val (a*k⁻¹) = a*l⁻¹ := by
  let S := A.sectionAt x
  let T := A.sectionAt (k • x)
  let R := A.sectionAt (l • x)
  have hpk : p (k • x) = p x := book_actual_fixed_orbit_class_smul G k x
  have hpl : p (l • x) = p x := book_actual_fixed_orbit_class_smul G l x
  let q : S.triplePrincipalBase T R := ⟨p x,⟨S.memCenter,hpk ▸ T.memCenter⟩,hpl ▸ R.memCenter⟩
  let qST := Opens.inclusion (S.triple_principal_base_le_ST T R) q
  let qTR := Opens.inclusion (S.triple_principal_base_le_TR T R) q
  let qSR := Opens.inclusion (S.triple_principal_base_le_SR T R) q
  have hT (b : T.base) (hb : b.val = p x) : T.lift b = k • x := by
    have he : b = ⟨p (k • x),T.memCenter⟩ := Subtype.ext (hb.trans hpk.symm)
    rw [he]
    exact T.center
  have hR (b : R.base) (hb : b.val = p x) : R.lift b = l • x := by
    have he : b = ⟨p (l • x),R.memCenter⟩ := Subtype.ext (hb.trans hpl.symm)
    rw [he]
    exact R.center
  have hInj (a b : G) (h : a • x = b • x) : a = b := by
    have hfix : (b⁻¹*a) • x = x := by rw [mul_smul,h,inv_smul_smul]
    exact (inv_mul_eq_one.mp (A.free (b⁻¹*a) x hfix)).symm
  have hmark (a b d : G) (h : a • (b • x) = d • x) : a = d*b⁻¹ := by
    have he : a*b = d := hInj (a*b) d ((mul_smul a b x).trans h)
    calc
      a = (a*b)*b⁻¹ := by simp [mul_assoc]
      _ = d*b⁻¹ := by rw [he]
  have h0 : S.overlapGauge T A.free qST = k⁻¹ := by
    have h := S.overlap_gauge_spec T A.free qST
    rw [hT _ rfl,show S.lift (Opens.inclusion inf_le_left qST) = x from S.center] at h
    exact (hmark _ k 1 (h.trans (one_smul G x).symm)).trans (one_mul _)
  have h1 : T.overlapGauge R A.free qTR = k*l⁻¹ := by
    have h := T.overlap_gauge_spec R A.free qTR
    rw [hR _ rfl,hT _ rfl] at h
    exact hmark _ l k h
  have h2 : S.overlapGauge R A.free qSR = l⁻¹ := by
    have h := S.overlap_gauge_spec R A.free qSR
    rw [hR _ rfl,show S.lift (Opens.inclusion inf_le_left qSR) = x from S.center] at h
    exact (hmark _ l 1 (h.trans (one_smul G x).symm)).trans (one_mul _)
  refine ⟨fun e => hk (A.free k x e.symm),fun e => hl (A.free l x e.symm),
    fun e => hkl (hInj k l e),q,rfl,?_⟩
  intro a
  have hc := A.stock_at_true_triple_coherence x (k • x) (l • x) q a
  have hm := T.native_principal_stock_coord_change R A.free A.smoothAction A.smoothClass
    (A.smoothPhase (k • x)) (A.smoothPhase (l • x)) (a,qTR)
  have hd := S.native_principal_stock_coord_change R A.free A.smoothAction A.smoothClass
    (A.smoothPhase x) (A.smoothPhase (l • x)) (a,qSR)
  change (A.stockAt (k • x)).coordChange (A.stockAt (l • x)) q.val a =
    a * T.overlapGauge R A.free qTR at hm
  change (A.stockAt x).coordChange (A.stockAt (l • x)) q.val a =
    a * S.overlapGauge R A.free qSR at hd
  change (A.stockAt x).coordChange (A.stockAt (k • x)) q.val a =
      a * S.overlapGauge T A.free qST ∧
    (A.stockAt (k • x)).coordChange (A.stockAt (l • x)) q.val
      (a * S.overlapGauge T A.free qST) = a * S.overlapGauge R A.free qSR ∧
    _ at hc
  rw [h0,h2] at hc
  rw [h1] at hm
  rw [h2] at hd
  exact ⟨hc.1,hm,hd,hc.2.1⟩

end ThreeCenteredOrbitAudit

open BookActualCenteredOrbitSection BookActualFixedNativePrincipalAtlas
#print axioms triplePrincipalBase
#print axioms triple_principal_preimage_eq
#print axioms triple_principal_base_le_ST
#print axioms triple_principal_base_le_TR
#print axioms triple_principal_base_le_SR
#print axioms principalTransitionOn
#print axioms principal_transition_on_is_pair_restriction
#print axioms principal_transition_on_apply
#print axioms triple_principal_transition_cocycle
#print axioms triple_principal_gauge_cocycle
#print axioms native_principal_stock_coordinates_smooth
#print axioms nativePrincipalStockTrivialization
#print axioms native_principal_stock_domains
#print axioms native_principal_stock_smooth
#print axioms native_principal_stock_exact
#print axioms native_principal_stock_left_action
#print axioms native_principal_stock_coord_change
#print axioms BookActualFixedNativePrincipalAtlas
#print axioms stockAt
#print axioms stock_at_contains_center
#print axioms stock_at_covers_actual_base
#print axioms stock_at_native
#print axioms stock_at_positive_action
#print axioms stock_at_true_triple_coherence
#print axioms stock_at_finite_actual_subcover
#print axioms bookActualTransportedNativePrincipalAtlas
#print axioms book_actual_transported_native_principal_finite_subcover
#print axioms ActualRankTwoNativePrincipalAtlasAudit.audit_actual_rank_two_proper_native_principal_finite_cover
#print axioms audit_actual_three_center_stock_transition_calibration
end Cannas.ActualBookNearbyFree
