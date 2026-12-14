import CannasHarness.Chapter30ActualFixedPrincipalOverlapGauge

/-! Both restricted genuine whole charts live on the same open
physical saturation. Their two-sided native transition is read
by the actual opposite inverse, so its phase order is fixed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {G E H X V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [TopologicalSpace G] [ChartedSpace V G]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IV IQ)
variable {x y : X} (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
  (T : BookActualCenteredOrbitSection (E:=E) (H:=H) G y)
variable (hFree : ∀ (g : G) (z : X), g • z = z → g = 1)
variable (hA : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞ (fun z : G×X => z.1 • z.2))
  (hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ (bookBandOrbitClass G : X → BookBandOrbitQuotient G X))
  (hS : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (S.phase hFree))
  (hT : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (T.phase hFree))

/-- Restrict both exact maps of the same fixed-section native
trivialization to a smaller open base and its full preimage. -/
def restrictedPhaseDiffeomorph {U : Opens Q} (hU : U ≤ S.base) :
    Diffeomorph IP IX (G × U) (bookNativeOrbitPreimage G U) ∞ where
  toEquiv := {
    toFun := S.restrictedPhaseMap hU
    invFun := fun z =>
      (S.phase hFree (Opens.inclusion (S.orbit_preimage_le_saturation hU) z),
        ⟨p z.val,z.property⟩)
    left_inv := by
      intro a
      have hq := S.restricted_phase_class hU a
      apply Prod.ext
      · let z := Opens.inclusion (S.orbit_preimage_le_saturation hU) (S.restrictedPhaseMap hU a)
        change S.phase hFree z = a.1
        have hx : S.baseReadout z = Opens.inclusion hU a.2 := Subtype.ext hq
        apply (S.phase_unique hFree z a.1 ?_).symm
        rw [hx]
        rfl
      · exact Subtype.ext hq
    right_inv := by
      intro z
      apply Subtype.ext
      exact S.phase_spec hFree (Opens.inclusion (S.orbit_preimage_le_saturation hU) z) }
  contMDiff_toFun := by
    change ContMDiff IP IX ∞ (S.restrictedPhaseMap hU)
    apply (ContMDiff.subtypeVal_comp_iff (bookNativeOrbitPreimage G U) _).mp
    exact hA.comp (contMDiff_fst.prodMk ((S.smooth.comp (contMDiff_inclusion hU)).comp contMDiff_snd))
  contMDiff_invFun := by
    let b : bookNativeOrbitPreimage G U → U := fun z => ⟨p z.val,z.property⟩
    change ContMDiff IX IP ∞ (fun z =>
      (S.phase hFree (Opens.inclusion (S.orbit_preimage_le_saturation hU) z),b z))
    have hb : ContMDiff IX IQ ∞ b :=
      (ContMDiff.subtypeVal_comp_iff U b).mp (hp.comp contMDiff_subtype_val)
    exact (hS.comp (contMDiff_inclusion (S.orbit_preimage_le_saturation hU))).prodMk hb

include hT in
/-- Smoothness of the actual gauge, by evaluating the unchanged
second whole-phase map on the first native section. -/
theorem overlap_gauge_smooth : ContMDiff IQ IV ∞ (S.overlapGauge T hFree) := by
  have hs : ContMDiff IQ IX ∞ (S.overlapSectionPoint T) :=
    (ContMDiff.subtypeVal_comp_iff T.saturation _).mp
      (S.smooth.comp (contMDiff_inclusion (show S.overlapBase T ≤ S.base from inf_le_left)))
  exact hT.comp hs

/-- The actual transition is the second restricted native chart
inverse after the first, on the exact common original domain. -/
def overlapDiffeomorph :
    Diffeomorph IP IP (G × S.overlapBase T) (G × S.overlapBase T) ∞ :=
  (S.restrictedPhaseDiffeomorph hFree hA hp hS inf_le_left).trans
    (T.restrictedPhaseDiffeomorph hFree hA hp hT inf_le_right).symm

theorem overlap_diffeomorph_at (a : G × S.overlapBase T) :
    S.overlapDiffeomorph T hFree hA hp hS hT a = (a.1 * S.overlapGauge T hFree a.2,a.2) := by
  apply Prod.ext
  · exact S.overlap_phase_right_product T hFree a
  · exact Subtype.ext (S.restricted_phase_class inf_le_left a)

theorem overlap_diffeomorph_symm_at (a : G × S.overlapBase T) :
    (S.overlapDiffeomorph T hFree hA hp hS hT).symm a =
      (a.1 * (S.overlapGauge T hFree a.2)⁻¹,a.2) := by
  let e := S.overlapDiffeomorph T hFree hA hp hS hT
  change e.symm a = _
  apply e.injective
  change e (e.symm a) = e _
  rw [e.apply_symm_apply]
  change a = S.overlapDiffeomorph T hFree hA hp hS hT (a.1 * (S.overlapGauge T hFree a.2)⁻¹,a.2)
  rw [S.overlap_diffeomorph_at T hFree hA hp hS hT]
  simp [mul_assoc]

theorem overlap_diffeomorph_same_point (a : G × S.overlapBase T) :
    T.restrictedPhaseDiffeomorph hFree hA hp hT inf_le_right
      (S.overlapDiffeomorph T hFree hA hp hS hT a) =
      S.restrictedPhaseDiffeomorph hFree hA hp hS inf_le_left a :=
  (T.restrictedPhaseDiffeomorph hFree hA hp hT inf_le_right).apply_symm_apply _

/-- Left translation on physical fibres is respected because the
gauge is multiplied on the right, with no commutativity assumed. -/
theorem overlap_diffeomorph_left_action (g : G) (a : G × S.overlapBase T) :
    S.overlapDiffeomorph T hFree hA hp hS hT (g*a.1,a.2) =
      (g*(S.overlapDiffeomorph T hFree hA hp hS hT a).1,
        (S.overlapDiffeomorph T hFree hA hp hS hT a).2) := by
  rw [S.overlap_diffeomorph_at T hFree hA hp hS hT,
    S.overlap_diffeomorph_at T hFree hA hp hS hT]
  exact congrArg (fun k : G => (k,a.2)) (mul_assoc g a.1 (S.overlapGauge T hFree a.2))

variable [T2Space X] [CompactSpace G] [ContinuousSMul G X]
  [FiniteDimensional ℝ E] [CompleteSpace V] [CompleteSpace H]

/-- A literal restriction of the original full chart, in both
directions. This is an equality of the actual signed positive
phase maps, not just an overlap equivalence up to reparametrizing. -/
theorem restricted_phase_diffeomorph_commutes_whole
    (hMul : ContMDiff ((IV).prod IV) IV ∞ (fun a : G×G => a.1*a.2))
    (hO : ∀ z : S.saturation,
      Injective (mfderiv IV IX (fun g : G => g • z.val) (1:G) : V →L[ℝ] E))
    {U : Opens Q} (hU : U ≤ S.base) (a : G × U) (z : bookNativeOrbitPreimage G U) :
    Opens.inclusion (S.orbit_preimage_le_saturation hU)
        (S.restrictedPhaseDiffeomorph hFree hA hp hS hU a) =
      S.wholePhaseDiffeomorph hFree hA hp hMul hO (a.1,Opens.inclusion hU a.2) ∧
    ((S.restrictedPhaseDiffeomorph hFree hA hp hS hU).symm z).1 =
      ((S.wholePhaseDiffeomorph hFree hA hp hMul hO).symm
        (Opens.inclusion (S.orbit_preimage_le_saturation hU) z)).1 ∧
    Opens.inclusion hU ((S.restrictedPhaseDiffeomorph hFree hA hp hS hU).symm z).2 =
      ((S.wholePhaseDiffeomorph hFree hA hp hMul hO).symm
        (Opens.inclusion (S.orbit_preimage_le_saturation hU) z)).2 :=
  ⟨rfl,rfl,rfl⟩

end Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
