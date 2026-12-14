import CannasHarness.Chapter30ActualFixedPrincipalOverlapDiffeomorph

/-! The actual restrictions of the three pair charts to their
one common physical saturation compose there. Keep the domain
maps, inverse coordinates and multiplication order literal. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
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
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IV IQ)
variable {x y z : X}
  (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
  (T : BookActualCenteredOrbitSection (E:=E) (H:=H) G y)
  (R : BookActualCenteredOrbitSection (E:=E) (H:=H) G z)

/-- The genuine common open of three independently centered
sections, in their original native orbit quotient. -/
def triplePrincipalBase : Opens Q := S.overlapBase T ⊓ R.base

theorem triple_principal_preimage_eq :
    bookNativeOrbitPreimage G (S.triplePrincipalBase T R) =
      (S.saturation ⊓ T.saturation) ⊓ R.saturation := by
  apply Opens.ext
  ext a
  rfl

theorem triple_principal_base_le_ST : S.triplePrincipalBase T R ≤ S.overlapBase T :=
  inf_le_left

theorem triple_principal_base_le_TR : S.triplePrincipalBase T R ≤ T.overlapBase R :=
  le_inf (inf_le_left.trans inf_le_right) inf_le_right

theorem triple_principal_base_le_SR : S.triplePrincipalBase T R ≤ S.overlapBase R :=
  le_inf (inf_le_left.trans inf_le_left) inf_le_right

variable [TopologicalSpace G] [ChartedSpace V G]
variable (hFree : ∀ (g : G) (a : X), g • a = a → g = 1)
variable (hA : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞ (fun a : G×X => a.1 • a.2))
  (hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ (bookBandOrbitClass G : X → BookBandOrbitQuotient G X))
  (hS : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (S.phase hFree))
  (hT : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (T.phase hFree))
  (hR : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (R.phase hFree))

/-- Restrict the verified two-chart geometry to a specified
smaller base open; both source charts use its full preimage. -/
def principalTransitionOn {U : Opens Q} (h : U ≤ S.overlapBase T) :
    Diffeomorph IP IP (G × U) (G × U) ∞ :=
  (S.restrictedPhaseDiffeomorph hFree hA hp hS (h.trans inf_le_left)).trans
    (T.restrictedPhaseDiffeomorph hFree hA hp hT (h.trans inf_le_right)).symm

theorem principal_transition_on_is_pair_restriction {U : Opens Q} (h : U ≤ S.overlapBase T)
    (a : G × U) :
    let b := S.principalTransitionOn T hFree hA hp hS hT h a
    (b.1,Opens.inclusion h b.2) =
      S.overlapDiffeomorph T hFree hA hp hS hT (a.1,Opens.inclusion h a.2) :=
  rfl

theorem principal_transition_on_apply {U : Opens Q} (h : U ≤ S.overlapBase T) (a : G × U) :
    S.principalTransitionOn T hFree hA hp hS hT h a =
      (a.1 * S.overlapGauge T hFree (Opens.inclusion h a.2),a.2) := by
  have he := (S.principal_transition_on_is_pair_restriction T hFree hA hp hS hT h a).trans
    (S.overlap_diffeomorph_at T hFree hA hp hS hT (a.1,Opens.inclusion h a.2))
  exact Prod.ext (congrArg (Prod.fst : G × S.overlapBase T → G) he)
    (Subtype.ext (congrArg (fun v : G × S.overlapBase T => v.2.val) he))

/-- Genuine three-chart transition composition on the common
native product. Its cancellation is the old middle chart
and its inverse on the same original saturated domain. -/
theorem triple_principal_transition_cocycle (a : G × S.triplePrincipalBase T R) :
    let eST := S.principalTransitionOn T hFree hA hp hS hT (S.triple_principal_base_le_ST T R)
    let eTR := T.principalTransitionOn R hFree hA hp hT hR (S.triple_principal_base_le_TR T R)
    let eSR := S.principalTransitionOn R hFree hA hp hS hR (S.triple_principal_base_le_SR T R)
    eTR (eST a) = eSR a := by
  let U := S.triplePrincipalBase T R
  have h1 : U ≤ S.base := (S.triple_principal_base_le_ST T R).trans inf_le_left
  have h2 : U ≤ T.base := (S.triple_principal_base_le_ST T R).trans inf_le_right
  have h3 : U ≤ R.base := (S.triple_principal_base_le_SR T R).trans inf_le_right
  let cS := S.restrictedPhaseDiffeomorph hFree hA hp hS h1
  let cT := T.restrictedPhaseDiffeomorph hFree hA hp hT h2
  let cR := R.restrictedPhaseDiffeomorph hFree hA hp hR h3
  change cR.symm (cT (cT.symm (cS a))) = cR.symm (cS a)
  rw [cT.apply_symm_apply]

include hA hp hS hT hR in
/-- In the chosen positive left-action coordinates, the actual
gauge labels multiply in this order on the original triple open. -/
theorem triple_principal_gauge_cocycle (q : S.triplePrincipalBase T R) :
    S.overlapGauge T hFree (Opens.inclusion (S.triple_principal_base_le_ST T R) q) *
      T.overlapGauge R hFree (Opens.inclusion (S.triple_principal_base_le_TR T R) q) =
    S.overlapGauge R hFree (Opens.inclusion (S.triple_principal_base_le_SR T R) q) := by
  let hST := S.triple_principal_base_le_ST T R
  let hTR := S.triple_principal_base_le_TR T R
  let hSR := S.triple_principal_base_le_SR T R
  have h := S.triple_principal_transition_cocycle T R hFree hA hp hS hT hR ((1:G),q)
  change T.principalTransitionOn R hFree hA hp hT hR hTR
      (S.principalTransitionOn T hFree hA hp hS hT hST (1,q)) =
    S.principalTransitionOn R hFree hA hp hS hR hSR (1,q) at h
  rw [S.principal_transition_on_apply T hFree hA hp hS hT,
    T.principal_transition_on_apply R hFree hA hp hT hR,
    S.principal_transition_on_apply R hFree hA hp hS hR] at h
  simpa only [one_mul] using congrArg Prod.fst h

end Cannas.ActualBookNearbyFree.BookActualCenteredOrbitSection
