import CannasHarness.Chapter30ActualBandLiteralPairStockOverlap

/-! Genuine native local comparison with the action parametrization
on the same physical stock opens. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped Bundle ContDiff Manifold

namespace BookActualNativeFiniteAnchoredPhaseCover

variable {ι G E F H V M : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [ContinuousConstSMul G M]
  [TopologicalSpace G] [ChartedSpace V G]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable {P : BookActualMomentBandHomeo μ hInv c r}
  {a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace (H × BookActualClockCoordinates ι)
    (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
variable {B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
    (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G}
  {hμ : Continuous μ}
  (A : BookActualNativeFiniteAnchoredPhaseCover (E:=E) P a B hμ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "L" => (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=c) (r:=r) hμ)

local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "O" => (fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x))
local notation "W" => (fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) hμ)
local notation "S" => (A.literalFibrePairWindow)

local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IQ" => 𝓘(ℝ,H×BookActualClockCoordinates ι)
local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "IP" => (ModelWithCorners.prod IV IE)
local notation "IR" => (ModelWithCorners.prod IQ IG)
local notation "aU" => (bookActualBandOriginalSmul (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "fA" => (bookActualBandFibrePairFromAction (hInv:=hInv) (c:=c) (r:=r) hμ)
variable (j : ↥A.centers)
local notation "J" => (A.chart j)
local notation "X" => (O j.val × (G×G))
local notation "Z" => (G×W j.val)
local notation "Cj" => (A.literalFibrePairStockCoordinates j)

private def pairActionRead (w : Z) : X :=
  let u := (J).stockCoordinates w.2
  (u.1,(u.2,w.1*u.2))

private def pairActionWrite (p : X) : Z :=
  (p.2.2*p.2.1⁻¹,(J).stockCoordinates.symm (p.1,p.2.1))

/-- Native local chart comparison on the true G×W_j:
(g,u) is read as (q,f(u),g f(u)), and the inverse reads
the positive-left divided label g₂ g₁⁻¹ and the actual
source written by the old stock chart. -/
def literalFibrePairStockActionDiffeomorph
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G)) : Diffeomorph IP IR Z X ∞ := by
  let b : Z ≃ X := {
    toFun := pairActionRead A j
    invFun := pairActionWrite A j
    left_inv := by
      intro w
      refine Prod.ext ?_ ?_
      · change (w.1*((J).stockCoordinates w.2).2) * (((J).stockCoordinates w.2).2)⁻¹ = w.1
        rw [mul_assoc,mul_inv_cancel,mul_one]
      · exact (J).stockCoordinates.symm_apply_apply w.2
    right_inv := by
      intro p
      have h := (J).stockCoordinates.apply_symm_apply (p.1,p.2.1)
      change (((J).stockCoordinates ((J).stockCoordinates.symm (p.1,p.2.1))).1,
        (((J).stockCoordinates ((J).stockCoordinates.symm (p.1,p.2.1))).2,
          (p.2.2*p.2.1⁻¹)*((J).stockCoordinates ((J).stockCoordinates.symm (p.1,p.2.1))).2)) = p
      rw [h,mul_assoc,inv_mul_cancel,mul_one]
  }
  have hb : ContMDiff IP IR ∞ (pairActionRead A j) := by
    have hJ : ContMDiff IP (ModelWithCorners.prod IQ IV) ∞ (fun w : Z => (J).stockCoordinates w.2) :=
      (J).stockCoordinates.contMDiff.comp contMDiff_snd
    have hq : ContMDiff IP IQ ∞ (fun w : Z => ((J).stockCoordinates w.2).1) := contMDiff_fst.comp hJ
    have hp : ContMDiff IP IV ∞ (fun w : Z => ((J).stockCoordinates w.2).2) := contMDiff_snd.comp hJ
    have h₀ : ContMDiff IP IV ∞ (fun w : Z => w.1) := contMDiff_fst
    exact hq.prodMk (hp.prodMk (hMul.comp (h₀.prodMk hp)))
  have hb' : ContMDiff IR IP ∞ (pairActionWrite A j) := by
    have hq : ContMDiff IR IQ ∞ (fun p : X => p.1) := contMDiff_fst
    have h₁ : ContMDiff IR IV ∞ (fun p : X => p.2.1) := contMDiff_fst.comp contMDiff_snd
    have h₂ : ContMDiff IR IV ∞ (fun p : X => p.2.2) := contMDiff_snd.comp contMDiff_snd
    exact (hMul.comp (h₂.prodMk (hI.comp h₁))).prodMk
      ((J).stockCoordinates.symm.contMDiff.comp (hq.prodMk h₁))
  exact ⟨b,hb,hb'⟩

/-- The actual source restriction of the original left
action relation, without taking a different subset of U. -/
def literalFibrePairStockFromAction (w : Z) : S j :=
  ⟨fA (w.1,w.2.val),w.2.property⟩

theorem literal_fibre_pair_stock_action_forward_exact
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G)) (w : Z) :
    Cj (A.literalFibrePairStockFromAction j w) =
      A.literalFibrePairStockActionDiffeomorph j hMul hI w := by
  let z := A.literalFibrePairStockFromAction j w
  obtain ⟨h,he⟩ := (J).stock_coordinates_left w.1 w.2
  let v : W j.val := ⟨aU w.1 w.2.val,h⟩
  have hv := congrArg Prod.snd he
  obtain ⟨hb,hu',hv'⟩ := A.literal_fibre_pair_stock_coordinates_exact j z
  have hu : ((A.stockAt j) w.2.val).2 = ((J).stockCoordinates w.2).2 :=
    congrArg Prod.snd ((J).stock_forward_on w.2)
  have hw : ((A.stockAt j) v.val).2 = ((J).stockCoordinates v).2 :=
    congrArg Prod.snd ((J).stock_forward_on v)
  exact Prod.ext (Subtype.ext (hb.trans
    (congrArg Subtype.val ((J).stock_coordinates_projects_exact w.2)).symm))
    (Prod.ext (hu'.trans hu) (hv'.trans (hw.trans hv)))

theorem literal_fibre_pair_stock_action_inverse_exact
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G)) (p : X) :
    let w := (A.literalFibrePairStockActionDiffeomorph j hMul hI).symm p
    A.literalFibrePairStockFromAction j w = (Cj).symm p ∧ w.1 = p.2.2*p.2.1⁻¹ := by
  let e := A.literalFibrePairStockActionDiffeomorph j hMul hI
  refine ⟨(Cj).injective ?_,rfl⟩
  exact (A.literal_fibre_pair_stock_action_forward_exact j hMul hI (e.symm p)).trans
    ((e.apply_symm_apply p).trans ((Cj).apply_symm_apply p).symm)

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
