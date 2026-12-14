import CannasHarness.Chapter30ActualPairStraightSignedNormalJet

/-! The continuous-linear comparison of both true stock leg
derivatives and the old literal pair derivative. No global smooth
normal bundle or stock immersion is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped Bundle ContDiff Manifold

namespace SignedPairTangentModel

variable {X V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]

private def legShearRead : ((X×V)×(X×V)) →L[ℝ] ((X×(V×V))×X) :=
  let l := ContinuousLinearMap.fst ℝ (X×V) (X×V)
  let r := ContinuousLinearMap.snd ℝ (X×V) (X×V)
  let x := (ContinuousLinearMap.fst ℝ X V).comp l
  let y := (ContinuousLinearMap.fst ℝ X V).comp r
  let a := (ContinuousLinearMap.snd ℝ X V).comp l
  let b := (ContinuousLinearMap.snd ℝ X V).comp r
  (x.prod (a.prod b)).prod (y-x)

private def legShearWrite : ((X×(V×V))×X) →L[ℝ] ((X×V)×(X×V)) :=
  let l := ContinuousLinearMap.fst ℝ (X×(V×V)) X
  let n := ContinuousLinearMap.snd ℝ (X×(V×V)) X
  let x := (ContinuousLinearMap.fst ℝ X (V×V)).comp l
  let g := (ContinuousLinearMap.snd ℝ X (V×V)).comp l
  let a := (ContinuousLinearMap.fst ℝ V V).comp g
  let b := (ContinuousLinearMap.snd ℝ V V).comp g
  (x.prod a).prod ((x+n).prod b)

/-- This is the tangent linear change of the actual two-base
stock coordinates: read first base, both phases, and second
minus first base. Its inverse is continuous as well. -/
def stockLegSignedShear : ((X×V)×(X×V)) ≃L[ℝ] ((X×(V×V))×X) :=
  ContinuousLinearEquiv.equivOfInverse (legShearRead (X:=X) (V:=V)) (legShearWrite (X:=X) (V:=V))
    (fun (w : (X×V)×(X×V)) => by
      change ((w.1.1,w.1.2),(w.1.1 + (w.2.1-w.1.1),w.2.2)) = w
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      rw [add_comm,sub_add_cancel])
    (fun (w : (X×(V×V))×X) => by
      change ((w.1.1,(w.1.2.1,w.1.2.2)),w.1.1 + w.2 - w.1.1) = w
      exact Prod.ext rfl (add_sub_cancel_left _ _))

theorem stock_leg_signed_shear_apply (w : (X×V)×(X×V)) :
    stockLegSignedShear (X:=X) (V:=V) w = ((w.1.1,(w.1.2,w.2.2)),w.2.1-w.1.1) := rfl

theorem stock_leg_signed_shear_inverse (w : (X×(V×V))×X) :
    (stockLegSignedShear (X:=X) (V:=V)).symm w = ((w.1.1,w.1.2.1),(w.1.1+w.2,w.1.2.2)) := rfl

end SignedPairTangentModel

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
  {P : BookActualMomentBandHomeo μ hInv c r}
  {a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace (H × BookActualClockCoordinates ι)
    (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
variable {B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
    (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G}
  {hμ : Continuous μ}
  (A : BookActualNativeFiniteAnchoredPhaseCover (E:=E) P a B hμ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "O" => (fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x))
local notation "W" => (fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) hμ)
local notation "S" => (A.literalFibrePairWindow)
local notation "E_Q" => (H × BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IQ" => 𝓘(ℝ,H×BookActualClockCoordinates ι)
local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "IA" => 𝓘(ℝ,V×E)
local notation "IR" => (ModelWithCorners.prod IQ IG)
local notation "IJ" => (ModelWithCorners.prod IQ IV)
variable (j : ↥A.centers)
local notation "Qj" => (A.chart j)
local notation "L" => (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "IU₂" => (ModelWithCorners.prod IE IE)
local notation "Δ" => (literalBandPairProjectionDifference (H:=H) (hInv:=hInv) (c:=c) (r:=r) (hμ:=hμ))
local notation "dp" => (fun b : U => (mfderiv IE IQ (fun u : U => p_U u) b : E →L[ℝ] E_Q))

/-- The genuine old read and write jets of one physical leg,
both taken at their matching actual points. -/
def literalBandStockTangentModelEquiv (u : W j.val) : E ≃L[ℝ] (E_Q×V) :=
  ContinuousLinearEquiv.equivOfInverse'
    (A.literalBandStockTangentRead j u) (A.literalBandStockTangentWrite j u)
    (A.literal_band_stock_tangent_inverse j u).1 (A.literal_band_stock_tangent_inverse j u).2

theorem literal_band_stock_tangent_model_base (u : W j.val) (w : E) :
    (A.literalBandStockTangentModelEquiv j u w).1 = dp u.val w := by
  let e := A.literalBandStockTangentModelEquiv j u
  let R := A.literalBandStockTangentRead j u
  let T := A.literalBandStockTangentWrite j u
  have h := DFunLike.congr_fun (A.literal_band_stock_projection_mfderiv j u) (R w)
  have hw : T (R w) = w := e.symm_apply_apply w
  change dp u.val (T (R w)) = (R w).1 at h
  rw [hw] at h
  exact h.symm

/-- The true old intrinsic pair chart's read and write jets. -/
def literalBandPairStockTangentModelEquiv
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : S j) :
    (V×E) ≃L[ℝ] (E_Q×(V×V)) :=
  ContinuousLinearEquiv.equivOfInverse'
    (A.literalBandPairStockTangentRead j hMul hI hAct z)
    (A.literalBandPairStockTangentWrite j hMul hI hAct z)
    (A.literal_band_pair_stock_tangent_inverse j hMul hI hAct z).1
    (A.literal_band_pair_stock_tangent_inverse j hMul hI hAct z).2

/-- A full continuous-linear model comparison, not merely an
injective jet with closed range. The normal has original quotient
coordinates; the original chart jet will convert it separately. -/
def literalBandPairStockTangentModelComparison
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : S j) :
    (E×E) ≃L[ℝ] ((V×E)×E_Q) :=
  let e₁ := A.literalBandStockTangentModelEquiv j (A.literalBandPairStockFirst j z)
  let e₂ := A.literalBandStockTangentModelEquiv j (A.literalBandPairStockSecond j z)
  let eL := A.literalBandPairStockTangentModelEquiv j hMul hI hAct z
  ((e₁.prodCongr e₂).trans (SignedPairTangentModel.stockLegSignedShear (X:=E_Q) (V:=V))).trans
    (eL.symm.prodCongr (ContinuousLinearEquiv.refl ℝ E_Q))

/-- The standard left axis is the ACTUAL old manifold inclusion
jet, not a chosen linear map with the same dimension. -/
theorem literal_band_pair_stock_tangent_model_tangential_axis
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : S j) (v : V×E) :
    A.literalBandPairStockTangentModelComparison j hMul hI hAct z
      (A.literalBandPairInclusionTangent hMul hI hAct z.val v) = (v,0) := by
  let e₁ := A.literalBandStockTangentModelEquiv j (A.literalBandPairStockFirst j z)
  let e₂ := A.literalBandStockTangentModelEquiv j (A.literalBandPairStockSecond j z)
  let eL := A.literalBandPairStockTangentModelEquiv j hMul hI hAct z
  let w := eL v
  let b₁ : E_Q×V := (w.1,w.2.1)
  let b₂ : E_Q×V := (w.1,w.2.2)
  have hJ := DFunLike.congr_fun (A.literal_band_pair_inclusion_tangent_stock j hMul hI hAct z) w
  change A.literalBandPairInclusionTangent hMul hI hAct z.val (eL.symm w) =
    (e₁.symm b₁,e₂.symm b₂) at hJ
  rw [eL.symm_apply_apply v] at hJ
  rw [hJ]
  change ((e₁.prodCongr e₂).trans (SignedPairTangentModel.stockLegSignedShear (X:=E_Q) (V:=V))).trans
    (eL.symm.prodCongr (ContinuousLinearEquiv.refl ℝ E_Q)) (e₁.symm b₁,e₂.symm b₂) = (v,0)
  change (eL.symm ((e₁ (e₁.symm b₁)).1,((e₁ (e₁.symm b₁)).2,(e₂ (e₂.symm b₂)).2)),
    (e₂ (e₂.symm b₂)).1-(e₁ (e₁.symm b₁)).1) = (v,0)
  rw [e₁.apply_symm_apply,e₂.apply_symm_apply]
  exact Prod.ext (eL.symm_apply_apply v) (sub_self w.1)

/-- The second readout is precisely the second-minus-first
difference in the two actual quotient tangent velocities. -/
theorem literal_band_pair_stock_tangent_model_normal
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : S j) (v : E×E) :
    (A.literalBandPairStockTangentModelComparison j hMul hI hAct z v).2 = -(Δ z.val v) := by
  let u := A.literalBandPairStockFirst j z
  let w := A.literalBandPairStockSecond j z
  let e₁ := A.literalBandStockTangentModelEquiv j u
  let e₂ := A.literalBandStockTangentModelEquiv j w
  let D₁ : E →L[ℝ] E_Q := dp u.val
  let D₂ : E →L[ℝ] E_Q := dp w.val
  have hu : (e₁ v.1).1 = D₁ v.1 := A.literal_band_stock_tangent_model_base j u v.1
  have hw : (e₂ v.2).1 = D₂ v.2 := A.literal_band_stock_tangent_model_base j w v.2
  change (e₂ v.2).1-(e₁ v.1).1 = -(D₁ v.1-D₂ v.2)
  rw [hu,hw,neg_sub]

/-- The actual inverse of the positive affine normal axis is
the second leg's fixed-phase horizontal jet, with zero first leg. -/
theorem literal_band_pair_stock_tangent_model_normal_inverse
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : S j) (n : E_Q) :
    (A.literalBandPairStockTangentModelComparison j hMul hI hAct z).symm (0,n) =
      (0,A.literalBandStockHorizontalTangent j (A.literalBandPairStockSecond j z) n) := by
  let e₁ := A.literalBandStockTangentModelEquiv j (A.literalBandPairStockFirst j z)
  let e₂ := A.literalBandStockTangentModelEquiv j (A.literalBandPairStockSecond j z)
  let eL := A.literalBandPairStockTangentModelEquiv j hMul hI hAct z
  change (e₁.symm ((eL 0).1,(eL 0).2.1),
    e₂.symm ((eL 0).1+n,(eL 0).2.2)) = (0,e₂.symm (n,0))
  rw [eL.map_zero]
  change (e₁.symm 0,e₂.symm (0+n,0)) = (0,e₂.symm (n,0))
  rw [e₁.symm.map_zero,zero_add]

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
