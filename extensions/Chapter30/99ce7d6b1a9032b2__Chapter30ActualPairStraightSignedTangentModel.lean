import CannasHarness.Chapter30ActualPairStockTangentModelComparison

/-! The actual signed straightening induces a full continuous
linear splitting at each original pair. We prove the model axes
explicitly; we do not import or claim stock IsImmersion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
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
local notation "IN" => (ModelWithCorners.prod IR IQ)
variable (q : bookActualAnchoredPhaseBase P a (B.sectionAt j.val))
local notation "Cq" => (bookActualPairCommonQuotientSource (X:=E_Q) (O j.val) q)
local notation "Tq" => (bookActualPairCommonQuotientTarget (X:=E_Q) (O j.val) q)
local notation "subC" => (book_actual_pair_common_quotient_source_le (X:=E_Q) (O j.val) q)

local notation "Pq" => (A.literalBandPairStraightPhysicalOpen j q)
local notation "Nq" => (bookActualPairNormalOpen (G:=G) Tq)
local notation "κ" => (bookActualPairCommonQuotientDiffeomorph (X:=E_Q) (O j.val) q)
local notation "qS" => (A.literalBandPairStraightBase j q)
local notation "gS" => (A.literalBandPairStraightPhase j q)

local notation "Aq" => (A.literalBandPairStraightAmbientOpen j q)
local notation "Dq" => (A.literalBandPairStraightAmbientDiffeomorph j q)
variable [IsManifold 𝓘(ℝ,H×BookActualClockCoordinates ι) ∞
  (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]
local notation "Lq" => (A.literalBandPairStraightLocalPair j q)
local notation "iA" => (A.literalBandPairStraightLocalPairIntoAmbient j q)
local notation "bp" => (A.literalBandPairStraightLocalPairQuotientPoint j q)
local notation "Kq" => (A.literalBandPairStraightQuotientChartJet j q)
local notation "Dn" => (A.literalBandPairStraightNormalJet j q)
local notation "Δ" => (literalBandPairProjectionDifference (H:=H) (hInv:=hInv) (c:=c) (r:=r) (hμ:=hμ))

/-- Same point, read in the original larger stock open. This is
actual membership of both legs, not a replacement chart window. -/
def literalBandPairStraightStockPoint (z : Lq) : S j :=
  ⟨z.val, (A.literal_fibre_pair_window_membership j z.val).mpr
    ⟨subC (iA z).property.1,subC (iA z).property.2⟩⟩

local notation "Zs" => (A.literalBandPairStraightStockPoint j q)

/-- The real continuous-linear equivalence of the original common
chart jet. The inverse is the derivative of the real native inverse. -/
def literalBandPairStraightQuotientTangentEquiv (b : Cq) : E_Q ≃L[ℝ] E_Q := by
  let J : E_Q →L[ℝ] E_Q := mfderiv IQ IQ (κ).symm (κ b)
  have h := book_native_mfderiv_two_sided_inverse κ b
  have h₀ := A.literal_band_pair_straight_quotient_chart_jet_restrict j q b
  exact ContinuousLinearEquiv.equivOfInverse' (Kq b) J
    (by rw [h₀]; exact h.2) (by rw [h₀]; exact h.1)

local notation "τ" => (A.literalBandPairStraightQuotientTangentEquiv j q)

theorem literal_band_pair_straight_quotient_tangent_equiv_apply (b : Cq) (n : E_Q) :
    τ b n = Kq b n := rfl

/-- The ambient model is split into the actual old tangent
model and the actual signed chart normal coordinate. -/
def literalBandPairStraightSignedTangentModel
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : Lq) :
    (E×E) ≃L[ℝ] ((V×E)×E_Q) :=
  (A.literalBandPairStockTangentModelComparison j hMul hI hAct (Zs z)).trans
    ((ContinuousLinearEquiv.refl ℝ (V×E)).prodCongr (τ (bp z)))

/-- The two actual maps are the standard tangent inclusion and
normal projection in the same CONTINUOUS-linear model comparison. -/
theorem literal_band_pair_straight_signed_tangent_axes
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : Lq) :
    let e := A.literalBandPairStraightSignedTangentModel j q hMul hI hAct z
    let J := A.literalBandPairInclusionTangent hMul hI hAct z.val
    (e.toContinuousLinearMap.comp J = ContinuousLinearMap.inl ℝ (V×E) E_Q) ∧
      ((ContinuousLinearMap.snd ℝ (V×E) E_Q).comp e.toContinuousLinearMap = Dn (iA z)) := by
  let e₀ := A.literalBandPairStockTangentModelComparison j hMul hI hAct (Zs z)
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    have hv := A.literal_band_pair_stock_tangent_model_tangential_axis j hMul hI hAct (Zs z) v
    change e₀ (A.literalBandPairInclusionTangent hMul hI hAct z.val v) = (v,0) at hv
    change ((ContinuousLinearEquiv.refl ℝ (V×E)).prodCongr (τ (bp z)))
      (e₀ (A.literalBandPairInclusionTangent hMul hI hAct z.val v)) = (v,0)
    rw [hv]
    exact Prod.ext rfl ((τ (bp z)).map_zero)
  · apply ContinuousLinearMap.ext
    intro d
    have h := A.literal_band_pair_stock_tangent_model_normal j hMul hI hAct (Zs z) d
    have h' := A.literal_band_pair_straight_normal_jet_on_original_pair j q z
    change (e₀ d).2 = -(Δ z.val d) at h
    change τ (bp z) (e₀ d).2 = Dn (iA z) d
    rw [h,A.literal_band_pair_straight_quotient_tangent_equiv_apply,h']
    exact map_neg (Kq (bp z)) _

/-- Positive normal edge in the literal chart: fixed first
ambient leg, actual second horizontal lift with no phase velocity. -/
theorem literal_band_pair_straight_signed_tangent_normal_inverse
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : Lq) (n : E_Q) :
    let e := A.literalBandPairStraightSignedTangentModel j q hMul hI hAct z
    let v := A.literalBandPairStockSecond j (Zs z)
    e.symm (0,n) = (0,A.literalBandStockHorizontalTangent j v ((τ (bp z)).symm n)) :=
  A.literal_band_pair_stock_tangent_model_normal_inverse j hMul hI hAct (Zs z) ((τ (bp z)).symm n)

/-- Produce the actual coordinates at arbitrary literal original
pair, with the exact original zero-slice membership checked.
This is not global smoothness of the tangent model comparison. -/
theorem literal_band_pair_straight_signed_tangent_model_exists_everywhere
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : L) :
    ∃ (k : ↥A.centers) (b : O k.val) (w : A.literalBandPairStraightLocalPair k b)
      (e : (E×E) ≃L[ℝ] ((V×E)×E_Q)),
      w.val = z ∧
      e.toContinuousLinearMap.comp (A.literalBandPairInclusionTangent hMul hI hAct z) =
        ContinuousLinearMap.inl ℝ (V×E) E_Q ∧
      (ContinuousLinearMap.snd ℝ (V×E) E_Q).comp e.toContinuousLinearMap =
        A.literalBandPairStraightNormalJet k b (A.literalBandPairStraightLocalPairIntoAmbient k b w) := by
  obtain ⟨k,b,wo,hw,_⟩ := A.literal_band_pair_straight_chart_at_every_original_pair z
  have hz : z.val ∈ A.literalBandPairStraightAmbientOpen k b := hw ▸ wo.property
  let w : A.literalBandPairStraightLocalPair k b := ⟨z,hz⟩
  let e := A.literalBandPairStraightSignedTangentModel k b hMul hI hAct w
  exact ⟨k,b,w,e,rfl,A.literal_band_pair_straight_signed_tangent_axes k b hMul hI hAct w⟩

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
