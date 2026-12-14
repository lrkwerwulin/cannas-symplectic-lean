import CannasHarness.Chapter30ActualPairStraightOriginalReadoutJet

/-! Differentiate the actual ambient normal coordinate. On the
true original pair its two chart-base points coincide, and its
normal jet is the NEGATIVE of the actual earlier signed difference
followed by the true quotient chart jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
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


local notation "Kq" => (A.literalBandPairStraightQuotientChartJet j q)
local notation "Δ" => (literalBandPairProjectionDifference (H:=H) (hInv:=hInv) (c:=c) (r:=r) (hμ:=hμ))
local notation "p" => (fun v : U => p_U v)

private def pairOriginalProjectionCLM (u : U) : E →L[ℝ] E_Q := mfderiv IE IQ p u
local notation "Dp" => (pairOriginalProjectionCLM (E:=E) (H:=H) (hInv:=hInv) (c:=c) (r:=r) (hμ:=hμ))

/-- The second coordinate of the already proved native normal
chart, without changing the original ambient source. -/
def literalBandPairStraightNormalReadout (w : Aq) : E_Q := (Dq w).val.2

local notation "nRead" => (A.literalBandPairStraightNormalReadout j q)

/-- The actual mfderiv of the normal readout on the open in U×U. -/
def literalBandPairStraightNormalJet (w : Aq) : E×E →L[ℝ] E_Q := mfderiv IU₂ IQ nRead w

local notation "Dn" => (A.literalBandPairStraightNormalJet j q)

/-- Before specializing to the zero slice, differentiate the two
actual charted legs at their true original respective projections. -/
theorem literal_band_pair_straight_normal_has_jet (w : Aq) :
    let u : Pq := ⟨w.val.1,w.property.1⟩
    let v : Pq := ⟨w.val.2,w.property.2⟩
    HasMFDerivAt IU₂ IQ nRead w
      (((Kq (qS v)).comp ((Dp v.val).comp (ContinuousLinearMap.snd ℝ E E))) -
        ((Kq (qS u)).comp ((Dp u.val).comp (ContinuousLinearMap.fst ℝ E E)))) := by
  let u : Pq := ⟨w.val.1,w.property.1⟩
  let v : Pq := ⟨w.val.2,w.property.2⟩
  let φ : Q_U → E_Q := chartAt E_Q q.val
  have hp₁ : HasMFDerivAt IE IQ p u.val (Dp u.val) :=
    ((A.literal_band_pair_straight_original_projection_smooth_at j q u).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hp₂ : HasMFDerivAt IE IQ p v.val (Dp v.val) :=
    ((A.literal_band_pair_straight_original_projection_smooth_at j q v).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hφ₁ : HasMFDerivAt IQ IQ φ (p_U u.val) (Kq (qS u)) :=
    A.literal_band_pair_straight_quotient_chart_has_jet j q (qS u)
  have hφ₂ : HasMFDerivAt IQ IQ φ (p_U v.val) (Kq (qS v)) :=
    A.literal_band_pair_straight_quotient_chart_has_jet j q (qS v)
  have h₁ := hφ₁.comp w (hp₁.comp w (A.literal_band_pair_straight_first_ambient_read_jet j q w))
  have h₂ := hφ₂.comp w (hp₂.comp w (A.literal_band_pair_straight_second_ambient_read_jet j q w))
  have hsign := h₂.sub h₁
  have he : (fun x : Aq => φ (p_U x.val.2) - φ (p_U x.val.1)) = nRead :=
    funext (fun x => (congrArg (Prod.snd : (E_Q×(G×G))×E_Q → E_Q)
      (A.literal_band_pair_straight_ambient_forward j q x)).symm)
  change HasMFDerivAt IU₂ IQ (fun x : Aq => φ (p_U x.val.2) - φ (p_U x.val.1)) w _ at hsign
  rw [he] at hsign
  exact hsign

/-- Actual inherited open of the old literal pair, lying over the
same physical ambient open on both legs. No new atlas is installed. -/
def literalBandPairStraightLocalPair : Opens L :=
  ⟨(Subtype.val : L → U×U) ⁻¹' Aq,(Aq).isOpen.preimage continuous_subtype_val⟩

local notation "Lq" => (A.literalBandPairStraightLocalPair j q)

/-- The literal original pair point in the exact ambient chart open. -/
def literalBandPairStraightLocalPairIntoAmbient (z : Lq) : Aq :=
  ⟨z.val.val,z.property⟩

local notation "iA" => (A.literalBandPairStraightLocalPairIntoAmbient j q)

/-- The first actual original base point, which equals the second
one for this literal pair. -/
def literalBandPairStraightLocalPairQuotientPoint (z : Lq) : Cq :=
  ⟨p_U z.val.val.1,(iA z).property.1⟩

local notation "bp" => (A.literalBandPairStraightLocalPairQuotientPoint j q)

/-- At the true zero slice, the actual signed normal derivative is
−Dκ ∘ (dp_U(first) ∘ fst − dp_U(second) ∘ snd). -/
theorem literal_band_pair_straight_normal_jet_on_original_pair (z : Lq) :
    Dn (iA z) = -((Kq (bp z)).comp (Δ z.val)) := by
  let w : Aq := iA z
  let u : Pq := ⟨w.val.1,w.property.1⟩
  let v : Pq := ⟨w.val.2,w.property.2⟩
  have hb : qS v = bp z := Subtype.ext z.val.property.symm
  have hK := congrArg (Kq) hb
  have h := (A.literal_band_pair_straight_normal_has_jet j q w).mfderiv
  change Dn w =
      (Kq (qS v)).comp ((Dp v.val).comp (ContinuousLinearMap.snd ℝ E E)) -
      (Kq (bp z)).comp ((Dp u.val).comp (ContinuousLinearMap.fst ℝ E E)) at h
  rw [hK] at h
  refine h.trans ?_
  apply ContinuousLinearMap.ext
  intro d
  change (Kq (bp z)) (Dp v.val d.2) - (Kq (bp z)) (Dp u.val d.1) =
    -((Kq (bp z)) (Dp u.val d.1 - Dp v.val d.2))
  rw [map_sub,neg_sub]

/-- The actual normal derivative has the exact old signed-difference
kernel, since the actual common quotient chart jet is invertible. -/
theorem literal_band_pair_straight_normal_jet_kernel (z : Lq) :
    (Dn (iA z)).ker = (Δ z.val).ker := by
  obtain ⟨J,hJ,_⟩ := A.literal_band_pair_straight_quotient_chart_jet_inverse j q (bp z)
  have hin : Injective (Kq (bp z)) :=
    (show LeftInverse J (Kq (bp z)) from fun b => DFunLike.congr_fun hJ b).injective
  rw [A.literal_band_pair_straight_normal_jet_on_original_pair j q z]
  ext t
  change -((Kq (bp z)) (Δ z.val t)) = 0 ↔ Δ z.val t = 0
  rw [neg_eq_zero]
  exact ⟨fun h => hin (h.trans (map_zero (Kq (bp z))).symm),fun h => h.symm ▸ map_zero (Kq (bp z))⟩

/-- The first arrow is still the actual #753 inclusion mfderiv on
the OLD native pair atlas. Its range is precisely the kernel of the
actual new ambient normal derivative on this original open. -/
theorem literal_band_pair_straight_normal_jet_kernel_actual_inclusion
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) (z : Lq) :
    (A.literalBandPairInclusionTangent hMul hI hAct z.val).range = (Dn (iA z)).ker :=
  (A.literal_band_pair_inclusion_tangent_exact hMul hI hAct z.val).2.trans
    (A.literal_band_pair_straight_normal_jet_kernel j q z).symm

/-- Actual pointwise normal right split, with the required minus
sign on the old positive original Δ right lift. -/
theorem literal_band_pair_straight_normal_jet_right_split (z : Lq) :
    ∃ liftN : E_Q →L[ℝ] E×E, (Dn (iA z)).comp liftN = ContinuousLinearMap.id ℝ E_Q := by
  obtain ⟨T,hT⟩ := A.literal_band_pair_projection_difference_right_split z.val
  obtain ⟨J,_,hJ⟩ := A.literal_band_pair_straight_quotient_chart_jet_inverse j q (bp z)
  refine ⟨-(T.comp J),?_⟩
  rw [A.literal_band_pair_straight_normal_jet_on_original_pair j q z]
  apply ContinuousLinearMap.ext
  intro d
  change -((Kq (bp z)) (Δ z.val (-T (J d)))) = d
  rw [map_neg,map_neg,neg_neg]
  exact (congrArg (Kq (bp z)) (DFunLike.congr_fun hT (J d))).trans (DFunLike.congr_fun hJ d)

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
