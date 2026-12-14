import CannasHarness.Chapter30ActualPairNormalZeroSection

/-! The actual old native pair, restricted to its genuine open, is
reparametrized by the actual zero slice of the original ambient
chart. The old pair smooth atlas is retained on both directions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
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
local notation "Z₀" => (Tq×(G×G))
local notation "eZ" => (bookActualPairNormalZeroSection (G:=G) Tq)
local notation "pZ" => (bookActualPairNormalZeroReadout (G:=G) Tq)

/-- On the actual old pair: read in the true ambient chart and
forget its identically zero normal coordinate. -/
def literalBandPairIntrinsicZeroRead (z : Lq) : Z₀ := pZ (Dq (iA z))

/-- Decode the literal zero section with the true ambient inverse.
The resulting actual representatives have equal p_U; their lift
into the SAME literal pair is the inverse value. -/
def literalBandPairIntrinsicZeroWrite (x : Z₀) : Lq := by
  let w := (Dq).symm (eZ x)
  have hz : (Dq w).val.2 = 0 :=
    congrArg (fun z : Nq => z.val.2) ((Dq).apply_symm_apply (eZ x))
  exact ⟨⟨w.val,(A.literal_band_pair_straight_normal_zero_iff j q w).mp hz⟩,w.property⟩

local notation "fZ" => (A.literalBandPairIntrinsicZeroRead j q)
local notation "gZ" => (A.literalBandPairIntrinsicZeroWrite j q)

/-- The actual ambient readout on the original pair is the true
zero section of precisely these intrinsic coordinates. -/
theorem literal_band_pair_intrinsic_zero_read_ambient (z : Lq) : eZ (fZ z) = Dq (iA z) :=
  (book_actual_pair_normal_zero_section_readout_iff Tq (Dq (iA z))).mpr
    ((A.literal_band_pair_straight_normal_zero_iff j q (iA z)).mpr z.val.property)

/-- The ambient point behind the native inverse is exactly the
original ambient inverse evaluated on the literal zero section. -/
theorem literal_band_pair_intrinsic_zero_write_ambient (x : Z₀) : iA (gZ x) = (Dq).symm (eZ x) := rfl

theorem literal_band_pair_intrinsic_zero_left_inverse : LeftInverse gZ fZ := by
  intro z
  have h : iA (gZ (fZ z)) = iA z :=
    (A.literal_band_pair_intrinsic_zero_write_ambient j q (fZ z)).trans
      ((congrArg (Dq).symm (A.literal_band_pair_intrinsic_zero_read_ambient j q z)).trans
        ((Dq).symm_apply_apply (iA z)))
  exact Subtype.ext (Subtype.ext (congrArg (fun w : Aq => w.val) h))

theorem literal_band_pair_intrinsic_zero_right_inverse : RightInverse gZ fZ := by
  intro p
  have h : Dq (iA (gZ p)) = eZ p :=
    (congrArg (Dq) (A.literal_band_pair_intrinsic_zero_write_ambient j q p)).trans
      ((Dq).apply_symm_apply (eZ p))
  exact (congrArg (pZ) h).trans (book_actual_pair_normal_zero_readout_section Tq p)

/-- Native smoothness is for the verified original pair atlas, with
its usual open restriction, and not one transported in this file. -/
theorem literal_band_pair_intrinsic_zero_read_smooth
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    ContMDiff IA IR ∞ fZ := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  have hI₀ : ContMDiff IA IU₂ ∞ (Subtype.val : L → U×U) :=
    A.literal_fibre_pair_native_inclusion hMul hI hAct
  have hI₁ : ContMDiff IA IU₂ ∞ (fun z : Lq => z.val.val) := hI₀.comp contMDiff_subtype_val
  have hA : ContMDiff IA IU₂ ∞ iA := (ContMDiff.subtypeVal_comp_iff Aq iA).mp hI₁
  have hR : ContMDiff IN IR ∞ pZ := book_actual_pair_normal_zero_readout_smooth (V:=V) Tq
  exact hR.comp ((Dq).contMDiff.comp hA)

/-- Native smoothness of the inverse on the old pair atlas, by
actual smoothness of its two original ambient projections. -/
theorem literal_band_pair_intrinsic_zero_write_smooth
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    ContMDiff IR IA ∞ gZ := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  let f (p : Z₀) : L := (gZ p).val
  have hZ : ContMDiff IR IN ∞ eZ := book_actual_pair_normal_zero_section_smooth (V:=V) Tq
  have hW : ContMDiff IR IU₂ ∞ (fun p : Z₀ => ((Dq).symm (eZ p)).val) :=
    contMDiff_subtype_val.comp ((Dq).symm.contMDiff.comp hZ)
  have h₁ : ContMDiff IR IE ∞ (fun p : Z₀ => (f p).val.1) := contMDiff_fst.comp hW
  have h₂ : ContMDiff IR IE ∞ (fun p : Z₀ => (f p).val.2) := contMDiff_snd.comp hW
  have hf : ContMDiff IR IA ∞ f :=
    (A.literal_fibre_pair_native_smooth_iff_projections IR hMul hI hAct f).mpr ⟨h₁,h₂⟩
  exact (ContMDiff.subtypeVal_comp_iff Lq gZ).mp hf

/-- Native reparametrization of the actual OLD pair atlas by the
product coordinates of the actual ambient zero slice. It introduces
no new atlas on L or stock smooth embedding instance. -/
def literalBandPairIntrinsicZeroDiffeomorph
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    Diffeomorph IA IR Lq Z₀ ∞ := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  exact ⟨⟨fZ,gZ,A.literal_band_pair_intrinsic_zero_left_inverse j q,
    A.literal_band_pair_intrinsic_zero_right_inverse j q⟩,
    A.literal_band_pair_intrinsic_zero_read_smooth j q hMul hI hAct,
    A.literal_band_pair_intrinsic_zero_write_smooth j q hMul hI hAct⟩

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
