import CannasHarness.Chapter30ActualPairStraightQuotientChart

/-! The actual source is p_U^{-1} C in U, not an invented domain.
Restrict the true stock trivialization using one shared base chart
and keep precisely its original phase readout. -/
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
variable (q : bookActualAnchoredPhaseBase P a (B.sectionAt j.val))
local notation "Cq" => (bookActualPairCommonQuotientSource (X:=E_Q) (O j.val) q)
local notation "Tq" => (bookActualPairCommonQuotientTarget (X:=E_Q) (O j.val) q)
local notation "subC" => (book_actual_pair_common_quotient_source_le (X:=E_Q) (O j.val) q)

/-- The true physical open is the actual original orbit projection
preimage of the original chart source. -/
def literalBandPairStraightPhysicalOpen : Opens U :=
  ⟨(fun u : U => p_U u) ⁻¹' Cq,(Cq).isOpen.preimage (book_band_orbit_class_continuous G)⟩

local notation "Pq" => (A.literalBandPairStraightPhysicalOpen j q)

theorem literal_band_pair_straight_physical_mem (u : U) : u∈Pq ↔ p_U u∈Cq := Iff.rfl

/-- Old stock-source membership is inherited from true membership
in the smaller original quotient chart, not assumed for each leg. -/
def literalBandPairStraightIntoStock (u : Pq) : W j.val :=
  ⟨u.val,subC u.property⟩

def literalBandPairStraightBase (u : Pq) : Cq := ⟨p_U u.val,u.property⟩

def literalBandPairStraightPhase (u : Pq) : G :=
  ((Qj).stockCoordinates (A.literalBandPairStraightIntoStock j q u)).2

local notation "κ" => (bookActualPairCommonQuotientDiffeomorph (X:=E_Q) (O j.val) q)
local notation "uS" => (A.literalBandPairStraightIntoStock j q)
local notation "qS" => (A.literalBandPairStraightBase j q)
local notation "gS" => (A.literalBandPairStraightPhase j q)

variable [IsManifold 𝓘(ℝ,H×BookActualClockCoordinates ι) ∞
  (BookBandOrbitQuotient G (BookActualPhysicalBandCarrier μ hInv c r))]

/-- Decode the chart point into the actual stock base, retaining the
original marked phase without a gauge change. -/
def literalBandPairStraightWriteCoordinates (p : Tq × G) : O j.val × G :=
  (Opens.inclusion subC ((κ).symm p.1),p.2)

local notation "wC" => (A.literalBandPairStraightWriteCoordinates j q)

def literalBandPairStraightLegRead (u : Pq) : Tq × G := (κ (qS u),gS u)

def literalBandPairStraightLegWrite (p : Tq × G) : Pq :=
  ⟨A.literalBandStockWrite j (wC p),by
    change p_U (A.literalBandStockWrite j (wC p)) ∈ Cq
    rw [A.literal_band_stock_write_base j]
    exact ((κ).symm p.1).property⟩

local notation "legRead" => (A.literalBandPairStraightLegRead j q)
local notation "legWrite" => (A.literalBandPairStraightLegWrite j q)

theorem literal_band_pair_straight_leg_left_inverse : LeftInverse legWrite legRead := by
  intro u
  let w := uS u
  let y := (Qj).stockCoordinates w
  have hw : y.1.val = p_U u.val :=
    congrArg Subtype.val ((Qj).stock_coordinates_projects_exact w)
  have hq : (wC (legRead u)).1 = y.1 := by
    apply Subtype.ext
    change ((κ).symm (κ (qS u))).val = y.1.val
    exact (congrArg Subtype.val ((κ).symm_apply_apply (qS u))).trans hw.symm
  have hy : wC (legRead u) = y := Prod.ext hq rfl
  apply Subtype.ext
  exact (congrArg (A.literalBandStockWrite j) hy).trans (A.literal_band_stock_write_center j w)

theorem literal_band_pair_straight_leg_right_inverse : RightInverse legWrite legRead := by
  intro p
  let b := wC p
  let s := legWrite p
  have hq : qS s = (κ).symm p.1 := Subtype.ext (A.literal_band_stock_write_base j b)
  have hs : uS s = (Qj).stockCoordinates.symm b := Subtype.ext rfl
  have hp : ((Qj).stockCoordinates (uS s)) = b :=
    (congrArg (Qj).stockCoordinates hs).trans ((Qj).stockCoordinates.apply_symm_apply b)
  exact Prod.ext ((congrArg κ hq).trans ((κ).apply_symm_apply _))
    (congrArg (Prod.snd : O j.val×G → G) hp)

theorem literal_band_pair_straight_leg_read_smooth : ContMDiff IE IJ ∞ legRead := by
  have hw : ContMDiff IE IE ∞ uS :=
    (ContMDiff.subtypeVal_comp_iff (W j.val) uS).mp contMDiff_subtype_val
  have hs : ContMDiff IE IJ ∞ (fun u : Pq => (Qj).stockCoordinates (uS u)) :=
    (Qj).stockCoordinates.contMDiff.comp hw
  have hi : ContMDiff IQ IQ ∞ (Subtype.val : O j.val → Q_U) := contMDiff_subtype_val
  have hP : ContMDiff IE IQ ∞ ((Subtype.val : Cq → Q_U) ∘ qS) := by
    have he : ((Subtype.val : Cq → Q_U) ∘ qS) =
        (fun u : Pq => ((Qj).stockCoordinates (uS u)).1.val) :=
      funext fun u => (congrArg Subtype.val ((Qj).stock_coordinates_projects_exact (uS u))).symm
    rw [he]
    exact hi.comp (contMDiff_fst.comp hs)
  have hq := (ContMDiff.subtypeVal_comp_iff Cq qS).mp hP
  have hg : ContMDiff IE IV ∞ gS := contMDiff_snd.comp hs
  exact ((κ).contMDiff.comp hq).prodMk hg

theorem literal_band_pair_straight_leg_write_smooth : ContMDiff IJ IE ∞ legWrite := by
  have hi : ContMDiff IQ IQ ∞ (Opens.inclusion subC : Cq → O j.val) := contMDiff_inclusion subC
  have hC : ContMDiff IJ IQ ∞ (fun p : Tq×G => p.1) := contMDiff_fst
  have hg : ContMDiff IJ IV ∞ (fun p : Tq×G => p.2) := contMDiff_snd
  have hx : ContMDiff IJ IJ ∞ wC :=
    (hi.comp ((κ).symm.contMDiff.comp hC)).prodMk hg
  exact (ContMDiff.subtypeVal_comp_iff Pq legWrite).mp
    ((A.literal_band_stock_write_smooth j).comp hx)

/-- Actual smaller leg open, with the inherited native charts on
both sides, and the same physical phase on both directions. -/
def literalBandPairStraightLegDiffeomorph : Diffeomorph IE IJ Pq (Tq×G) ∞ :=
  ⟨⟨legRead,legWrite,A.literal_band_pair_straight_leg_left_inverse j q,
     A.literal_band_pair_straight_leg_right_inverse j q⟩,
    A.literal_band_pair_straight_leg_read_smooth j q,A.literal_band_pair_straight_leg_write_smooth j q⟩

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
