import CannasHarness.Chapter30ActualBandLiteralPairStockCoordinates

/-! Actual stock pair transitions on true intersections are the
original same-anchor gauge acting on both phases on the right. -/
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

local notation "IQ" => 𝓘(ℝ,H×BookActualClockCoordinates ι)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => (ModelWithCorners.prod IQ (ModelWithCorners.prod IV IV))
variable (i j : ↥A.centers)
local notation "Q" => (A.literalStockJointOverlap i j)
local notation "Q'" => (A.literalStockJointOverlap j i)
local notation "Sij" => ((S i ⊓ S j) : Opens L)
local notation "Sji" => ((S j ⊓ S i) : Opens L)
local notation "Xi" => (O i.val × (G×G))
local notation "Xj" => (O j.val × (G×G))
local notation "X" => (Q × (G×G))
local notation "X'" => (Q' × (G×G))
local notation "Ci" => (A.literalFibrePairStockCoordinates i)

private def pairCommonRead (z : Sij) : X := by
  let w : S i := ⟨z.val,z.property.1⟩
  let p := Ci w
  exact (⟨p.1.val,⟨p.1.property,(A.literal_fibre_pair_other_stock_window_iff i j w).mp z.property.2⟩⟩,p.2)

private def pairCommonWrite (p : X) : Sij := by
  let b : Xi := (⟨p.1.val,p.1.property.1⟩,p.2)
  let z := (Ci).symm b
  have h : (Ci z).1.val = p.1.val := congrArg (fun v : Xi => v.1.val) ((Ci).apply_symm_apply b)
  exact ⟨z.val,⟨z.property,(A.literal_fibre_pair_other_stock_window_iff i j z).mpr
    ((congrArg (fun q : Q_U => q∈O j.val) h).mpr p.1.property.2)⟩⟩

/-- On precisely the intersection of the two literal pair
opens, the first stock chart sees precisely the common
old orbit open times the two original phase factors. -/
def literalFibrePairStockCommonCoordinates : Sij ≃ₜ X where
  toFun := pairCommonRead A i j
  invFun := pairCommonWrite A i j
  left_inv z :=
    Subtype.ext (congrArg (fun w : S i => w.val) ((Ci).symm_apply_apply ⟨z.val,z.property.1⟩))
  right_inv p := by
    let b : Xi := (⟨p.1.val,p.1.property.1⟩,p.2)
    have h := (Ci).apply_symm_apply b
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun w : Xi => w.1.val) h)
    · exact congrArg (fun w : Xi => w.2) h
  continuous_toFun := by
    let k : Sij → S i := Opens.inclusion inf_le_left
    have hk : Continuous k := IsInducing.subtypeVal.continuous_iff.mpr continuous_subtype_val
    have h : Continuous (fun z : Sij => Ci (k z)) := (Ci).continuous.comp hk
    have hq : Continuous (fun z : Sij => (pairCommonRead A i j z).1) := by
      apply IsInducing.subtypeVal.continuous_iff.mpr
      change Continuous (fun z : Sij => (Ci (k z)).1.val)
      exact continuous_subtype_val.comp (continuous_fst.comp h)
    have hf : Continuous (fun z : Sij => (Ci (k z)).2) := continuous_snd.comp h
    exact hq.prodMk hf
  continuous_invFun := by
    let k : Q → O i.val := Opens.inclusion inf_le_left
    have hk : Continuous k := IsInducing.subtypeVal.continuous_iff.mpr continuous_subtype_val
    have h : Continuous (fun p : X => (k p.1,p.2)) :=
      (hk.comp continuous_fst).prodMk continuous_snd
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun p : X => ((Ci).symm (k p.1,p.2)).val)
    exact continuous_subtype_val.comp ((Ci).symm.continuous.comp h)

theorem literal_fibre_pair_stock_common_coordinates_exact (z : Sij) :
    let p := A.literalFibrePairStockCommonCoordinates i j z
    p.1.val = p_U z.val.val.1 ∧
      p.2.1 = ((A.stockAt i) z.val.val.1).2 ∧
      p.2.2 = ((A.stockAt i) z.val.val.2).2 :=
  A.literal_fibre_pair_stock_coordinates_exact i ⟨z.val,z.property.1⟩

private def pairCommonSwap : Sij ≃ₜ Sji where
  toFun z := ⟨z.val,⟨z.property.2,z.property.1⟩⟩
  invFun z := ⟨z.val,⟨z.property.2,z.property.1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := IsInducing.subtypeVal.continuous_iff.mpr continuous_subtype_val
  continuous_invFun := IsInducing.subtypeVal.continuous_iff.mpr continuous_subtype_val

/-- The literal transition WRITE in the first same-base
chart and READ at that same original pair in the second.
Both sides are already the true old common open. -/
def literalFibrePairStockOverlap : X ≃ₜ X' :=
  (A.literalFibrePairStockCommonCoordinates i j).symm.trans
    ((pairCommonSwap A i j).trans (A.literalFibrePairStockCommonCoordinates j i))

theorem literal_fibre_pair_stock_overlap_inverse (p : X') :
    (A.literalFibrePairStockOverlap i j).symm p = A.literalFibrePairStockOverlap j i p :=
  rfl

/-- No phase-gauge hypothesis: from the verified actual
original stock gauges, both real components of the pair
make the SAME right translation, leaving q unchanged. -/
theorem literal_fibre_pair_stock_overlap_diagonal (p : X) :
    let q' : Q' := ⟨p.1.val,⟨p.1.property.2,p.1.property.1⟩⟩
    let d := A.literalStockOverlapGauge i j p.1
    A.literalFibrePairStockOverlap i j p = (q',(p.2.1*d,p.2.2*d)) := by
  let e := A.literalFibrePairStockCommonCoordinates i j
  let z := e.symm p
  let w := pairCommonSwap A i j z
  have he := e.apply_symm_apply p
  obtain ⟨hb,hu,hv⟩ := A.literal_fibre_pair_stock_common_coordinates_exact i j z
  obtain ⟨hb',hu',hv'⟩ := A.literal_fibre_pair_stock_common_coordinates_exact j i w
  have hp : p.1.val = p_U z.val.val.1 := (congrArg (fun b : X => b.1.val) he).symm.trans hb
  have h₁ : ((A.stockAt i) z.val.val.1).2 = p.2.1 :=
    hu.symm.trans (congrArg (fun b : X => b.2.1) he)
  have h₂ : ((A.stockAt i) z.val.val.2).2 = p.2.2 :=
    hv.symm.trans (congrArg (fun b : X => b.2.2) he)
  obtain ⟨hd₁,hd₂,_⟩ := A.literal_fibre_division_overlap_cancellation i j z.val p.1 hp
  let d := A.literalStockOverlapGauge i j p.1
  refine Prod.ext (Subtype.ext (hb'.trans hp.symm)) (Prod.ext ?_ ?_)
  · exact hu'.trans (hd₁.trans (congrArg (·*d) h₁))
  · exact hv'.trans (hd₂.trans (congrArg (·*d) h₂))

theorem literal_fibre_pair_stock_overlap_smooth
    (hMul : ContMDiff (ModelWithCorners.prod IV IV) IV ∞ (fun w : G×G => w.1*w.2)) :
    ContMDiff IR IR ∞ (A.literalFibrePairStockOverlap i j) := by
  let q' (p : X) : Q' := ⟨p.1.val,⟨p.1.property.2,p.1.property.1⟩⟩
  let d (p : X) := A.literalStockOverlapGauge i j p.1
  have hSub : ContMDiff IQ IQ ∞ (Subtype.val : Q → Q_U) := contMDiff_subtype_val
  have hb₀ : ContMDiff IR IQ ∞ (fun p : X => p.1.val) := hSub.comp contMDiff_fst
  have hb : ContMDiff IR IQ ∞ q' := (ContMDiff.subtypeVal_comp_iff Q' q').mp hb₀
  have hd : ContMDiff IR IV ∞ d := (A.literal_stock_overlap_gauge_smooth i j).comp contMDiff_fst
  have h₁ : ContMDiff IR IV ∞ (fun p : X => p.2.1) := contMDiff_fst.comp contMDiff_snd
  have h₂ : ContMDiff IR IV ∞ (fun p : X => p.2.2) := contMDiff_snd.comp contMDiff_snd
  have h : (A.literalFibrePairStockOverlap i j : X → X') =
      (fun p : X => (q' p,(p.2.1*d p,p.2.2*d p))) :=
    funext (A.literal_fibre_pair_stock_overlap_diagonal i j)
  exact Eq.mpr (congrArg (fun f : X → X' => ContMDiff IR IR ∞ f) h)
    (hb.prodMk ((hMul.comp (h₁.prodMk hd)).prodMk (hMul.comp (h₂.prodMk hd))))

/-- Genuine smooth change of coordinates of the two actual
stock pair patches, with the reverse actual chart as inverse. -/
def literalFibrePairStockOverlapDiffeomorph
    (hMul : ContMDiff (ModelWithCorners.prod IV IV) IV ∞ (fun w : G×G => w.1*w.2)) :
    Diffeomorph IR IR X X' ∞ where
  toEquiv := (A.literalFibrePairStockOverlap i j).toEquiv
  contMDiff_toFun := A.literal_fibre_pair_stock_overlap_smooth i j hMul
  contMDiff_invFun := by
    change ContMDiff IR IR ∞ (fun p : X' => (A.literalFibrePairStockOverlap i j).symm p)
    have he : (fun p : X' => (A.literalFibrePairStockOverlap i j).symm p) =
        (fun p : X' => A.literalFibrePairStockOverlap j i p) :=
      funext (A.literal_fibre_pair_stock_overlap_inverse i j)
    rw [he]
    exact A.literal_fibre_pair_stock_overlap_smooth j i hMul

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
