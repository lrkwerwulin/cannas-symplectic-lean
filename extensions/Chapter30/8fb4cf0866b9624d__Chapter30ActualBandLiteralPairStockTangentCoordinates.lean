import CannasHarness.Chapter30ActualBandStockProjectionSplit

/-! Work in the actual shared stock chart of the literal equal-
projection pair. The two points lie in the same physical stock
source and the coordinate selections have their literal jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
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
local notation "L" => (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "O" => (fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x))
local notation "W" => (fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) hμ)
local notation "S" => (A.literalFibrePairWindow)
local notation "X" => (H × BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IQ" => 𝓘(ℝ,H×BookActualClockCoordinates ι)
local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "IA" => 𝓘(ℝ,V×E)
local notation "IR" => (ModelWithCorners.prod IQ IG)
local notation "IJ" => (ModelWithCorners.prod IQ IV)
variable (j : ↥A.centers)
local notation "Qj" => (A.chart j)
local notation "Z" => (O j.val × (G×G))
local notation "Yj" => (O j.val × G)
local notation "pick1" => (fun w : Z => ((Prod.fst w,Prod.fst (Prod.snd w)) : Yj))
local notation "pick2" => (fun w : Z => ((Prod.fst w,Prod.snd (Prod.snd w)) : Yj))

/-- The first original point lies in this exact stock source. -/
def literalBandPairStockFirst (z : S j) : W j.val :=
  ⟨z.val.val.1,((A.literal_fibre_pair_window_membership j z.val).mp z.property).1⟩

/-- The second original point lies in the same stock source by the
literal equality of their orbit projections, not a new choice. -/
def literalBandPairStockSecond (z : S j) : W j.val :=
  ⟨z.val.val.2,((A.literal_fibre_pair_window_membership j z.val).mp z.property).2⟩

local notation "Cj" => (A.literalFibrePairStockCoordinates j)

/-- Invert the existing pair chart and include its actual open
subtype in the same literal pair. This is the underlying map
of its already verified native inverse. -/
def literalBandPairStockWrite (p : Z) : L := ((Cj).symm p).val

theorem literal_band_pair_stock_write_smooth
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    ContMDiff IR IA ∞ (A.literalBandPairStockWrite j) := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  let e := A.literalFibrePairNativeStockChart j hMul hI hAct
  change ContMDiff IR IA ∞ (fun p : Z => (e.symm p).val)
  exact contMDiff_subtype_val.comp e.symm.contMDiff

theorem literal_band_pair_stock_write_center (z : S j) :
    A.literalBandPairStockWrite j (Cj z) = z.val :=
  congrArg Subtype.val ((Cj).symm_apply_apply z)

/-- Both original physical legs of the actual native inverse are
exactly stock writes at the common q and the two original phases. -/
theorem literal_band_pair_stock_write_legs (p : Z) :
    (A.literalBandPairStockWrite j p).val =
      (A.literalBandStockWrite j (pick1 p),A.literalBandStockWrite j (pick2 p)) := by
  change ((Cj).symm p).val.val = (((Qj).stockCoordinates.symm (p.1,p.2.1)).val,
    ((Qj).stockCoordinates.symm (p.1,p.2.2)).val)
  exact (A.literal_fibre_pair_stock_coordinates_inverse_exact j p.1 p.2.1 p.2.2).trans
    (Prod.ext ((Qj).stock_trivialization_inverse p.1 p.2.1)
      ((Qj).stock_trivialization_inverse p.1 p.2.2))

/-- The two points where the physical write jets are used really
are the two stock coordinate selections of the SAME pair point. -/
theorem literal_band_pair_stock_read_at_legs (z : S j) :
    (Qj).stockCoordinates (A.literalBandPairStockFirst j z) = pick1 (Cj z) ∧
    (Qj).stockCoordinates (A.literalBandPairStockSecond j z) = pick2 (Cj z) := by
  let w : Z := Cj z
  let f := (Qj).stockCoordinates
  have h : (A.literalBandPairStockWrite j w).val = z.val.val :=
    congrArg (fun p : L => p.val) (A.literal_band_pair_stock_write_center j z)
  have hs := (A.literal_band_pair_stock_write_legs j w).symm.trans h
  have h₁ : f.symm (pick1 w) = A.literalBandPairStockFirst j z :=
    Subtype.ext (congrArg (Prod.fst : U×U → U) hs)
  have h₂ : f.symm (pick2 w) = A.literalBandPairStockSecond j z :=
    Subtype.ext (congrArg (Prod.snd : U×U → U) hs)
  exact ⟨(congrArg f h₁).symm.trans (f.apply_symm_apply _),
    (congrArg f h₂).symm.trans (f.apply_symm_apply _)⟩

/-- Genuine derivative of selecting base and first phase in the
native product chart, with no differentiability assumption. -/
theorem literal_band_pair_stock_first_select_jet (p : Z) :
    HasMFDerivAt IR IJ pick1 p
      ((ContinuousLinearMap.fst ℝ X (V×V)).prod
        ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ X (V×V)))) := by
  have hq : HasMFDerivAt IR IQ (Prod.fst : Z → O j.val) p
      (ContinuousLinearMap.fst ℝ X (V×V)) := hasMFDerivAt_fst p
  have hph : HasMFDerivAt IR IG (Prod.snd : Z → G×G) p
      (ContinuousLinearMap.snd ℝ X (V×V)) := hasMFDerivAt_snd p
  have h₁ : HasMFDerivAt IG IV (Prod.fst : G×G → G) p.2
      (ContinuousLinearMap.fst ℝ V V) := hasMFDerivAt_fst p.2
  exact hq.prodMk (h₁.comp p hph)

/-- Genuine derivative of selecting base and second phase. -/
theorem literal_band_pair_stock_second_select_jet (p : Z) :
    HasMFDerivAt IR IJ pick2 p
      ((ContinuousLinearMap.fst ℝ X (V×V)).prod
        ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ X (V×V)))) := by
  have hq : HasMFDerivAt IR IQ (Prod.fst : Z → O j.val) p
      (ContinuousLinearMap.fst ℝ X (V×V)) := hasMFDerivAt_fst p
  have hph : HasMFDerivAt IR IG (Prod.snd : Z → G×G) p
      (ContinuousLinearMap.snd ℝ X (V×V)) := hasMFDerivAt_snd p
  have h₂ : HasMFDerivAt IG IV (Prod.snd : G×G → G) p.2
      (ContinuousLinearMap.snd ℝ V V) := hasMFDerivAt_snd p.2
  exact hq.prodMk (h₂.comp p hph)

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
