import CannasHarness.Chapter30ActualBandLiteralPairInducedAtlas

/-! The two projections of the literal pair are C∞ on the
already constructed native pair atlas. This is a smoothness
claim about the literal inclusion, not an embedding claim. -/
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
local notation "IA" => 𝓘(ℝ,V×E)
local notation "IR" => (ModelWithCorners.prod IQ IG)
local notation "IU₂" => (ModelWithCorners.prod IE IE)

/-- The genuine literal map back to U×U is native smooth.
In each actual shared stock patch, its two coordinates are
the two old stock inverse maps based at the SAME q. -/
theorem literal_fibre_pair_native_inclusion
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    ContMDiff IA IU₂ ∞ (Subtype.val : L → U×U) := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  intro z
  obtain ⟨j,hz⟩ := A.literal_fibre_pair_stock_window_cover z
  let S₀ := A.literalFibrePairWindow j
  let z₀ : S₀ := ⟨z,hz⟩
  let X := O j.val × (G×G)
  let J := A.chart j
  let e := A.literalFibrePairNativeStockChart j hMul hI hAct
  let f (w : X) : U×U :=
    ((J.stockCoordinates.symm (w.1,w.2.1)).val,
      (J.stockCoordinates.symm (w.1,w.2.2)).val)
  have hq : ContMDiff IR IQ ∞ (fun w : X => w.1) := contMDiff_fst
  have h₁ : ContMDiff IR IV ∞ (fun w : X => w.2.1) := contMDiff_fst.comp contMDiff_snd
  have h₂ : ContMDiff IR IV ∞ (fun w : X => w.2.2) := contMDiff_snd.comp contMDiff_snd
  have hw : ContMDiff (ModelWithCorners.prod IQ IV) IE ∞
      (fun w : O j.val×G => (J.stockCoordinates.symm w).val) :=
    contMDiff_subtype_val.comp J.stockCoordinates.symm.contMDiff
  have hf : ContMDiff IR IU₂ ∞ f :=
    (hw.comp (hq.prodMk h₁)).prodMk (hw.comp (hq.prodMk h₂))
  have hwrite (p : X) : (e.symm p).val.val = f p := by
    have he := (A.literal_fibre_pair_native_stock_chart_exact j hMul hI hAct z₀ p).2
    exact (congrArg (fun i : S₀ => i.val.val) he).trans
      ((A.literal_fibre_pair_stock_coordinates_inverse_exact j p.1 p.2.1 p.2.2).trans
        (Prod.ext (J.stock_trivialization_inverse p.1 p.2.1) (J.stock_trivialization_inverse p.1 p.2.2)))
  have he : (fun w : S₀ => w.val.val) = (fun w : S₀ => f (e w)) := by
    funext w
    exact (congrArg (fun i : S₀ => i.val.val) (e.symm_apply_apply w)).symm.trans (hwrite (e w))
  have hs : ContMDiff IA IU₂ ∞ (fun w : S₀ => w.val.val) :=
    Eq.mpr (congrArg (fun g : S₀ → U×U => ContMDiff IA IU₂ ∞ g) he) (hf.comp e.contMDiff)
  exact contMDiffAt_subtype_iff.mp (hs z₀)

theorem literal_fibre_pair_native_projections
    (hMul : ContMDiff IG IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G))
    (hAct : Continuous (fun w : G×M => w.1 • w.2)) :
    letI := A.literalFibrePairInducedAtlas hMul hI hAct
    ContMDiff IA IE ∞ (fun z : L => z.val.1) ∧ ContMDiff IA IE ∞ (fun z : L => z.val.2) := by
  letI := A.literalFibrePairInducedAtlas hMul hI hAct
  have h := A.literal_fibre_pair_native_inclusion hMul hI hAct
  exact ⟨contMDiff_fst.comp h,contMDiff_snd.comp h⟩

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
