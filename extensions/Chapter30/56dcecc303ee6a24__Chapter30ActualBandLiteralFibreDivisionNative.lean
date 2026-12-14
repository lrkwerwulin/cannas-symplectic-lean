import CannasHarness.Chapter30ActualBandLiteralFibrePairTopology

/-! Smooth local readouts of canonical physical division on
the genuine open physical stock chart products. No new
manifold structure on the literal fiber product is used. -/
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

local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IQ" => 𝓘(ℝ,H×BookActualClockCoordinates ι)
local notation "IP" => (ModelWithCorners.prod IQ IV)

/-- The original right quotient of two actual phases is
smooth from the genuine multiplication and inversion. -/
theorem book_actual_native_phase_division_smooth
    (hMul : ContMDiff (ModelWithCorners.prod IV IV) IV ∞ (fun w : G×G => w.1*w.2))
    (hI : ContMDiff IV IV ∞ (Inv.inv : G→G)) :
    ContMDiff (ModelWithCorners.prod IV IV) IV ∞ (fun w : G×G => w.2*w.1⁻¹) :=
  hMul.comp (contMDiff_snd.prodMk (hI.comp contMDiff_fst))

/-- Smooth extension of the actual joint phase quotient on
the precise product of two old physical chart sources, using
the existing original native atlases of that ambient product.
Away from equal projection we only call it a readout. -/
theorem literal_fibre_division_readout_native (j : ↥A.centers)
    (hg : ContMDiff (ModelWithCorners.prod IV IV) IV ∞ (fun w : G×G => w.2*w.1⁻¹)) :
    ContMDiffOn (ModelWithCorners.prod IE IE) IV ∞ (A.literalFibreDivisionStockReadout j)
      ((A.stockAt j).source ×ˢ (A.stockAt j).source) := by
  let e := A.stockAt j
  let S := e.source ×ˢ e.source
  have he : ContMDiffOn IE IP ∞ e e.source := (A.chart j).stock_trivialization_native.1
  have hp : ContMDiffOn IE IV ∞ (fun u : U => (e u).2) e.source :=
    contMDiff_snd.comp_contMDiffOn he
  have h₁ : ContMDiffOn (ModelWithCorners.prod IE IE) IV ∞ (fun w : U×U => (e w.1).2) S :=
    hp.comp contMDiff_fst.contMDiffOn (fun _ hw => hw.1)
  have h₂ : ContMDiffOn (ModelWithCorners.prod IE IE) IV ∞ (fun w : U×U => (e w.2).2) S :=
    hp.comp contMDiff_snd.contMDiffOn (fun _ hw => hw.2)
  exact hg.comp_contMDiffOn (h₁.prodMk h₂)

/-- Actual joint division evaluated on a native smooth family
of equal-projection pairs in the exact verified chart is
smooth. This does not postulate any smooth carrier for the
literal pair product. -/
theorem literal_fibre_division_native_along
    {N N' : Type*} [NormedAddCommGroup N'] [NormedSpace ℝ N']
    [TopologicalSpace N] [ChartedSpace N' N]
    (J : ModelWithCorners ℝ N' N') {Z : Set N}
    (j : ↥A.centers) (u v : N→U) (hPair : ∀ x, p_U (u x) = p_U (v x))
    (hu : ContMDiffOn J IE ∞ u Z) (hv : ContMDiffOn J IE ∞ v Z)
    (hZ : MapsTo u Z (A.stockAt j).source)
    (hg : ContMDiff (ModelWithCorners.prod IV IV) IV ∞ (fun w : G×G => w.2*w.1⁻¹)) :
    ContMDiffOn J IV ∞ (fun x => A.literalFibreDivision ⟨(u x,v x),hPair x⟩) Z := by
  let S := A.literalFibrePairWindow j
  let z (x : N) : L := ⟨(u x,v x),hPair x⟩
  have hm : MapsTo (fun x => (u x,v x)) Z
      ((A.stockAt j).source ×ˢ (A.stockAt j).source) := by
    intro x hx
    have h : z x∈S := hZ hx
    exact (A.literal_fibre_pair_window_membership j (z x)).mp h
  have hc := (A.literal_fibre_division_readout_native j hg).comp (hu.prodMk hv) hm
  exact hc.congr (fun x hx => A.literal_fibre_division_readout_exact j (z x) (hZ hx))

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
