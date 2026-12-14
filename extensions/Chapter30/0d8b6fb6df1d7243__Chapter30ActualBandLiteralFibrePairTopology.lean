import CannasHarness.Chapter30ActualBandLiteralFibreDivision

/-! Actual global continuity on the unchanged physical fiber
product and the corresponding principal action homeomorphism. -/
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
local notation "aU" => (bookActualBandOriginalSmul (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "fA" => (bookActualBandFibrePairFromAction (hInv:=hInv) (c:=c) (r:=r) hμ)

/-- An actual open patch in the inherited fiber product: its
first physical point is in the previously selected chart.
The second point is forced into the same chart by equality of
the original orbit classes, not by a new neighborhood. -/
def literalFibrePairWindow (j : ↥A.centers) : Opens L :=
  ⟨(fun z : L => z.val.1) ⁻¹' (A.stockAt j).source,
    (A.stockAt j).toOpenPartialHomeomorph.open_source.preimage
      (continuous_fst.comp continuous_subtype_val)⟩

theorem literal_fibre_pair_window_membership (j : ↥A.centers) (z : L) :
    z∈A.literalFibrePairWindow j ↔
      z.val.1∈(A.stockAt j).source ∧ z.val.2∈(A.stockAt j).source := by
  let e := A.stockAt j
  constructor
  · intro h
    change z.val.1∈e.source at h
    have hq : p_U z.val.1∈e.baseSet := e.mem_source.mp h
    exact ⟨h,e.mem_source.mpr (z.property ▸ hq)⟩
  · exact And.left

/-- The phase quotient is a total expression on old ambient
physical pairs, but agrees with division and is regular
only on the verified chart-pair domain. -/
def literalFibreDivisionStockReadout (j : ↥A.centers) (w : U×U) : G :=
  ((A.stockAt j) w.2).2 * (((A.stockAt j) w.1).2)⁻¹

theorem literal_fibre_division_readout_exact (j : ↥A.centers) (z : L)
    (hz : z∈A.literalFibrePairWindow j) :
    A.literalFibreDivision z = A.literalFibreDivisionStockReadout j z.val :=
  A.literal_fibre_division_stock_formula j z ((A.stockAt j).mem_source.mp
    ((A.literal_fibre_pair_window_membership j z).mp hz).1)

theorem literal_fibre_division_readout_continuous (j : ↥A.centers)
    (hg : Continuous (fun w : G×G => w.2*w.1⁻¹)) :
    ContinuousOn (A.literalFibreDivisionStockReadout j)
      ((A.stockAt j).source ×ˢ (A.stockAt j).source) := by
  let e := A.stockAt j
  let S := e.source ×ˢ e.source
  have h₁ : ContinuousOn (fun w : U×U => (e w.1).2) S :=
    continuous_snd.comp_continuousOn (e.toOpenPartialHomeomorph.continuousOn.comp
      continuous_fst.continuousOn (fun _ hw => hw.1))
  have h₂ : ContinuousOn (fun w : U×U => (e w.2).2) S :=
    continuous_snd.comp_continuousOn (e.toOpenPartialHomeomorph.continuousOn.comp
      continuous_snd.continuousOn (fun _ hw => hw.2))
  exact hg.comp_continuousOn (h₁.prodMk h₂)

/-- Joint continuity on ALL original equal-projection pairs
with the inherited topology. Each pair has a common genuine
stock chart by the actual original finite cover, and the open
stock readout there is the unique global original phase. -/
theorem literal_fibre_division_continuous
    (hg : Continuous (fun w : G×G => w.2*w.1⁻¹)) :
    Continuous A.literalFibreDivision := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨j,hj⟩ := A.stock_at_covers_original_band.1 z.val.1
  let S := A.literalFibrePairWindow j
  have hz : z∈S := hj
  have h : ContinuousOn (fun w : L => A.literalFibreDivisionStockReadout j w.val) (S : Set L) :=
    (A.literal_fibre_division_readout_continuous j hg).comp continuous_subtype_val.continuousOn
      (fun w hw => (A.literal_fibre_pair_window_membership j w).mp hw)
  exact (h.congr (fun w hw => A.literal_fibre_division_readout_exact j w hw)).continuousAt
    (S.isOpen.mem_nhds hz)

/-- With exactly the inherited fiber-product topology, this
is the action relation homeomorphism, not just a fiberwise
bijection. Its inverse reads the same original phase. -/
def literalFibrePairHomeomorph
    (hAct : Continuous (fun w : G×M => w.1 • w.2))
    (hg : Continuous (fun w : G×G => w.2*w.1⁻¹)) :
    (G×U) ≃ₜ L where
  toEquiv := A.literalFibrePairEquiv
  continuous_toFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact continuous_snd.prodMk (book_actual_band_original_smul_continuous hμ hAct)
  continuous_invFun := (A.literal_fibre_division_continuous hg).prodMk
    (continuous_fst.comp continuous_subtype_val)

theorem literal_fibre_pair_homeomorph_exact
    (hAct : Continuous (fun w : G×M => w.1 • w.2))
    (hg : Continuous (fun w : G×G => w.2*w.1⁻¹)) (w : G×U) (z : L) :
    let e := A.literalFibrePairHomeomorph hAct hg
    (e w).val = (w.2,aU w.1 w.2) ∧ e.symm z = (A.literalFibreDivision z,z.val.1) :=
  ⟨rfl,rfl⟩

end BookActualNativeFiniteAnchoredPhaseCover
end Cannas.ActualBookNearbyFree
