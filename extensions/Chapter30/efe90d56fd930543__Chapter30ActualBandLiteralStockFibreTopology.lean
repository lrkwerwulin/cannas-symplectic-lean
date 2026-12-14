import CannasHarness.Chapter30ActualBandLiteralStockFibreBundle

/-! The exact stock atlas of the tagged literal fibers detects
the same open sets as the original physical band. Prove the
comparison on true chart intersections, not an atlas axiom. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree.BookActualNativeFiniteAnchoredPhaseCover
open Set Function Topology TopologicalSpace
open scoped Bundle ContDiff Manifold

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
local notation "Y" => (BookActualClockCoordinates ι)
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "IE" => 𝓘(ℝ,E)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IHC" => (ModelWithCorners.prod IH IY)
local notation "IPH" => (ModelWithCorners.prod (ModelWithCorners.prod IV IH) IY)
local notation "IP" => (ModelWithCorners.prod IQ IV)
variable {B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
    (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G}
  {hμ : Continuous μ}
  (A : BookActualNativeFiniteAnchoredPhaseCover (E:=E) P a B hμ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "D" => (BookActualBandLiteralFibre (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "T" => (BookActualBandFibreTagTotal (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "τT" => (bookActualBandFibreTagTopology (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "H₁" => (bookActualBandFibreTagHomeo (hInv:=hInv) (c:=c) (r:=r) hμ)

/-- Local openness on the actual finite stock atlas detects
openness for the original physical band topology. -/
theorem stock_original_band_open_iff_chart_images (s : Set U) :
    IsOpen s ↔ ∀ j : ↥A.centers,
      IsOpen ((A.stockAt j : ↥U → Q_U×G) '' ((A.stockAt j).source ∩ s)) := by
  constructor
  · intro hs j
    exact (A.stockAt j).toOpenPartialHomeomorph.isOpen_image_source_inter hs
  · intro h
    have hi (j : ↥A.centers) : IsOpen ((A.stockAt j).source ∩ s) :=
      ((A.stockAt j).toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source
        (inter_subset_left : (A.stockAt j).source ∩ s ⊆ (A.stockAt j).source)).mp (h j)
    have hs : s = ⋃ j : ↥A.centers, (A.stockAt j).source ∩ s := by
      ext u
      constructor
      · intro hu
        obtain ⟨j,hj⟩ := A.stock_at_covers_original_band.1 u
        exact mem_iUnion.mpr ⟨j,hj,hu⟩
      · intro hu
        obtain ⟨_,hj⟩ := mem_iUnion.mp hu
        exact hj.2
    rw [hs]
    exact isOpen_iUnion hi

/-- Each piece has exactly the same coordinate image before
and after attaching the forced original orbit tag. -/
theorem tagged_stock_chart_image_eq_original (j : ↥A.centers) (s : Set U) :
    letI := τT
    let e := A.taggedStockAt j
    let old := A.stockAt j
    (e : T → Q_U×G) '' (e.source ∩ (H₁) ⁻¹' s) =
      (old : ↥U → Q_U×G) '' (old.source ∩ s) := by
  letI := τT
  let e := A.taggedStockAt j
  let old := A.stockAt j
  obtain ⟨hs,_,_,hf,_⟩ := A.tagged_stock_exact j
  change (e : T → Q_U×G) '' (e.source ∩ (H₁) ⁻¹' s) = _
  ext v
  constructor
  · rintro ⟨z,⟨hz,hzs⟩,rfl⟩
    have he : (H₁) z ∈ old.source := by
      change z∈(H₁) ⁻¹' old.source
      exact hs ▸ hz
    exact ⟨(H₁) z,⟨he,hzs⟩,(hf z).symm⟩
  · rintro ⟨u,⟨hu,hus⟩,rfl⟩
    let z := (H₁).symm u
    have hzu : (H₁) z = u := (H₁).apply_symm_apply u
    have hZ : z∈e.source := by
      rw [hs]
      change (H₁) z ∈ old.source
      rw [hzu]
      exact hu
    have hS : z∈(H₁) ⁻¹' s := (congrArg (fun u' : U => u'∈s) hzu).mpr hus
    exact ⟨z,⟨hZ,hS⟩,(hf z).trans (congrArg old hzu)⟩

/-- The tagged stock bundle charts recover the old physical
topology, by equality of the actual images of every chart piece. -/
theorem tagged_stock_atlas_recovers_old_topology (s : Set U) :
    letI := τT
    IsOpen s ↔ ∀ j : ↥A.centers,
      IsOpen ((A.taggedStockAt j : T → Q_U×G) '' ((A.taggedStockAt j).source ∩ (H₁) ⁻¹' s)) := by
  letI := τT
  constructor
  · intro hs j
    rw [A.tagged_stock_chart_image_eq_original j s]
    exact (A.stock_original_band_open_iff_chart_images s).mp hs j
  · intro h
    apply (A.stock_original_band_open_iff_chart_images s).mpr
    intro j
    rw [← A.tagged_stock_chart_image_eq_original j s]
    exact h j

end Cannas.ActualBookNearbyFree.BookActualNativeFiniteAnchoredPhaseCover
