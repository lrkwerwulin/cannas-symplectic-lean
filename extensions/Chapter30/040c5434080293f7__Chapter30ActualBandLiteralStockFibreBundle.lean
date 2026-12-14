import CannasHarness.Chapter30ActualBandLiteralFibreTag
import CannasHarness.Chapter30ActualNativeFiniteBandStockCover

/-! A genuine stock FiberBundle, using the literal original
fibers and the exact old finite stock trivialization atlas.
No bundle-core gluing or constant substitute fiber is used. -/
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

/-- Precompose the exact original chart with canonical forgetting
and keep the stock projection's literal base tag. -/
def taggedStockAt (j : ↥A.centers) :
    letI := τT
    Bundle.Trivialization G (π G D) := by
  letI := τT
  let old := A.stockAt j
  let h := H₁
  let e := old.compHomeomorph h
  have hp : ((fun u : U => p_U u) ∘ h) = (π G D) :=
    funext (fun z : T => z.snd.property)
  refine ⟨e.toOpenPartialHomeomorph,e.baseSet,e.open_baseSet,?_,e.target_eq,?_⟩
  · exact e.source_eq.trans (congrArg (fun f : T → Q_U => f ⁻¹' e.baseSet) hp)
  · intro z hz
    exact (e.coe_fst hz).trans z.snd.property

theorem tagged_stock_exact (j : ↥A.centers) :
    letI := τT
    let e := A.taggedStockAt j
    let old := A.stockAt j
    e.source = (H₁) ⁻¹' old.source ∧ e.baseSet = old.baseSet ∧ e.target = old.target ∧
      (∀ z : T, e z = old ((H₁) z)) ∧
      ∀ v : Q_U×G, (H₁) (e.toOpenPartialHomeomorph.symm v) = old.toOpenPartialHomeomorph.symm v := by
  letI := τT
  refine ⟨rfl,rfl,rfl,fun _ => rfl,?_⟩
  intro v
  exact (H₁).apply_symm_apply ((A.stockAt j).toOpenPartialHomeomorph.symm v)

/-- In a genuine old stock chart, the fiber homeomorphism is
on the physical preimage itself with its inherited topology. -/
def literalFibreChart (j : ↥A.centers) (q : Q_U) (hq : q∈(A.stockAt j).baseSet) :
    D q ≃ₜ G := by
  change ((fun u : U => p_U u) ⁻¹' ({q} : Set Q_U)) ≃ₜ G
  exact (A.stockAt j).preimageSingletonHomeomorph hq

theorem literal_fibre_chart_exact (j : ↥A.centers) (q : Q_U)
    (hq : q∈(A.stockAt j).baseSet) (u : D q) (g : G) :
    A.literalFibreChart j q hq u = ((A.stockAt j) u.val).2 ∧
      ((A.literalFibreChart j q hq).symm g).val = (A.stockAt j).toOpenPartialHomeomorph.symm (q,g) :=
  ⟨rfl,rfl⟩

/-- The stock FiberBundle on the exact literal fiber family.
Its atlas is precisely the old finite stock charts, moved only
by the canonical tag/forget comparison. -/
@[implicit_reducible] def literalStockFiberBundle :
    letI := τT
    FiberBundle G D := by
  letI := τT
  have hCover (q : Q_U) : ∃ j : ↥A.centers, q∈(A.taggedStockAt j).baseSet :=
    A.stock_at_covers_original_band.2.1 q
  let pick (q : Q_U) : ↥A.centers := Classical.choose (hCover q)
  exact ⟨book_actual_band_fibre_tag_mk_inducing (hInv:=hInv) (c:=c) (r:=r) hμ,
    Set.range A.taggedStockAt, fun q => A.taggedStockAt (pick q),
    fun q => Classical.choose_spec (hCover q), fun q => ⟨pick q,rfl⟩⟩

theorem literal_stock_bundle_atlas_exact :
    letI := τT
    letI := A.literalStockFiberBundle
    FiberBundle.trivializationAtlas G D = Set.range A.taggedStockAt :=
  rfl

end Cannas.ActualBookNearbyFree.BookActualNativeFiniteAnchoredPhaseCover
