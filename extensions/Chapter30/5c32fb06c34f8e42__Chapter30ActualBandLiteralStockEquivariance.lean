import CannasHarness.Chapter30ActualBandLiteralTaggedAction
import CannasHarness.Chapter30ActualBandLiteralStockFibreBundle

/-! The actual original left action is principal in the
already selected tagged stock charts and literal fibers.
No total-space topology, actual orbit class or chart is changed. -/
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

local notation "aU" => (bookActualBandOriginalSmul (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "aD" => (bookActualBandLiteralFibreAction (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "aT" => (bookActualBandFibreTagAction (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "W" => (fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) hμ)

/-- The true tagged local chart acts on the same base point
and multiplies the original phase on the left. -/
theorem tagged_stock_original_left (j : ↥A.centers) (g : G) (z : T) :
    letI := τT
    letI := aT
    let e := A.taggedStockAt j
    z∈e.source → g • z ∈ e.source ∧ e (g • z) = (z.proj,g*(e z).2) := by
  letI := τT
  letI := aT
  intro e hz
  let old := A.stockAt j
  obtain ⟨hS,_,_,hF,_⟩ := A.tagged_stock_exact j
  have hw : (H₁) z∈old.source :=
    Eq.mp (congrArg (fun s : Set T => z∈s) hS) hz
  let w : W j.val := ⟨(H₁) z,hw⟩
  have hLeft := (A.chart j).stock_trivialization_original_left g w
  have hH : (H₁) (g • z) = aU g ((H₁) z) :=
    (book_actual_band_tag_action_exact hμ g z).2
  have hO : (H₁) (g • z) ∈ old.source :=
    Eq.mpr (congrArg (fun u : U => u∈old.source) hH) hLeft.1
  refine ⟨Eq.mpr (congrArg (fun s : Set T => g • z∈s) hS) hO,?_⟩
  exact (hF (g • z)).trans ((congrArg (fun u : U => old u) hH).trans
    (hLeft.2.trans (Prod.ext z.snd.property
      (congrArg (g * ·) (congrArg (Prod.snd : Q_U×G → G) (hF z)).symm))))

include A

/-- Freeness is verified on the whole literal tagged total,
using the actual covering stock charts and their left phase. -/
theorem tagged_stock_original_action_free (g : G) (z : T) :
    letI := τT
    letI := aT
    g • z = z → g = 1 := by
  letI := τT
  letI := aT
  intro hFix
  obtain ⟨j,hj⟩ := A.stock_at_covers_original_band.1 ((H₁) z)
  let e := A.taggedStockAt j
  have hz : z∈e.source :=
    Eq.mpr (congrArg (fun s : Set T => z∈s) (A.tagged_stock_exact j).1) hj
  have h := (A.tagged_stock_original_left j g z hz).2
  have hp : g*(e z).2 = (e z).2 :=
    congrArg (Prod.snd : Q_U×G → G) (h.symm.trans (congrArg (fun v : T => e v) hFix))
  exact mul_right_cancel (hp.trans (one_mul (e z).2).symm)

theorem literal_stock_fibre_action_free (q : Q_U) (g : G) (u : D q) :
    letI := aD q
    g • u = u → g = 1 := by
  letI := aD q
  letI := aT
  intro hu
  exact A.tagged_stock_original_action_free g (Bundle.TotalSpace.mk q u)
    ((book_actual_band_tag_action_fibre_mk hμ q g u).trans (congrArg (Bundle.TotalSpace.mk q) hu))

/-- There is a unique actual original phase transporting
one true representative of a fiber to another one. -/
theorem literal_stock_fibre_unique_translate (q : Q_U) (u v : D q) :
    letI := aD q
    ∃! g : G, g • u = v := by
  letI := aD q
  obtain ⟨g,hg⟩ := book_actual_band_literal_fibre_action_transitive hμ q u v
  refine ⟨g,hg,?_⟩
  intro k hk
  have hf : (g⁻¹*k) • u = u := by rw [mul_smul,hk,← hg,inv_smul_smul]
  have hh := A.literal_stock_fibre_action_free q (g⁻¹*k) u hf
  calc
    k = g*(g⁻¹*k) := by rw [← mul_assoc,mul_inv_cancel,one_mul]
    _ = g := by rw [hh,mul_one]

/-- The homeomorphism of each literal inherited fiber
intertwines the true original action with left multiplication. -/
theorem literal_stock_fibre_chart_left (j : ↥A.centers) (q : Q_U)
    (hq : q∈(A.stockAt j).baseSet) (g : G) (u : D q) :
    letI := aD q
    A.literalFibreChart j q hq (g • u) = g * A.literalFibreChart j q hq u := by
  letI := aD q
  let old := A.stockAt j
  have hu : u.val∈W j.val := old.mem_source.mpr (u.property.symm ▸ hq)
  let w : W j.val := ⟨u.val,hu⟩
  have h := ((A.chart j).stock_trivialization_original_left g w).2
  exact (A.literal_fibre_chart_exact j q hq (g • u) g).1.trans
    ((congrArg (Prod.snd : Q_U×G → G) h).trans
      (congrArg (g * ·) (A.literal_fibre_chart_exact j q hq u g).1.symm))

end Cannas.ActualBookNearbyFree.BookActualNativeFiniteAnchoredPhaseCover
