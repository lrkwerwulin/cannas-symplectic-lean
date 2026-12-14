import CannasHarness.Chapter30ActualNativeAnchoredStockTrivialization

/-! The finite index of the verified proper native band cover
now selects stock trivializations of the actual physical
projection. No total-space topology or action is replaced. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree.BookActualNativeFiniteAnchoredPhaseCover
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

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
local notation "W" => (fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) hμ)
local notation "O" => (fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x))

/-- The stock trivialization of the original quotient projection
at a selected member of the existing finite proper-band cover. -/
def stockAt (j : ↥A.centers) : Bundle.Trivialization G (fun u : U => p_U u) :=
  (A.chart j).stockTrivialization

/-- The original finite index carries stock charts on all
actual physical and orbit-band points. Both partial directions
are native on the same true opens, with original class first. -/
theorem stock_at_covers_original_band :
    (∀ u : U, ∃ j : ↥A.centers, u∈(A.stockAt j).source) ∧
      (∀ q : Q_U, ∃ j : ↥A.centers, q∈(A.stockAt j).baseSet) ∧
      ∀ j : ↥A.centers,
        let e := A.stockAt j
        e.source = (W j.val : Set U) ∧ e.baseSet = (O j.val : Set Q_U) ∧
        e.target = (O j.val : Set Q_U) ×ˢ (univ : Set G) ∧
        ContMDiffOn IE IP ∞ e e.source ∧
        ContMDiffOn IP IE ∞ e.toOpenPartialHomeomorph.symm e.target ∧
        ∀ u : U, u∈e.source → (e u).1 = p_U u := by
  refine ⟨A.coversPhysical,A.coversOrbit,?_⟩
  intro j
  obtain ⟨hs,hb,ht⟩ := (A.chart j).stock_trivialization_domains
  obtain ⟨hf,hg⟩ := (A.chart j).stock_trivialization_native
  exact ⟨hs,hb,ht,hf,hg,fun _ hu => (A.stockAt j).coe_fst hu⟩

/-- One of these same real stock charts still serves every
clock and every original left translate of a reference orbit. -/
theorem stock_at_covers_original_whole_reference_orbit (z : L₀) :
    ∃ j : ↥A.centers, ∀ (g : G) (t : C),
      (P.physical (g • z,t) : U) ∈ (A.stockAt j).source ∧
      p_U (P.physical (g • z,t)) ∈ (A.stockAt j).baseSet :=
  A.coversWholeReferenceOrbit z

end Cannas.ActualBookNearbyFree.BookActualNativeFiniteAnchoredPhaseCover
