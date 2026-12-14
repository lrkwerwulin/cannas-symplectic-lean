import CannasHarness.Chapter30ActualNativePrincipalStockTrivialization
import CannasHarness.Chapter30ActualTransportedWholePrincipalPatch

/-! Assemble the genuine centered charts on one exact individual
physical level. The family consists of stock local trivializations
of the actual quotient, compatible with the already native smooth
structures and actual left action. Properness gives a finite subcover. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

section FixedAtlas

variable (G : Type*) [Group G] {X E H V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [TopologicalSpace G] [ChartedSpace V G] [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IV IQ)

/-- A chosen native principal chart family on the literal orbit
quotient, with one true smooth centered section per physical point.
It changes neither total-space nor quotient topology. -/
structure BookActualFixedNativePrincipalAtlas where
  free : ∀ (g : G) (x : X), g • x = x → g = 1
  smoothAction : ContMDiff ((IV).prod IX) IX ∞ (fun a : G×X => a.1 • a.2)
  smoothClass : ContMDiff IX IQ ∞ p
  sectionAt : ∀ x : X, BookActualCenteredOrbitSection (E:=E) (H:=H) G x
  smoothPhase : ∀ x : X, ContMDiff IX IV ∞ ((sectionAt x).phase free)

namespace BookActualFixedNativePrincipalAtlas

variable {G} (A : BookActualFixedNativePrincipalAtlas (E:=E) (H:=H) (V:=V) (X:=X) G)

/-- The actual partial stock trivialization at any chosen center. -/
def stockAt (x : X) : Bundle.Trivialization G p :=
  (A.sectionAt x).nativePrincipalStockTrivialization A.free A.smoothAction A.smoothClass (A.smoothPhase x)

theorem stock_at_contains_center (x : X) : x ∈ (A.stockAt x).source :=
  (A.sectionAt x).memCenter

theorem stock_at_covers_actual_base (q : Q) : ∃ x : X, q ∈ (A.stockAt x).baseSet := by
  obtain ⟨x,rfl⟩ := book_band_orbit_class_surjective G q
  exact ⟨x,(A.stockAt x).mem_source.mp (A.stock_at_contains_center x)⟩

theorem stock_at_native (x : X) :
    let e := A.stockAt x
    ContMDiffOn IX ((IQ).prod IV) ∞ e e.source ∧
      ContMDiffOn ((IQ).prod IV) IX ∞ e.toOpenPartialHomeomorph.symm e.target :=
  (A.sectionAt x).native_principal_stock_smooth A.free A.smoothAction A.smoothClass (A.smoothPhase x)

/-- The chosen chart family serves the original signed action,
without putting another action on the total space. -/
theorem stock_at_positive_action (x : X) (z : (A.sectionAt x).saturation) (g : G) :
    g • z.val ∈ (A.stockAt x).source ∧
      A.stockAt x (g • z.val) = (p z.val,g * (A.stockAt x z.val).2) :=
  (A.sectionAt x).native_principal_stock_left_action A.free A.smoothAction A.smoothClass (A.smoothPhase x) z g

/-- On the actual triple base, composition of the true stock
fiber coordinate changes is accompanied by the literal native
group product on the same three gauges. -/
theorem stock_at_true_triple_coherence (x y z : X)
    (q : (A.sectionAt x).triplePrincipalBase (A.sectionAt y) (A.sectionAt z)) (g : G) :
    let S := A.sectionAt x
    let T := A.sectionAt y
    let R := A.sectionAt z
    let t₀ := S.overlapGauge T A.free
      (Opens.inclusion (S.triple_principal_base_le_ST T R) q)
    let t₁ := T.overlapGauge R A.free
      (Opens.inclusion (S.triple_principal_base_le_TR T R) q)
    let t₂ := S.overlapGauge R A.free
      (Opens.inclusion (S.triple_principal_base_le_SR T R) q)
    (A.stockAt x).coordChange (A.stockAt y) q.val g = g*t₀ ∧
      (A.stockAt y).coordChange (A.stockAt z) q.val (g*t₀) = g*t₂ ∧ t₀*t₁ = t₂ := by
  let S := A.sectionAt x
  let T := A.sectionAt y
  let R := A.sectionAt z
  let qST := Opens.inclusion (S.triple_principal_base_le_ST T R) q
  let qTR := Opens.inclusion (S.triple_principal_base_le_TR T R) q
  let qSR := Opens.inclusion (S.triple_principal_base_le_SR T R) q
  let t₀ := S.overlapGauge T A.free qST
  let t₁ := T.overlapGauge R A.free qTR
  let t₂ := S.overlapGauge R A.free qSR
  have hc : t₀*t₁ = t₂ :=
    S.triple_principal_gauge_cocycle T R A.free A.smoothAction A.smoothClass
      (A.smoothPhase x) (A.smoothPhase y) (A.smoothPhase z) q
  refine ⟨S.native_principal_stock_coord_change T A.free A.smoothAction A.smoothClass
    (A.smoothPhase x) (A.smoothPhase y) (g,qST),?_,hc⟩
  change (A.stockAt y).coordChange (A.stockAt z) q.val (g*t₀) = g*t₂
  calc
    _ = (g*t₀)*t₁ :=
      T.native_principal_stock_coord_change R A.free A.smoothAction A.smoothClass
        (A.smoothPhase y) (A.smoothPhase z) (g*t₀,qTR)
    _ = g*t₂ := by rw [mul_assoc,hc]

/-- The cover is by genuine stock source and base opens. If
the literal level is compact, retain a finite actual subcover. -/
theorem stock_at_finite_actual_subcover [CompactSpace X] :
    ∃ c : Finset X, (∀ z : X, ∃ x ∈ c, z ∈ (A.stockAt x).source) ∧
      ∀ q : Q, ∃ x ∈ c, q ∈ (A.stockAt x).baseSet := by
  classical
  have h : (univ : Set X) ⊆ ⋃ x : X, (A.stockAt x).source :=
    fun z _ => mem_iUnion.mpr ⟨z,A.stock_at_contains_center z⟩
  obtain ⟨c,hc⟩ := isCompact_univ.elim_finite_subcover (fun x => (A.stockAt x).source)
    (fun x => (A.stockAt x).open_source) h
  have hx (z : X) : ∃ x ∈ c, z ∈ (A.stockAt x).source := by
    obtain ⟨x,hx,hz⟩ := mem_iUnion₂.mp (hc (mem_univ z))
    exact ⟨x,hx,hz⟩
  refine ⟨c,hx,?_⟩
  intro q
  obtain ⟨z,rfl⟩ := book_band_orbit_class_surjective G q
  obtain ⟨x,hxc,hxz⟩ := hx z
  exact ⟨x,hxc,(A.stockAt x).mem_source.mp hxz⟩

end BookActualFixedNativePrincipalAtlas
end FixedAtlas

section ActualLevel
variable {ι G E F H M V : Type*} [Fintype ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M] [T2Space M]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IF" => 𝓘(ℝ,F)
local notation "IV" => 𝓘(ℝ,V)
local instance bookActualNativePrincipalAtlasProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable (m : BookActualClockCoordinates ι ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
  (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=BookPhysicalMomentFibre μ hInv c))
  (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
  {α : ι → BookPhysicalMomentFibre μ hInv c → F →L[ℝ] ℝ}
  {κ : ι → BookNativeTwoForm F (BookPhysicalMomentFibre μ hInv c)}
  (K : BookActualSignedCouplingEval P Ω
    (bookNativeTwoPullback (E:=F) (F:=E) (Subtype.val : BookPhysicalMomentFibre μ hInv c → M) Ω) α κ)
  (hMul : ContMDiff ((𝓘(ℝ,V)).prod (𝓘(ℝ,V))) 𝓘(ℝ,V) ∞ (fun a : G×G => a.1*a.2))

/-- Construct the fixed native principal atlas on the actual
original physical level and the same original native quotient.
No principal projection atlas is supplied on that target level. -/
def bookActualTransportedNativePrincipalAtlas :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V) (X:=Lt) G := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let hFree := book_actual_transported_level_free t P D.freeReference
  let A := book_actual_transported_fixed_orbit_projection t P A₀
  have hAct : ContMDiff ((IV).prod IF) IF ∞ (fun u : G×Lt => u.1 • u.2) :=
    book_actual_transported_level_action_smooth t P D.smoothMoment.continuous
      K.smoothPhysical D.smoothInverseFirst D.smoothAction
  have hPatch (z : Lt) : ∃ S : BookActualCenteredOrbitSection (E:=F) (H:=H) G z,
      ContMDiff IF IV ∞ (S.phase hFree) := by
    obtain ⟨S,e,_,he,_,_⟩ := book_actual_transported_whole_native_principal_patch P t m Ω A₀ D K hMul z
    refine ⟨S,?_⟩
    have hr : (Prod.fst ∘ e.symm) = S.phase hFree :=
      funext fun w => congrArg Prod.fst (he w)
    rw [← hr]
    exact contMDiff_fst.comp e.symm.contMDiff
  exact ⟨hFree,hAct,A.smoothClass,(fun z => Classical.choose (hPatch z)),
    fun z => Classical.choose_spec (hPatch z)⟩

include hMul in
/-- Properness of the original moment makes this very fixed-level
principal atlas finitely cover both the actual total and base. -/
theorem book_actual_transported_native_principal_finite_subcover (hProper : IsProperMap μ) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    let B := bookActualTransportedNativePrincipalAtlas P t m Ω A₀ D K hMul
    ∃ a : Finset Lt, (∀ z : Lt, ∃ x ∈ a, z ∈ (B.stockAt x).source) ∧
      ∀ q : Qt, ∃ x ∈ a, q ∈ (B.stockAt x).baseSet := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let B := bookActualTransportedNativePrincipalAtlas P t m Ω A₀ D K hMul
  have hc : IsCompact (μ ⁻¹' ({c+t.val} : Set Y)) :=
    hProper.isCompact_preimage isCompact_singleton
  letI : CompactSpace Lt := isCompact_iff_compactSpace.mp hc
  exact B.stock_at_finite_actual_subcover

end ActualLevel
end Cannas.ActualBookNearbyFree
