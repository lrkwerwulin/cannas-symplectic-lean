import CannasHarness.Chapter30ActualAnchoredBandFiniteSaturation

/-! Keep the exact previously checked native chart at each
member of the true finite proper-level saturation cover.
All domains use the original ambient and quotient topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

section CoverData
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
variable (P : BookActualMomentBandHomeo μ hInv c r)
  (a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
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
local notation "ra" => (bookActualAnchoredPhysicalBandReadoutHomeo P a)
local notation "ρa" => (bookActualAnchoredOrbitBandReadoutHomeo P a)
local notation "IE" => 𝓘(ℝ,E)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IHC" => (ModelWithCorners.prod IH IY)
local notation "IPH" => (ModelWithCorners.prod (ModelWithCorners.prod IV IH) IY)
variable (B : BookActualFixedNativePrincipalAtlas (E:=F) (H:=H) (V:=V)
  (X:=BookPhysicalMomentFibre μ hInv (c+a.val)) G)
  (hμ : Continuous μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)
local notation "W" => (fun x : La => bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt x) hμ)
local notation "O" => (fun x : La => bookActualAnchoredPhaseBase P a (B.sectionAt x))

/-- The two original native maps and the physical equations
on one exact patch at this actual anchor. -/
structure BookActualNativeAnchoredPhasePatch (x : La) where
  physical : Diffeomorph IPH IE ((G×(B.sectionAt x).base)×C) (W x) ∞
  orbit : Diffeomorph IQ IHC (O x) ((B.sectionAt x).base×C) ∞
  writeExact : ∀ w : (G×(B.sectionAt x).base)×C,
    (physical w).val = (ra).symm (w.1.1 • (B.sectionAt x).lift w.1.2,w.2)
  readExact : ∀ u : W x,
    let z := bookActualAnchoredPhaseFixedPoint P a (B.sectionAt x) hμ u
    physical.symm u = (((B.sectionAt x).phase B.free z,(B.sectionAt x).baseReadout z),((ra) u.val).2)
  classExact : ∀ w : (G×(B.sectionAt x).base)×C,
    orbit (bookActualAnchoredPhaseProjection P a (B.sectionAt x) hμ (physical w)) = (w.1.2,w.2)
  baseExact : ∀ q : O x, ((orbit q).1.val,(orbit q).2) = ρa q.val
  momentExact : ∀ w : (G×(B.sectionAt x).base)×C, μ (physical w).val.val = c+w.2.val
  actionExact : ∀ (g : G) (w : (G×(B.sectionAt x).base)×C),
    (physical ((g*w.1.1,w.1.2),w.2)).val =
      @SMul.smul G U₀ (inferInstance : SMul G U₀) g (physical w).val
  anchorExact : ∀ w : G×(B.sectionAt x).base,
    (physical (w,a)).val = bookActualBandLayerIncl a (w.1 • (B.sectionAt x).lift w.2)

/-- A finite selected family of genuine native joint charts
on the two literal spaces, at one fixed physical anchor.
This is not an instance imposing a new total-space topology. -/
structure BookActualNativeFiniteAnchoredPhaseCover where
  centers : Finset La
  chart : ∀ x : ↥centers, BookActualNativeAnchoredPhasePatch (E:=E) P a B hμ x.val
  coversPhysical : ∀ u : U, ∃ x : ↥centers, u∈W x.val
  coversOrbit : ∀ q : Q_U, ∃ x : ↥centers, q∈O x.val
  coversWholeReferenceOrbit : ∀ z : L₀, ∃ x : ↥centers, ∀ (g : G) (t : C),
    (P.physical (g • z,t) : U) ∈ W x.val ∧ p_U (P.physical (g • z,t)) ∈ O x.val

end CoverData

section ProperCover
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
  (a : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local instance bookActualFiniteAnchorCoverReferenceProduct :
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
  (hMul : ContMDiff ((𝓘(ℝ,V)).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞ (fun b : G×G => b.1*b.2))

/-- Select the finite same-anchor native phase and base maps
from the literal proper-band cover. The family and the cover
are now outputs, not input choices on the band. -/
def bookActualNativeProperFiniteAnchoredPhaseCover (hProper : IsProperMap μ) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
    BookActualNativeFiniteAnchoredPhaseCover (E:=E) P a B D.smoothMoment.continuous := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  apply Classical.choice
  obtain ⟨s,_,_,hBand,hBase,hUniform⟩ :=
    book_actual_proper_same_anchor_finite_band_saturation P a m Ω A₀ D K hMul hProper
  have hChart (x : La) :
      Nonempty (BookActualNativeAnchoredPhasePatch (E:=E) P a B D.smoothMoment.continuous x) := by
    obtain ⟨J,Q,hW,hR,hC,hQ,hM,hA,hL,_⟩ :=
      book_actual_native_anchored_band_phase_chart P a D.smoothMoment K.smoothPhysical
        D.smoothInverseFirst x B
    exact ⟨⟨J,Q,hW,hR,hC,hQ,hM,hA,hL⟩⟩
  refine ⟨⟨s,fun x => Classical.choice (hChart x.val),?_,?_,?_⟩⟩
  · intro u
    obtain ⟨x,hx,hu⟩ := hBand u
    exact ⟨⟨x,hx⟩,hu⟩
  · intro q
    obtain ⟨x,hx,hq⟩ := hBase q
    exact ⟨⟨x,hx⟩,hq⟩
  · intro z
    obtain ⟨x,hx,h⟩ := hUniform z
    exact ⟨⟨x,hx⟩,h⟩

end ProperCover
end Cannas.ActualBookNearbyFree
