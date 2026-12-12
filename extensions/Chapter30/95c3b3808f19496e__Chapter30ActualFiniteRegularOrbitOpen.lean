import CannasHarness.Chapter30ActualRegularBetaWindowPacket
import CannasHarness.Chapter30ActualOriginalCoarseBetaCoveredMeasure

/-! Identify the actual union of the native coarse window opens
with the quotient image of the original full-rank finite-
stabilizer points. Prove both inclusions: each coarse window
really has regular finite anchors, and every such point has a
packet with its original center. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFiniteRegularBetaMeasure
open Ch30ActualBetaBorelGluing Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualLiteralImageLevelOrbitQuotient

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

def actualOriginalFiniteRegularOrbitSet
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M}
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (c : TD) :
    Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
  {q | ∃ z : ActualNativeFixedLevel μ c,
    actualOriginalLiteralFixedLevelOrbitClass μ hμ c z=q ∧
    Surjective (mfderiv IS Iμ μ z.val : ES→L[ℝ]TD) ∧ Finite (ψ.stabilizer z.val)}

theorem actual_original_coarse_beta_anchor_finite_regular
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M}
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD)
    (P : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c) (x : P.window.Level μ c) :
    Surjective (mfderiv IS Iμ μ (P.window.levelAnchor μ c x) : ES→L[ℝ]TD) ∧
      Finite (ψ.stabilizer (P.window.levelAnchor μ c x)) := by
  let W := P.window
  let a := W.levelAnchor μ c x
  have hg : MDifferentiableAt IS Iμ μ a := hμ.smooth.mdifferentiableAt (by simp)
  have hs : MDifferentiableAt 𝓘(ℝ,P.model) IS W.slice x.val :=
    W.slice_smooth.mdifferentiableAt (by simp)
  have hC := mfderiv_comp x.val hg hs
  have hS := (W.moment_submersion μ hμ hmul).2 x.val
  have hSub : ψ.stabilizer a≤P.H := W.ambient_stabilizer_le_deck P.H P.deck x.val
  refine ⟨fun v=>?_,Finite.of_injective (Subgroup.inclusion hSub) (Subgroup.inclusion_injective hSub)⟩
  obtain ⟨u,hu⟩ := hS v
  change (mfderiv 𝓘(ℝ,P.model) Iμ (μ∘W.slice) x.val : P.model→L[ℝ]TD) u=v at hu
  rw [hC] at hu
  exact ⟨(mfderiv 𝓘(ℝ,P.model) IS W.slice x.val : P.model→L[ℝ]ES) u,hu⟩

theorem actual_original_coarse_beta_openImage_subset_finite_regular
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M}
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD)
    (P : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c) :
    (P.openImage:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c))⊆actualOriginalFiniteRegularOrbitSet μ hμ c := by
  rintro q ⟨x,_,he⟩
  exact ⟨⟨P.window.levelAnchor μ c x,x.property⟩,he,
    actual_original_coarse_beta_anchor_finite_regular μ hμ hmul c P x⟩

variable [IsManifold 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [T2Space M]

/-- No atlas cover is postulated: this is a literal equality
with all actual original points satisfying the two conditions. -/
theorem actual_original_finite_regular_orbit_set_eq_window_union
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD) :
    (⋃ P : ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c,
      (P.openImage:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c)))=
      actualOriginalFiniteRegularOrbitSet μ hμ c := by
  refine subset_antisymm (iUnion_subset (actual_original_coarse_beta_openImage_subset_finite_regular μ hμ hmul c)) ?_
  rintro _ ⟨z,rfl,hR,hFin⟩
  obtain ⟨P,_,_,hz⟩ := exists_actual_original_finite_regular_beta_window_packet hω μ hμ hmul c z hFin hR
  exact mem_iUnion.mpr ⟨P,hz⟩

def actualOriginalFiniteRegularOrbitOpen
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (c : TD) :
    Opens (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
  ⟨actualOriginalFiniteRegularOrbitSet μ hμ c,by
    rw [←actual_original_finite_regular_orbit_set_eq_window_union hω μ hμ hmul c]
    exact isOpen_iUnion fun P=>P.openImage.isOpen⟩

#print axioms actualOriginalFiniteRegularOrbitSet
#print axioms actual_original_coarse_beta_anchor_finite_regular
#print axioms actual_original_coarse_beta_openImage_subset_finite_regular
#print axioms actual_original_finite_regular_orbit_set_eq_window_union
#print axioms actualOriginalFiniteRegularOrbitOpen
end CannasHarness.Smooth.Ch30ActualFiniteRegularBetaMeasure
