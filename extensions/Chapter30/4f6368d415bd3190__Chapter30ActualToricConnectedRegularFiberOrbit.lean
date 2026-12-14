import CannasHarness.Chapter30ActualToricZeroDimensionalLevelPacket
import Mathlib.Topology.Connected.TotallyDisconnected

/-! At toric dimension the same actual original regular-level
orbit quotient is discrete. This is a consequence of the actual
regular window, not an assumption of connected moment fibers.
A compact regular level has finitely many orbits; a nonempty
preconnected regular level has just one, even without compactness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch30ToricConnectedFiber
open Ch30ActualPhaseCoarea Ch30ActualPhaseHaar Ch30ActualSliceLevelAtlas
open Ch30ActualCrossWindow Ch30ActualBetaBorelGluing Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualRegularStabilizerFinite Ch30ToricZeroBeta Ch30ActualFreePhaseReduction
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M : Type} [Fintype I] {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "DD" => CircleProductModel I
local notation "GG" => (I→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "ER" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ER)
local notation "ID" => 𝓘(ℝ,DD)
local notation "IT" => 𝓘(ℝ,TD)
local instance stockToricFiberAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I

variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(CircleProductModel I→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (c : CircleProductModel I→L[ℝ]ℝ)
local notation "LL" => ActualNativeFixedLevel μ c
local notation "QQ" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "q" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

/-- The literal orbit class of a regular point is open in its
original whole-level quotient, even without assuming every
other point on that level is regular. -/
theorem actual_toric_regular_original_orbit_class_open
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n) (z : LL)
    (hz : Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD)) :
    IsOpen ({q z} : Set QQ) := by
  letI : IsManifold ID ∞ GG := standardCircleProductIsManifold I
  obtain ⟨P,_,_,hMem⟩ :=
    exists_actual_original_regular_beta_window_packet hω μ hμ
      (actualStockPhaseMulSmooth (I:=I)) c z hz
  have hImg := actual_toric_parent_beta_packet_image_singleton P hn
  have hEq : q z=P.window.originalOrbitAnchor μ hμ c P.center :=
    mem_singleton_iff.mp (hImg ▸ hMem)
  rw [hEq,←hImg]
  exact P.openImage.isOpen

/-- Discreteness uses the actual original quotient topology
and the true chart at each represented regular point. -/
theorem actual_toric_regular_original_level_orbit_quotient_discrete
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n)
    (hAll : ∀ z : LL,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD)) :
    DiscreteTopology QQ := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro y
  obtain ⟨z,rfl⟩ := (actual_coarea_original_level_class_isOpenQuotientMap hμ c).surjective y
  exact actual_toric_regular_original_orbit_class_open μ hμ c hω hn z (hAll z)

/-- A compact literal regular level has finitely many actual
original orbits, including the possibility of an empty level. -/
theorem actual_toric_compact_regular_original_level_finite_orbit_quotient
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n)
    (hAll : ∀ z : LL,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD))
    (hCompact : IsCompact (μ ⁻¹' ({c}:Set TD))) :
    Finite QQ := by
  letI : DiscreteTopology QQ :=
    actual_toric_regular_original_level_orbit_quotient_discrete μ hμ c hω hn hAll
  letI : CompactSpace LL := isCompact_iff_compactSpace.mp hCompact
  have hπ := actual_coarea_original_level_class_isOpenQuotientMap hμ c
  have hQ := isCompact_range hπ.continuous
  rw [hπ.surjective.range_eq] at hQ
  letI : CompactSpace QQ := isCompact_univ_iff.mp hQ
  exact finite_of_compact_of_discrete

include hμ in
/-- The same continuous original orbit map is constant on the
literal preconnected regular fiber. Equality of its orbit classes
then gives a true translate in the original ambient action. -/
theorem actual_toric_preconnected_regular_original_level_one_orbit
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n)
    (hAll : ∀ z : LL,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD))
    (hConn : IsPreconnected (μ ⁻¹' ({c}:Set TD))) (x y : LL) :
    ∃ g : GG,ψ.action g x.val=y.val := by
  letI : DiscreteTopology QQ :=
    actual_toric_regular_original_level_orbit_quotient_discrete μ hμ c hω hn hAll
  have hc : PreconnectedSpace LL := isPreconnected_iff_preconnectedSpace.mp hConn
  exact (actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c x y).mp
    (hc.constant (actual_coarea_original_level_class_isOpenQuotientMap hμ c).continuous)

include hμ in
/-- Set-level characterization for an attained regular value,
with no free-action, global convexity or compactness premise. -/
theorem actual_toric_regular_original_level_preconnected_iff_orbit_range
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n)
    (hAll : ∀ z : LL,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD)) (x : LL) :
    IsPreconnected (μ ⁻¹' ({c}:Set TD)) ↔
      μ ⁻¹' ({c}:Set TD)=range (fun g : GG=>ψ.action g x.val) := by
  constructor
  · intro hc
    ext p
    constructor
    · intro hp
      exact actual_toric_preconnected_regular_original_level_one_orbit μ hμ c hω hn hAll hc x
        ⟨p,hp⟩
    · rintro ⟨g,rfl⟩
      change μ (ψ.action g x.val)=c
      exact (actual_original_phase_moment_action_invariant ψ w μ hμ g x.val).trans x.property
  · intro e
    rw [e]
    exact (isConnected_range (ψ.smooth.continuous.comp
      (continuous_id.prodMk continuous_const))).isPreconnected

#print axioms actual_toric_regular_original_orbit_class_open
#print axioms actual_toric_regular_original_level_orbit_quotient_discrete
#print axioms actual_toric_compact_regular_original_level_finite_orbit_quotient
#print axioms actual_toric_preconnected_regular_original_level_one_orbit
#print axioms actual_toric_regular_original_level_preconnected_iff_orbit_range
end CannasHarness.Smooth.Ch30ToricConnectedFiber
