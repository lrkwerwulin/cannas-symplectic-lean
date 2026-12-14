import CannasHarness.Chapter30ActualToricConnectedRegularFiberOrbit

/-! The actual connected components of a literal original regular
toric level, without a global connectedness assumption, are exactly
its original orbits. The matching of quotient classes is canonical. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch30ToricMultiplicity
open Ch30ToricConnectedFiber Ch30ActualPhaseCoarea Ch30ActualSliceLevelAtlas
open Ch30ActualCrossWindow Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualFreePhaseReduction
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
local instance stockToricComponentAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I

variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(CircleProductModel I→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (c : CircleProductModel I→L[ℝ]ℝ)
local notation "LL" => ActualNativeFixedLevel μ c
local notation "QQ" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "q" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c

include hμ in
/-- Literal ambient action, restricted to the original fixed
level by actual moment invariance. -/
def actualToricOriginalOrbitInFixedLevel (x : LL) (g : GG) : LL :=
  ⟨ψ.action g x.val,(actual_original_phase_moment_action_invariant ψ w μ hμ g x.val).trans x.property⟩

omit [T2Space M] in
theorem actual_toric_original_orbit_range_eq_fixed_level_quotient_fiber (x : LL) :
    range (actualToricOriginalOrbitInFixedLevel μ hμ c x)=q ⁻¹' ({q x}:Set QQ) := by
  ext y
  change (∃ g : GG,actualToricOriginalOrbitInFixedLevel μ hμ c x g=y) ↔ q y=q x
  constructor
  · rintro ⟨g,hg⟩
    exact ((actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c x y).mpr
      ⟨g,congrArg Subtype.val hg⟩).symm
  · intro hq
    obtain ⟨g,hg⟩ := (actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c x y).mp hq.symm
    exact ⟨g,Subtype.ext hg⟩

omit [T2Space M] in
theorem actual_toric_original_orbit_in_fixed_level_continuous (x : LL) :
    Continuous (actualToricOriginalOrbitInFixedLevel μ hμ c x) := by
  letI : IsManifold ID ∞ GG := standardCircleProductIsManifold I
  exact (ψ.smooth.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- The component of a regular representative is computed with
the literal original subspace topology. Other points of this
same level need not be assumed regular for this statement. -/
theorem actual_toric_regular_component_eq_original_orbit_range
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n) (x : LL)
    (hx : Surjective (mfderiv IE IT μ x.val : ER→L[ℝ]TD)) :
    connectedComponent x=range (actualToricOriginalOrbitInFixedLevel μ hμ c x) := by
  have hR := actual_toric_original_orbit_range_eq_fixed_level_quotient_fiber μ hμ c x
  have hπ := actual_coarea_original_level_class_isOpenQuotientMap hμ c
  have hq := actual_toric_regular_original_orbit_class_open μ hμ c hω hn x hx
  have hF := actual_toric_original_orbit_in_fixed_level_continuous μ hμ c x
  have hOpen : IsOpen (range (actualToricOriginalOrbitInFixedLevel μ hμ c x)) :=
    hR.symm ▸ hq.preimage hπ.continuous
  have hC : IsClopen (range (actualToricOriginalOrbitInFixedLevel μ hμ c x)) :=
    ⟨(isCompact_range hF).isClosed,hOpen⟩
  have hMem : x∈range (actualToricOriginalOrbitInFixedLevel μ hμ c x) := by
    rw [hR]
    exact mem_singleton _
  exact (hC.connectedComponent_subset hMem).antisymm ((isConnected_range hF).subset_connectedComponent hMem)

theorem actual_toric_regular_component_classes_eq_iff_original_orbit_classes_eq
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n)
    (hAll : ∀ z : LL,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD)) (x y : LL) :
    ConnectedComponents.mk x=ConnectedComponents.mk y ↔ q x=q y := by
  rw [ConnectedComponents.coe_eq_coe',
    actual_toric_regular_component_eq_original_orbit_range μ hμ c hω hn y (hAll y),
    actual_toric_original_orbit_range_eq_fixed_level_quotient_fiber μ hμ c y]
  rfl

/-- The forward map sends the component of x to the actual
original orbit class of the same x. No chosen component count
is imported. -/
def actualToricRegularLevelComponentsEquivOriginalOrbits
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n)
    (hAll : ∀ z : LL,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD)) :
    ConnectedComponents LL ≃ QQ := by
  let hEq := actual_toric_regular_component_classes_eq_iff_original_orbit_classes_eq μ hμ c hω hn hAll
  let f : ConnectedComponents LL → QQ :=
    Quotient.lift q (fun x y h=> (hEq x y).mp (Quotient.sound h))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe b
    exact (hEq x y).mpr h
  · intro a
    obtain ⟨x,rfl⟩ := (actual_coarea_original_level_class_isOpenQuotientMap hμ c).surjective a
    exact ⟨ConnectedComponents.mk x,rfl⟩

@[simp] theorem actual_toric_regular_level_component_equiv_applies_to_representative
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n)
    (hAll : ∀ z : LL,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD)) (x : LL) :
    actualToricRegularLevelComponentsEquivOriginalOrbits μ hμ c hω hn hAll (ConnectedComponents.mk x)=q x :=
  rfl

include hμ in
theorem actual_toric_compact_regular_original_level_finite_components
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n)
    (hAll : ∀ z : LL,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD))
    (hC : IsCompact (μ ⁻¹' ({c}:Set TD))) :
    Finite (ConnectedComponents LL) := by
  letI : Finite QQ := actual_toric_compact_regular_original_level_finite_orbit_quotient μ hμ c hω hn hAll hC
  let e := actualToricRegularLevelComponentsEquivOriginalOrbits μ hμ c hω hn hAll
  exact Finite.of_injective e e.injective

#print axioms actualToricOriginalOrbitInFixedLevel
#print axioms actual_toric_original_orbit_range_eq_fixed_level_quotient_fiber
#print axioms actual_toric_original_orbit_in_fixed_level_continuous
#print axioms actual_toric_regular_component_eq_original_orbit_range
#print axioms actual_toric_regular_component_classes_eq_iff_original_orbit_classes_eq
#print axioms actualToricRegularLevelComponentsEquivOriginalOrbits
#print axioms actual_toric_regular_level_component_equiv_applies_to_representative
#print axioms actual_toric_compact_regular_original_level_finite_components
end CannasHarness.Smooth.Ch30ToricMultiplicity
