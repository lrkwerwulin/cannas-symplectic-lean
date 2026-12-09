import CannasHarness.CodexAIGCChapter25GaugeMomentSeparation

/-! §25.4, physical PDF167:b005: the quotient of the actual integrated
zero level is the already native gauge orbit space of flat connections.
No topology or orbifold structure is attached to this comparison. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction Ch25InvariantWedge Ch25IntegratedWedge
  Ch17EuclideanStokes Ch17HodgeOverlap

variable {D G E M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace SurfaceModel B] [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B]
  [T2Space B] [CompactSpace B]

/-- The literal level of the algebraic-dual-valued integrated moment. -/
def GaugeAlgebraicMomentZero (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ) :=
  {A : ConnectionForms ψ // gaugeCurvatureAlgebraicMoment ψ π hπ A κ hκ = 0}

theorem gaugeAlgebraicMoment_zero_preserved
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (f : GaugeTransformations ψ π) (A : GaugeAlgebraicMomentZero ψ π hπ κ hκ) :
    gaugeCurvatureAlgebraicMoment ψ π hπ (f • A.1) κ hκ = 0 := by
  rw [gaugeCurvatureAlgebraicMoment_equivariant ψ π hπ f A.1 κ hκ, A.2, LinearMap.zero_comp]

/-- Restriction of the genuine inverse-pullback gauge action to the
actual algebraic moment zero level. -/
instance ch25AlgebraicMomentZeroGaugeAction
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ) :
    MulAction (GaugeTransformations ψ π) (GaugeAlgebraicMomentZero ψ π hπ κ hκ) where
  smul f A := ⟨f • A.1, gaugeAlgebraicMoment_zero_preserved ψ π hπ κ hκ f A⟩
  one_smul A := Subtype.ext (one_smul _ A.1)
  mul_smul f g A := Subtype.ext (mul_smul f g A.1)

abbrev GaugeAlgebraicMomentZeroQuotient (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ) :=
  MulAction.orbitRel.Quotient (GaugeTransformations ψ π) (GaugeAlgebraicMomentZero ψ π hπ κ hκ)

def gaugeAlgebraicMomentZero_equiv_flat
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (hn : ∀ y, (∀ x, κ x y = 0) → y = 0) :
    GaugeAlgebraicMomentZero ψ π hπ κ hκ ≃ FlatLevel ψ where
  toFun A := ⟨A.1, (gaugeCurvatureAlgebraicMoment_zero_iff_flat ho ψ π hπ A.1 κ hκ hn).mp A.2⟩
  invFun A := ⟨A.1, gaugeCurvatureAlgebraicMoment_zero_of_flat ψ π hπ A.1 κ hκ A.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem gaugeAlgebraicMomentZero_equiv_flat_smul
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (hn : ∀ y, (∀ x, κ x y = 0) → y = 0)
    (f : GaugeTransformations ψ π) (A : GaugeAlgebraicMomentZero ψ π hπ κ hκ) :
    gaugeAlgebraicMomentZero_equiv_flat ho ψ π hπ κ hκ hn (f • A) =
      f • gaugeAlgebraicMomentZero_equiv_flat ho ψ π hπ κ hκ hn A :=
  Subtype.ext rfl

/-- The induced equivalence of the two native orbit quotients, acting
on representatives by the identity on the underlying connection. -/
def gaugeAlgebraicMomentZeroQuotient_equiv_flatModuli
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (hn : ∀ y, (∀ x, κ x y = 0) → y = 0) :
    GaugeAlgebraicMomentZeroQuotient ψ π hπ κ hκ ≃ FlatConnectionModuli ψ π := by
  let e := gaugeAlgebraicMomentZero_equiv_flat ho ψ π hπ κ hκ hn
  apply Quotient.congr e
  intro A C
  change MulAction.orbitRel (GaugeTransformations ψ π) _ A C ↔
    MulAction.orbitRel (GaugeTransformations ψ π) _ (e A) (e C)
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    exact (gaugeAlgebraicMomentZero_equiv_flat_smul ho ψ π hπ κ hκ hn f C).symm.trans (congrArg e hf)
  · rintro ⟨f, hf⟩
    refine ⟨f, e.injective ?_⟩
    exact (gaugeAlgebraicMomentZero_equiv_flat_smul ho ψ π hπ κ hκ hn f C).trans hf

theorem gaugeAlgebraicMomentZeroQuotient_equiv_flatModuli_mk
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (hn : ∀ y, (∀ x, κ x y = 0) → y = 0)
    (A : GaugeAlgebraicMomentZero ψ π hπ κ hκ) :
    gaugeAlgebraicMomentZeroQuotient_equiv_flatModuli ho ψ π hπ κ hκ hn
      (Quotient.mk _ A) = Quotient.mk _ (gaugeAlgebraicMomentZero_equiv_flat ho ψ π hπ κ hκ hn A) :=
  rfl

#print axioms gaugeAlgebraicMoment_zero_preserved
#print axioms ch25AlgebraicMomentZeroGaugeAction
#print axioms gaugeAlgebraicMomentZero_equiv_flat_smul
#print axioms gaugeAlgebraicMomentZeroQuotient_equiv_flatModuli
#print axioms gaugeAlgebraicMomentZeroQuotient_equiv_flatModuli_mk
end CannasHarness.Smooth.Ch25Curvature
