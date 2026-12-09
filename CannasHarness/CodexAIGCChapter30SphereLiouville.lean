import CannasHarness.CodexAIGCCircleReduction
import CannasHarness.CodexAIGCChapter27SphereMomentImage

/-! Corollary 30.4 (PDF200:b006): the actual Duistermaat--Heckman
measure on the round symplectic sphere. The Hausdorff-area comparison
below is a separate chart-density target, not assumed as a theorem. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum Ch27CP1Moment

abbrev RoundSphereLiouville :=
  LiouvilleMeasure (n := 1) sphereRoundSymplectic

def roundSphereDH (η : RoundSphereLiouville) : Measure ℝ :=
  duistermaatHeckmanMeasure η (fun x => sphereMomentMap x cp1CircleGenerator)

theorem roundSphereDH_eq_map_height (η : RoundSphereLiouville) :
    roundSphereDH η = η.measure.map height := by
  unfold roundSphereDH duistermaatHeckmanMeasure
  simp only [sphereMomentMap_apply_generator]

/-- The native normalized DH statement with actual height moment and
Liouville volume, extended by zero off the moment interval. -/
def roundSphereLiouvilleDHStatement : Prop :=
  ∀ η : RoundSphereLiouville,
    roundSphereDH η = ENNReal.ofReal (2 * Real.pi) • (volume : Measure ℝ).restrict (Icc (-1) 1)

/-- A nonvacuous target that also requires exhibiting the volume measure. -/
def roundSphereLiouvilleDHExistenceStatement : Prop :=
  ∃ η : RoundSphereLiouville,
    roundSphereDH η = ENNReal.ofReal (2 * Real.pi) • (volume : Measure ℝ).restrict (Icc (-1) 1)

/-- The precise missing chart-density comparison for the already existing
Euclidean Hausdorff comap area. The formula is the literal Liouville
density of the actual round symplectic form, not a bare measure identity. -/
def roundSphereHausdorffDensityStatement : Prop :=
  ∀ (p : Sphere) (U : Set (RealCoordinates 2)),
    MeasurableSet U → U ⊆ (chartAt (RealCoordinates 2) p).target →
      unitSphereArea ((chartAt (RealCoordinates 2) p).symm '' U) =
        ∫⁻ y in U, ENNReal.ofReal (liouvilleDensity (n := 1) sphereRoundSymplectic p y) ∂volume

/-- Exact construction once the Hausdorff chart comparison is supplied. -/
def roundSphereLiouvilleFromHausdorff (h : roundSphereHausdorffDensityStatement) : RoundSphereLiouville :=
  ⟨unitSphereArea,h⟩

theorem roundSphereLiouvilleFromHausdorff_measure (h : roundSphereHausdorffDensityStatement) :
    (roundSphereLiouvilleFromHausdorff h).measure = unitSphereArea := rfl

/-- For that actual candidate, the old geometric formula and the literal
DH formula are equivalent. This proves neither global formula. -/
theorem roundSphereLiouvilleDH_fromHausdorff_iff (h : roundSphereHausdorffDensityStatement) :
    (roundSphereDH (roundSphereLiouvilleFromHausdorff h) =
      ENNReal.ofReal (2 * Real.pi) • (volume : Measure ℝ).restrict (Icc (-1) 1)) ↔
        sphereHeightMeasureStatement := by
  rw [roundSphereDH_eq_map_height,roundSphereLiouvilleFromHausdorff_measure]
  rfl

theorem roundSphereLiouvilleDHExists_of_Hausdorff
    (h : roundSphereHausdorffDensityStatement) (hGeo : sphereHeightMeasureStatement) :
    roundSphereLiouvilleDHExistenceStatement :=
  ⟨roundSphereLiouvilleFromHausdorff h,(roundSphereLiouvilleDH_fromHausdorff_iff h).mpr hGeo⟩

#print axioms roundSphereLiouvilleDHExists_of_Hausdorff
#print axioms roundSphereLiouvilleDHStatement
#print axioms roundSphereLiouvilleFromHausdorff_measure
#print axioms roundSphereLiouvilleDH_fromHausdorff_iff
end CannasHarness.Smooth.Ch21SphereRotation
