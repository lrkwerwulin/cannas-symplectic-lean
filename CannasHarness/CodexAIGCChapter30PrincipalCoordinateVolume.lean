import CannasHarness.CodexAIGCChapter30PrincipalChartDerivative

/-! Cannas da Silva §30.3, physical 203 / printed 195, b015–017.
The ordered real Euclidean model split used by the principal angle/time chart. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped Manifold ContDiff
open Module
namespace CannasHarness.Smooth.Ch30LocalDHDensity

private theorem measurePreserving_prodCongr_volume
    {A B C D : Type*} [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [MeasureSpace D]
    [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
    (a : A ≃ᵐ C) (d : B ≃ᵐ D)
    (ha : MeasurePreserving a) (hd : MeasurePreserving d) :
    MeasurePreserving (a.prodCongr d) := by
  refine ⟨(a.prodCongr d).measurable,?_⟩
  change Measure.map (Prod.map a d) (volume.prod volume) = volume.prod volume
  rw [← Measure.map_prod_map _ _ a.measurable d.measurable,ha.map_eq,hd.map_eq]

/-- Peel off the actual last coordinate, keeping preceding coordinates
in their original order. -/
def euclideanLastSplit (d : ℕ) : RealCoordinates (d+1) ≃ᵐ RealCoordinates d × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin (d+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) (Fin.last d))).trans
      (MeasurableEquiv.prodComm.trans
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).prodCongr (MeasurableEquiv.refl ℝ)))

theorem euclideanLastSplit_preserves_volume (d : ℕ) :
    MeasurePreserving (euclideanLastSplit d) := by
  unfold euclideanLastSplit
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) (Fin.last d))).trans ?_
  refine (measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin d → ℝ)))).trans ?_
  exact measurePreserving_prodCongr_volume _ _
    (PiLp.volume_preserving_toLp (ι := Fin d)) (MeasurePreserving.id _)

theorem euclideanLastSplit_apply (d : ℕ) (v : RealCoordinates (d+1)) :
    euclideanLastSplit d v =
      (WithLp.toLp 2 (fun i : Fin d => v i.castSucc), v (Fin.last d)) := by
  apply Prod.ext
  · ext i
    change v ((Fin.last d).succAbove i) = v i.castSucc
    rw [Fin.succAbove_last]
  · rfl

/-- The ordered model coordinates are reduced base, period-one angle,
then increasing time. -/
def principalEuclideanSplit (m : ℕ) :
    RealCoordinates (2*(m+1)) ≃ᵐ ((ReducedModel m × ℝ) × ℝ) :=
  (euclideanLastSplit (2*m+1)).trans
    ((euclideanLastSplit (2*m)).prodCongr (MeasurableEquiv.refl ℝ))

theorem principalEuclideanSplit_preserves_volume (m : ℕ) :
    MeasurePreserving (principalEuclideanSplit m) :=
  (euclideanLastSplit_preserves_volume (2*m+1)).trans
    (measurePreserving_prodCongr_volume _ _ (euclideanLastSplit_preserves_volume (2*m))
      (MeasurePreserving.id _))

/-- The actual split sends the native standard orthonormal basis to the
double-snoc rows used by the signed top-form calculation. -/
theorem principalEuclideanSplit_rows (m : ℕ) (i : Fin (2*(m+1))) :
    principalEuclideanSplit m (EuclideanSpace.single i 1) = principalWindowRows m i := by
  change Prod.map (euclideanLastSplit (2*m)) id
    (euclideanLastSplit (2*m+1) (EuclideanSpace.single i 1)) = _
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [euclideanLastSplit_apply]
    simp [principalWindowRows,euclideanLastSplit_apply]
    rfl
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [euclideanLastSplit_apply]
      simp [euclideanLastSplit_apply,principalWindowRows]
      rfl
    · rw [euclideanLastSplit_apply]
      simp [euclideanLastSplit_apply,principalWindowRows]
      refine ⟨?_,ne_of_gt (Fin.castSucc_lt_last k)⟩
      ext j
      simp [EuclideanSpace.single,PiLp.single_apply]

/-- The same exact measurable splitting is a continuous real-linear
equivalence, so it can be used to precompose the actual smooth chart. -/
def principalEuclideanLinearSplit (m : ℕ) :
    RealCoordinates (2*(m+1)) ≃L[ℝ] ((ReducedModel m × ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (principalEuclideanSplit m).toEquiv
    map_add' := by
      intro v w
      change principalEuclideanSplit m (v+w) =
        principalEuclideanSplit m v + principalEuclideanSplit m w
      rfl
    map_smul' := by
      intro c v
      change principalEuclideanSplit m (c • v) = c • principalEuclideanSplit m v
      rfl }

theorem principalEuclideanLinearSplit_apply (m : ℕ)
    (v : RealCoordinates (2*(m+1))) :
    principalEuclideanLinearSplit m v = principalEuclideanSplit m v := rfl

theorem principalEuclideanLinearSplit_preserves_volume (m : ℕ) :
    MeasurePreserving (principalEuclideanLinearSplit m) :=
  principalEuclideanSplit_preserves_volume m

open Ch17HodgeCovector Ch17IntegratedAdjoint Ch17WedgeCombinatorics
  Ch17CoordinateWedge Ch30ReducedVolume Ch17TopFormLinearity

/-- Under the exact ordered model split, evaluation of the native Euclidean
normalized top form is evaluation on the actual double-snoc chart rows.
This equality is signed, rather than an equality only up to orientation. -/
theorem principalEuclidean_nativeCoefficient
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {m n : ℕ} (b : Basis (Fin n) ℝ P) (A : AlternatingFiber P 2)
    (D : ((ReducedModel m × ℝ) × ℝ) →L[ℝ] P) :
    nativeSignedTopCoefficient (EuclideanSpace.basisFun _ _).toBasis
      (A.compContinuousLinearMap (D.comp (principalEuclideanLinearSplit m).toContinuousLinearMap)) =
    ((↑(m+1).factorial : ℝ)⁻¹) *
      fiberWedgePower b A (m+1) (D ∘ principalWindowRows m) := by
  let c := (EuclideanSpace.basisFun (Fin (2*(m+1))) ℝ).toBasis
  change nativeSignedTopCoefficient c _ = _
  rw [nativeSignedTopCoefficient,cylinder_fiberWedgePower_pullback c b]
  congr 1
  change fiberWedgePower b A (m+1)
    ((D.comp (principalEuclideanLinearSplit m).toContinuousLinearMap) ∘ c) = _
  apply congrArg (fiberWedgePower b A (m+1))
  funext i
  have hc : c i = (EuclideanSpace.single i 1 : RealCoordinates (2*(m+1))) :=
    EuclideanSpace.basisFun_apply (Fin (2*(m+1))) ℝ i
  change D (principalEuclideanLinearSplit m (c i)) = _
  rw [hc,principalEuclideanLinearSplit_apply,principalEuclideanSplit_rows]
  rfl

section ActualTransport
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X]
  [IsManifold 𝓘(ℝ, AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [IsManifold 𝓘(ℝ, LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B]
  [IsManifold 𝓘(ℝ, ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "EL" => LevelModel m
local notation "FL" => ReducedModel m
local notation "IL" => 𝓘(ℝ,EL)
local notation "IB" => 𝓘(ℝ,FL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,FL) 𝓘(ℝ,ℝ))
local notation "IT" => (ModelWithCorners.prod 𝓘(ℝ,EL) 𝓘(ℝ,ℝ))
local notation "IQ" => (ModelWithCorners.prod IP IR)


set_option maxHeartbeats 600000 in
/-- The actual cylinder form evaluated after the ordered Euclidean split
and true principal-chart derivative has the literal reduced coefficient.
No transport of the manifold's bundled Liouville measure is assumed. -/
theorem principalEuclidean_coupling_coefficient
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FL) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    {n : ℕ} (b : Module.Basis (Fin n) ℝ (EL × ℝ))
    {U : Set B} (hU : IsOpen U) (e : OpenPartialHomeomorph Z (B × G))
    (hS : e.source = R.quotient ⁻¹' U) (hE : e.target = U ×ˢ (univ : Set G))
    (he : ContMDiffOn IP IL ∞ e.symm e.target)
    (hP : ∀ z ∈ e.source, (e z).1 = R.quotient z)
    (hA : ∀ z ∈ e.source, ∀ g : G, (e (R.action.action g z)).2 = g * (e z).2)
    (y : B) (p : PeriodOneCircleCoordinates G) (v : FL × ℝ) (x : ℝ)
    (hv : v.1 ∈ (chartAt FL y).target) (hu : (chartAt FL y).symm v.1 ∈ U) :
    let F := principalPeriodLift (m := m) e y p
    let T := principalPeriodTimeLift (m := m) e y p
    let DT : ((FL × ℝ) × ℝ) →L[ℝ] (EL × ℝ) := mfderiv IQ IT T (v,x)
    nativeSignedTopCoefficient (EuclideanSpace.basisFun _ _).toBasis
      ((couplingForm R.quotient R.reduced α (F v,x)).compContinuousLinearMap
        (DT.comp (principalEuclideanLinearSplit m).toContinuousLinearMap)) =
    ((↑m.factorial : ℝ)⁻¹) * Form.inChart (affineBaseTopForm R β x) y v.1
      (fun i => EuclideanSpace.single i 1) := by
  dsimp only
  rw [principalEuclidean_nativeCoefficient b]
  exact principalTimeLift_coupling_coefficient R α hα β hβ b hU e hS hE he hP hA y p v x hv hu

end ActualTransport

#print axioms euclideanLastSplit_preserves_volume
#print axioms euclideanLastSplit_apply
#print axioms principalEuclideanSplit_preserves_volume
#print axioms principalEuclideanSplit_rows
#print axioms principalEuclideanLinearSplit_preserves_volume
#print axioms principalEuclidean_nativeCoefficient
#print axioms principalEuclidean_coupling_coefficient
end CannasHarness.Smooth.Ch30LocalDHDensity
