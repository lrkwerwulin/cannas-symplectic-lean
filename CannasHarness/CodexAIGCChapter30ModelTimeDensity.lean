import CannasHarness.CodexAIGCChapter30CylinderOwnerGluing
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Cannas da Silva §30.3, PDF 203 / printed 195, b015–017.
Measurable time density of the actual local model carrier. The density
is the sum of owner-chart marginals, without an ambient or reduced-volume
comparison. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Module MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch30CouplingNearZero Ch17HodgeCovector Ch17IntegratedAdjoint Ch17TopFormLinearity
  Ch17TopFormChartIntegral Ch30ReducedVolume

section Tonelli
variable {A : Type*} [MeasurableSpace A] (μ : Measure A) [SFinite μ]

/-- The time marginals of measurable owner-chart coefficients are
measurable, and integrate to the sum of rectangle integrals. -/
theorem ownerRectangle_density_tonelli
    (S : ℕ → Set A) (f : ℕ → A × ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    let ρ : ℝ → ℝ≥0∞ := fun t => ∑' i, ∫⁻ x in S i, f i (x,t) ∂μ
    Measurable ρ ∧ ∀ J : Set ℝ,
      (∫⁻ t in J, ρ t ∂volume) =
        ∑' i, ∫⁻ z in S i ×ˢ J, f i z ∂(μ.prod (volume : Measure ℝ)) := by
  dsimp only
  let g (i : ℕ) (t : ℝ) := ∫⁻ x in S i, f i (x,t) ∂μ
  have hg (i : ℕ) : Measurable (g i) :=
    (hf i).lintegral_prod_left' (μ := μ.restrict (S i))
  refine ⟨Measurable.tsum hg,?_⟩
  intro J
  change (∫⁻ t in J, ∑' i, g i t ∂volume) = _
  rw [lintegral_tsum (fun i => (hg i).aemeasurable)]
  exact tsum_congr (fun i => (setLIntegral_prod_symm (f i) (hf i).aemeasurable).symm)

/-- A measure whose supported time windows satisfy the owner rectangle
formula literally equals the restricted Lebesgue measure with density. -/
theorem ownerRectangle_restrict_eq_withDensity
    (S : ℕ → Set A) (f : ℕ → A × ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (ν : Measure ℝ) (T : Set ℝ) (hT : MeasurableSet T)
    (hν : ∀ J : Set ℝ, MeasurableSet J → J ⊆ T →
      ν J = ∑' i, ∫⁻ z in S i ×ˢ J, f i z ∂(μ.prod (volume : Measure ℝ))) :
    let ρ : ℝ → ℝ≥0∞ := fun t => ∑' i, ∫⁻ x in S i, f i (x,t) ∂μ
    Measurable ρ ∧ ν.restrict T = ((volume : Measure ℝ).restrict T).withDensity ρ := by
  dsimp only
  obtain ⟨hm,hint⟩ := ownerRectangle_density_tonelli μ S f hf
  refine ⟨hm,?_⟩
  ext J hJ
  rw [Measure.restrict_apply hJ,withDensity_apply _ hJ,Measure.restrict_restrict hJ]
  exact (hν (J ∩ T) (hJ.inter hT) inter_subset_right).trans (hint (J ∩ T)).symm

end Tonelli

section ReducedCoefficient
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X] [IsManifold 𝓘(ℝ,AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z] [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B] [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "FB" => ReducedModel m

private def baseCoordinateFrame (m : ℕ) : Basis (Fin (2*m)) ℝ (ReducedModel m) :=
  (EuclideanSpace.basisFun (Fin (2*m)) ℝ).toBasis

omit [IsManifold 𝓘(ℝ,FB) ∞ B] in
private def ownerChartCoefficientLinear (b : Basis (Fin (2*m)) ℝ FB) (y : B) (x : FB) :
    SmoothForms (E := FB) (M := B) (2*m) →ₗ[ℝ] ℝ where
  toFun F := topFormCoefficient b F.1 y x
  map_add' F H := by rfl
  map_smul' t F := by rfl

/-- The actual normalized coefficient used by the V417 owner integrals. -/
def modelReducedOwnerCoefficient
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FB) (M := B) 2) (y : B) (u : FB × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |((↑m.factorial : ℝ)⁻¹) *
    Form.inChart (affineBaseTopForm R β u.2) y u.1 (fun j => EuclideanSpace.single j 1)|

omit [LieGroup 𝓘(ℝ,ℝ) ∞ G] in
/-- Joint continuity in the reduced chart and time follows from the
finite affine wedge-power expansion, not from separate continuity. -/
theorem modelReducedOwnerCoefficient_continuousOn
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FB) (M := B) 2) (y : B) :
    ContinuousOn (modelReducedOwnerCoefficient R β y) ((chartAt FB y).target ×ˢ (univ : Set ℝ)) := by
  let b := baseCoordinateFrame m
  let om : SmoothForms (E := FB) (M := B) 2 := ⟨R.reduced.form,R.reduced.isSymplectic.1⟩
  obtain ⟨a,ha⟩ := smoothTwoFormPower_affine_coefficients b om β m
  let U := (chartAt FB y).target ×ˢ (univ : Set ℝ)
  let c (i : ℕ) (u : FB × ℝ) := u.2^i * topFormCoefficient b (a i).1 y u.1
  have hc (i : ℕ) : ContinuousOn (c i) U :=
    (continuous_snd.pow i).continuousOn.mul
      ((topFormCoefficient_isSmooth b (a i).1 (a i).2 y).continuousOn.comp
        continuous_fst.continuousOn (fun _ hu => hu.1))
  have hs : ContinuousOn (fun u => ∑ i ∈ Finset.range (m+1), c i u) U :=
    continuousOn_finsetSum _ (fun i _ => hc i)
  have he (u : FB × ℝ) :
      topFormCoefficient b (affineBaseTopForm R β u.2) y u.1 =
        ∑ i ∈ Finset.range (m+1), c i u := by
    change (ownerChartCoefficientLinear b y u.1) (smoothTwoFormPower b (om - u.2 • β) m) = _
    rw [ha, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    rfl
  have hCoeff : ContinuousOn (fun u : FB × ℝ =>
      topFormCoefficient b (affineBaseTopForm R β u.2) y u.1) U :=
    hs.congr (fun u _ => he u)
  have hNorm : ContinuousOn (fun u : FB × ℝ => ((↑m.factorial : ℝ)⁻¹) *
      topFormCoefficient b (affineBaseTopForm R β u.2) y u.1) U :=
    continuousOn_const.mul hCoeff
  have hFrame : (b : Fin (2*m) → FB) = fun j => EuclideanSpace.single j 1 := by
    funext j
    simp [b,baseCoordinateFrame]
  refine (ENNReal.continuous_ofReal.comp_continuousOn hNorm.abs).congr ?_
  intro u _
  unfold modelReducedOwnerCoefficient topFormCoefficient
  rw [hFrame]
  rfl

/-- A measurable total function, equal to the actual native coefficient
throughout its coordinate support. -/
def extendedModelReducedOwnerCoefficient
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FB) (M := B) 2) (y : B) : FB × ℝ → ℝ≥0∞ := by
  classical
  exact ((chartAt FB y).target ×ˢ (univ : Set ℝ)).piecewise
    (modelReducedOwnerCoefficient R β y) (fun _ => 0)

omit [LieGroup 𝓘(ℝ,ℝ) ∞ G] in
theorem extendedModelReducedOwnerCoefficient_measurable
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FB) (M := B) 2) (y : B) :
    Measurable (extendedModelReducedOwnerCoefficient R β y) := by
  classical
  exact (modelReducedOwnerCoefficient_continuousOn R β y).measurable_piecewise
    continuous_const.continuousOn ((chartAt FB y).open_target.measurableSet.prod MeasurableSet.univ)

omit [LieGroup 𝓘(ℝ,ℝ) ∞ G] in
theorem extendedModelReducedOwnerCoefficient_eq_of_mem
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FB) (M := B) 2) (y : B) (u : FB × ℝ)
    (hu : u.1 ∈ (chartAt FB y).target) :
    extendedModelReducedOwnerCoefficient R β y u = modelReducedOwnerCoefficient R β y u := by
  classical
  exact piecewise_eq_of_mem ((chartAt FB y).target ×ˢ (univ : Set ℝ)) _ _ ⟨hu,mem_univ _⟩

end ReducedCoefficient

section Model
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X] [IsManifold 𝓘(ℝ,AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z] [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B] [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [CompactSpace B] [Nonempty B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "EL" => LevelModel m
local notation "FB" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local notation "IL" => 𝓘(ℝ,EL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,EL × ℝ)
local instance (priority := 10) timeDensityCylinderCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ
local instance timeDensityCylinderManifold : IsManifold IT ∞ (Z × ℝ) := by
  have h : IsManifold (ModelWithCorners.prod IL IR) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

set_option maxHeartbeats 1400000 in
/-- The actual model-cylinder Liouville time pushforward is literally
Lebesgue measure restricted to the open strip with a measurable density.
The density is the sum of true reduced owner-coordinate marginals.
There is no identification with an ambient measure or compact reduced volume. -/
theorem actualModelCylinder_time_map_withDensity
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FB) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    (p : PeriodOneCircleCoordinates G) (ε : ℝ) (hε : 0 < ε) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    letI := linearRechart_isManifold (M := U) L
    ∀ [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U] (W : SymplecticForm V U)
      (_hW : ∀ z : U, (show AlternatingFiber V 2 from W.form z) =
        (show AlternatingFiber (EL × ℝ) 2 from couplingForm R.quotient R.reduced α z.val).compContinuousLinearMap L.symm.toContinuousLinearMap)
      (η : LiouvilleMeasure (n := m+1) W),
      ∃ C : ℕ → PrincipalCylinderOwner R.action R.quotient,
        (⋃ i, (C i).basePatch) = univ ∧
        let ρ : ℝ → ℝ≥0∞ := fun t => ∑' i,
          ∫⁻ x in (chartAt FB (C i).center) '' (disjointed (fun k => (C k).basePatch) i),
            extendedModelReducedOwnerCoefficient R β (C i).center (x,t) ∂volume
        Measurable ρ ∧ Measure.map (cylinderTime (Z := Z) ε) η.measure =
          ((volume : Measure ℝ).restrict {t : ℝ | |t| < ε}).withDensity ρ := by
  dsimp only
  classical
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  letI := linearRechart_isManifold (M := U) L
  intro mU bU scU W hW η
  obtain ⟨C,hCover,hRect⟩ := actualCylinder_time_pushforward_disjoint_owners
    R α hα β hβ p ε hε W hW η
  refine ⟨C,hCover,?_⟩
  let T : Set ℝ := {t : ℝ | |t| < ε}
  let K := disjointed (fun k => (C k).basePatch)
  let S (i : ℕ) := (chartAt FB (C i).center) '' K i
  let f (i : ℕ) := extendedModelReducedOwnerCoefficient R β (C i).center
  let ν := Measure.map (cylinderTime (Z := Z) ε) η.measure
  have hT : MeasurableSet T := (isOpen_lt continuous_abs continuous_const).measurableSet
  have hf (i : ℕ) : Measurable (f i) := extendedModelReducedOwnerCoefficient_measurable R β (C i).center
  have hν (J : Set ℝ) (hJ : MeasurableSet J) (hJT : J ⊆ T) :
      ν J = ∑' i, ∫⁻ z in S i ×ˢ J, f i z ∂((volume : Measure FB).prod (volume : Measure ℝ)) := by
    refine (hRect J hJ hJT).trans ?_
    apply tsum_congr
    intro i
    apply setLIntegral_congr_fun
    · have hS : MeasurableSet (S i) := by
        letI : MeasurableSpace B := borel B
        letI : BorelSpace B := ⟨rfl⟩
        have hK : ∀ j, MeasurableSet (K j) :=
          MeasurableSet.disjointed (fun j => (C j).open_basePatch.measurableSet)
        exact chartImage_measurable (m := m) (C i).center (hK i)
          (fun b hb => (disjointed_subset (fun k => (C k).basePatch) i hb).2)
      exact hS.prod hJ
    · intro z hz
      obtain ⟨b,hb,he⟩ := hz.1
      have hbt : b ∈ (chartAt FB (C i).center).source :=
        (disjointed_subset (fun k => (C k).basePatch) i hb).2
      have ht : z.1 ∈ (chartAt FB (C i).center).target :=
        he ▸ (chartAt FB (C i).center).map_source hbt
      exact (extendedModelReducedOwnerCoefficient_eq_of_mem R β (C i).center z ht).symm
  obtain ⟨hm,hρ⟩ := ownerRectangle_restrict_eq_withDensity (volume : Measure FB) S f hf ν T hT hν
  have hνT : ν.restrict T = ν := by
    have ht := cylinderTime_measurable (Z := Z) ε
    ext J hJ
    change (Measure.map (cylinderTime (Z := Z) ε) η.measure).restrict T J =
      Measure.map (cylinderTime (Z := Z) ε) η.measure J
    rw [Measure.restrict_apply hJ, Measure.map_apply ht (hJ.inter hT), Measure.map_apply ht hJ]
    congr 1
    ext q
    exact ⟨fun h => h.1,fun h => ⟨h,q.property⟩⟩
  exact ⟨hm,hνT.symm.trans hρ⟩

end Model

#print axioms ownerRectangle_density_tonelli
#print axioms ownerRectangle_restrict_eq_withDensity
#print axioms modelReducedOwnerCoefficient_continuousOn
#print axioms extendedModelReducedOwnerCoefficient_measurable
#print axioms extendedModelReducedOwnerCoefficient_eq_of_mem
#print axioms actualModelCylinder_time_map_withDensity
end CannasHarness.Smooth.Ch30LocalDHDensity
