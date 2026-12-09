import CannasHarness.CodexAIGCChapter30ReducedLiouvilleVolume
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Cannas da Silva §30.3: compact oriented normalization on the fixed
affine reduced slice and the volume polynomial, not ambient transport. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function MeasureTheory TopologicalSpace Module
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch17HodgeCovector Ch17HodgeOverlap Ch17TopFormChartIntegral Ch17TopFormPartition
  Ch17CompactTopIntegral Ch17TopFormLinearity Ch17IntegratedAdjoint Ch30ReducedVolume Ch30CouplingNearZero

private def compactVolumeFrame (m : ℕ) : Basis (Fin (2*m)) ℝ (RealCoordinates (2*m)) :=
  (EuclideanSpace.basisFun _ _).toBasis

section Comparison
variable {m : ℕ} {B : Type*}
  [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*m)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ B] [MeasurableSpace B] [BorelSpace B]
local notation "F" => RealCoordinates (2*m)
local notation "b" => compactVolumeFrame m

private def integrationChartInverse (y : B) : F → B := by
  classical
  exact (chartAt F y).target.piecewise (chartAt F y).symm (fun _ => y)

omit [IsManifold 𝓘(ℝ,F) ∞ B] in
private theorem integrationChartInverse_measurable (y : B) :
    Measurable (integrationChartInverse (m := m) y) := by
  classical
  exact (chartAt F y).continuousOn_symm.measurable_piecewise continuous_const.continuousOn
    (chartAt F y).open_target.measurableSet

private theorem compactCarrier_restrict_eq_map
    (W : SymplecticForm F B) (η : LiouvilleMeasure (n := m) W)
    (A : SmoothForms (E := F) (M := B) (2*m)) (y : B)
    (hd : ∀ x ∈ (chartAt F y).target,
      ENNReal.ofReal (liouvilleDensity W y x) = ENNReal.ofReal (topFormCoefficient b A.1 y x)) :
    η.measure.restrict (chartAt F y).source =
      Measure.map (integrationChartInverse (m := m) y)
        (((volume : Measure F).restrict (chartAt F y).target).withDensity
          (fun x => ENNReal.ofReal (topFormCoefficient b A.1 y x))) := by
  classical
  let c := chartAt F y
  let g := integrationChartInverse (m := m) y
  have hg := integrationChartInverse_measurable (m := m) y
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS, Measure.map_apply hg hS, withDensity_apply _ (hg hS),
    Measure.restrict_restrict (hg hS)]
  let U := g ⁻¹' S ∩ c.target
  have hU : MeasurableSet U := (hg hS).inter c.open_target.measurableSet
  have he : c.symm '' U = S ∩ c.source := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hG : g x = c.symm x := by
        change c.target.piecewise c.symm (fun _ => y) x = c.symm x
        exact piecewise_eq_of_mem _ _ _ hx.2
      exact ⟨hG ▸ hx.1,c.map_target hx.2⟩
    · rintro ⟨hz,hzc⟩
      have ht : c z ∈ c.target := c.map_source hzc
      refine ⟨c z, ⟨?_,ht⟩,c.left_inv hzc⟩
      change c.target.piecewise c.symm (fun _ => y) (c z) ∈ S
      rw [piecewise_eq_of_mem _ _ _ ht,c.left_inv hzc]
      exact hz
  change η.measure (S ∩ c.source) =
    ∫⁻ x in U, ENNReal.ofReal (topFormCoefficient b A.1 y x) ∂volume
  rw [← he,η.local_density y U hU inter_subset_right]
  exact setLIntegral_congr_fun hU (fun x hx => hd x hx.2)

/-- The Bochner integral on a weighted chart is finite by compact support,
and conversion to the nonnegative integral preserves its value. -/
private theorem compactCarrier_weighted_chart
    (W : SymplecticForm F B) (η : LiouvilleMeasure (n := m) W)
    (A : SmoothForms (E := F) (M := B) (2*m)) (y : B)
    (hd : ∀ x ∈ (chartAt F y).target,
      ENNReal.ofReal (liouvilleDensity W y x) = ENNReal.ofReal (topFormCoefficient b A.1 y x))
    (hpos : ∀ x ∈ (chartAt F y).target, 0 ≤ topFormCoefficient b A.1 y x)
    (f : B → ℝ) (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞ f)
    (hn : ∀ z, 0 ≤ f z) (hc : IsCompact (tsupport f))
    (hs : tsupport f ⊆ (chartAt F y).source) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂η.measure) =
      ENNReal.ofReal (topFormChartIntegral volume b (weightForm f A.1) y
        (chartAt F y).target) := by
  classical
  let c := chartAt F y
  let g := integrationChartInverse (m := m) y
  let D : Measure F := volume.restrict c.target
  let a : F → ℝ := topFormCoefficient b A.1 y
  let φ : B → ℝ≥0∞ := fun z => ENNReal.ofReal (f z)
  have hφ : Measurable φ := hf.continuous.measurable.ennreal_ofReal
  have hg : Measurable g := integrationChartInverse_measurable y
  have hrest : c.source.indicator φ = φ := by
    funext z
    by_cases hz : z ∈ c.source
    · exact indicator_of_mem hz _
    · have hzero : f z = 0 := by
        by_contra hne
        exact hz (hs (subset_tsupport f hne))
      simp [indicator_of_notMem hz,φ,hzero]
  have hda : AEMeasurable (fun x => ENNReal.ofReal (a x)) D :=
    ((topFormCoefficient_isSmooth b A.1 A.2 y).continuousOn.aemeasurable
      c.open_target.measurableSet).ennreal_ofReal
  change (∫⁻ z, φ z ∂η.measure) = _
  calc
    _ = ∫⁻ z in c.source, φ z ∂η.measure := by
      rw [← lintegral_indicator c.open_source.measurableSet,hrest]
    _ = _ := by
      rw [compactCarrier_restrict_eq_map W η A y hd]
      change (∫⁻ z, φ z ∂Measure.map g (D.withDensity fun x => ENNReal.ofReal (a x))) = _
      rw [lintegral_map hφ hg]
      have hφg : AEMeasurable (fun x => φ (g x)) D := (hφ.comp hg).aemeasurable
      rw [lintegral_withDensity_eq_lintegral_mul₀ hda hφg]
      have hI := weighted_fullChart_integrable volume b A.1 A.2 y f hf hc hs
      have hN : 0 ≤ᵐ[D] topFormCoefficient b (weightForm f A.1) y := by
        filter_upwards [ae_restrict_mem c.open_target.measurableSet (μ := (volume : Measure F))] with x hx
        rw [topFormCoefficient_weight]
        exact mul_nonneg (hn _) (hpos x hx)
      rw [topFormChartIntegral,ofReal_integral_eq_lintegral_ofReal hI hN]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem c.open_target.measurableSet (μ := (volume : Measure F))] with x hx
      have hG : g x = c.symm x := by
        change c.target.piecewise c.symm (fun _ => y) x = c.symm x
        exact piecewise_eq_of_mem _ _ _ hx
      change ENNReal.ofReal (a x) * ENNReal.ofReal (f (g x)) =
        ENNReal.ofReal (topFormCoefficient b (weightForm f A.1) y x)
      rw [hG,topFormCoefficient_weight,ENNReal.ofReal_mul (hn _)]
      exact mul_comm _ _

variable [T2Space B] [CompactSpace B]

omit [MeasurableSpace B] [BorelSpace B] in
private theorem exists_nonnegativeCompactCutoffs :
    ∃ s : Finset B, ∃ P : FiniteChartCutoffs (↥s) F B, ∀ i z, 0 ≤ P.weight i z := by
  classical
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ,F) B
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  let s := hfin.toFinset
  refine ⟨s, {
    center := Subtype.val
    weight := fun i => ρ i.val
    smooth := fun i => (ρ i.val).contMDiff
    compact := fun _ => isClosed_closure.isCompact
    subordinate := fun i => hρ i.val
    total := ?_ },fun i z => ρ.nonneg i.val z⟩
  intro z
  rw [Finset.sum_coe_sort s (fun i : B => ρ i z)]
  apply ρ.sum_finsupport' z (mem_univ z)
  intro i hi
  apply hfin.mem_toFinset.mpr
  exact ⟨z,(ρ.mem_finsupport z).mp hi⟩

/-- A single oriented compact integral computes the actual carrier mass.
The nonnegative-valued equality also implies finiteness. -/
theorem compactLiouvilleMass_eq_orientedTopIntegral
    (W : SymplecticForm F B) (η : LiouvilleMeasure (n := m) W)
    (A : SmoothForms (E := F) (M := B) (2*m)) (ho : PositiveAtlas b B)
    (hpos : ∀ y x, x ∈ (chartAt F y).target → 0 ≤ topFormCoefficient b A.1 y x)
    (hd : ∀ y x, x ∈ (chartAt F y).target →
      ENNReal.ofReal (liouvilleDensity W y x) = ENNReal.ofReal (topFormCoefficient b A.1 y x)) :
    η.measure univ = ENNReal.ofReal (compactTopIntegral volume b A.1) := by
  classical
  obtain ⟨s,P,hP⟩ := exists_nonnegativeCompactCutoffs (m := m) (B := B)
  let J (i : ↥s) := topFormChartIntegral volume b (weightForm (P.weight i) A.1)
    (P.center i) (chartAt F (P.center i)).target
  have hJ (i : ↥s) : 0 ≤ J i := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (chartAt F (P.center i)).open_target.measurableSet
      (μ := (volume : Measure F))] with x hx
    rw [topFormCoefficient_weight]
    exact mul_nonneg (hP i _) (hpos _ x hx)
  have hSum (z : B) : (∑ i : ↥s, ENNReal.ofReal (P.weight i z)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hP i z),P.total z,ENNReal.ofReal_one]
  rw [compactTopIntegral_eq_partition volume b ho A.1 A.2 P]
  change η.measure univ = ENNReal.ofReal (∑ i : ↥s, J i)
  calc
    _ = ∫⁻ _, (1 : ℝ≥0∞) ∂η.measure := by rw [lintegral_const,one_mul]
    _ = ∫⁻ z, ∑ i : ↥s, ENNReal.ofReal (P.weight i z) ∂η.measure :=
      lintegral_congr (fun z => (hSum z).symm)
    _ = ∑ i : ↥s, ∫⁻ z, ENNReal.ofReal (P.weight i z) ∂η.measure :=
      lintegral_finsetSum _ (fun i _ => (P.smooth i).continuous.measurable.ennreal_ofReal)
    _ = ∑ i : ↥s, ENNReal.ofReal (J i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact compactCarrier_weighted_chart W η A (P.center i) (hd _) (hpos _)
        (P.weight i) (P.smooth i) (hP i) (P.compact i) (P.subordinate i)
    _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun i _ => hJ i)).symm

end Comparison

section Affine
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X] [IsManifold 𝓘(ℝ,AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z] [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B] [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [T2Space B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "FB" => ReducedModel m
local notation "b" => compactVolumeFrame m

/-- The actual affine slice, not a chosen unrelated top form.
The positive coordinate assumption specifies the orientation sign. -/
theorem affineReducedLiouvilleMass_eq_compactVolume
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FB) (M := B) 2) (t : ℝ)
    (W : SymplecticForm FB B) (hW : W.form = R.reduced.form - t • β.1)
    (η : LiouvilleMeasure (n := m) W) (ho : PositiveAtlas b B)
    (hs : ∀ y x, x ∈ (chartAt FB y).target →
      0 ≤ topFormCoefficient b (affineBaseTopForm R β t) y x) :
    η.measure univ = ENNReal.ofReal (affineReducedVolume volume b
      (⟨R.reduced.form,R.reduced.isSymplectic.1⟩ : SmoothForms (E := FB) (M := B) 2) β t) := by
  let om : SmoothForms (E := FB) (M := B) 2 := ⟨R.reduced.form,R.reduced.isSymplectic.1⟩
  let k : ℝ := (m.factorial : ℝ)⁻¹
  let T := smoothTwoFormPower b (om - t • β) m
  let A : SmoothForms (E := FB) (M := B) (2*m) := k • T
  have hk : 0 ≤ k := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hA (y : B) (x : FB) : topFormCoefficient b A.1 y x =
      k * topFormCoefficient b (affineBaseTopForm R β t) y x := by
    change topFormCoefficient b (weightForm (fun _ : B => k) (affineBaseTopForm R β t)) y x = _
    rw [topFormCoefficient_weight]
  have hpos (y : B) (x : FB) (hx : x ∈ (chartAt FB y).target) :
      0 ≤ topFormCoefficient b A.1 y x := by
    rw [hA]
    exact mul_nonneg hk (hs y x hx)
  have hd (y : B) (x : FB) (hx : x ∈ (chartAt FB y).target) :
      ENNReal.ofReal (liouvilleDensity W y x) = ENNReal.ofReal (topFormCoefficient b A.1 y x) := by
    have h := extendedOwnerCoefficient_eq_affineLiouvilleDensity R β t W hW y x hx
    rw [extendedModelReducedOwnerCoefficient_eq_of_mem R β y (x,t) hx] at h
    have hb : (b : Fin (2*m) → FB) = fun j => EuclideanSpace.single j 1 := by
      funext j
      simp [compactVolumeFrame]
    rw [hA]
    rw [← h]
    unfold modelReducedOwnerCoefficient
    change ENNReal.ofReal |k * Form.inChart (affineBaseTopForm R β t) y x
      (fun j => EuclideanSpace.single j 1)| = _
    rw [← hb]
    change ENNReal.ofReal |k * topFormCoefficient b (affineBaseTopForm R β t) y x| = _
    rw [abs_of_nonneg (mul_nonneg hk (hs y x hx))]
  rw [compactLiouvilleMass_eq_orientedTopIntegral W η A ho hpos hd]
  rw [← compactTopIntegralLinear_apply volume b A]
  change ENNReal.ofReal (compactTopIntegralLinear volume b (k • T)) =
    ENNReal.ofReal (k * compactTopIntegralLinear volume b T)
  rw [map_smul,smul_eq_mul]

/-- One polynomial for every compatible native carrier along the
literal affine family, with one fixed oriented atlas on the compact base. -/
theorem affineReducedLiouvilleMass_polynomial
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := FB) (M := B) 2) (ε : ℝ)
    (ho : PositiveAtlas b B)
    (hs : ∀ t : ℝ, |t| < ε → ∀ y x, x ∈ (chartAt FB y).target →
      0 ≤ topFormCoefficient b (affineBaseTopForm R β t) y x) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ m ∧ ∀ t : ℝ, |t| < ε →
      ∀ (W : SymplecticForm FB B), W.form = R.reduced.form - t • β.1 →
      ∀ η : LiouvilleMeasure (n := m) W,
        η.measure univ = ENNReal.ofReal (P.eval t) ∧ η.measure univ < (∞ : ℝ≥0∞) := by
  let om : SmoothForms (E := FB) (M := B) 2 := ⟨R.reduced.form,R.reduced.isSymplectic.1⟩
  obtain ⟨P,hP,hEval⟩ := affineReducedVolume_polynomial volume b om β
  refine ⟨P,hP,fun t ht W hW η => ?_⟩
  have h := affineReducedLiouvilleMass_eq_compactVolume R β t W hW η ho (hs t ht)
  change η.measure univ = ENNReal.ofReal (affineReducedVolume volume b om β t) at h
  rw [hEval t] at h
  exact ⟨h,by rw [h]; exact ENNReal.ofReal_lt_top⟩

end Affine

section Model
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X] [IsManifold 𝓘(ℝ,AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z] [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B] [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [T2Space B] [CompactSpace B] [Nonempty B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "EL" => LevelModel m
local notation "FB" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local notation "IL" => 𝓘(ℝ,EL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,EL × ℝ)
local instance (priority := 10) compactPolynomialCylinderCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ
local instance compactPolynomialCylinderManifold : IsManifold IT ∞ (Z × ℝ) := by
  have h : IsManifold (ModelWithCorners.prod IL IR) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

set_option maxHeartbeats 1800000 in
/-- Finite polynomial density of the actual V418 model pushforward on its strip. -/
theorem actualModelCylinder_density_polynomial
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FB) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    (p : PeriodOneCircleCoordinates G) (ε : ℝ) (hε : 0 < ε)
    (ho : PositiveAtlas (compactVolumeFrame m) B)
    (hs : ∀ t : ℝ, |t| < ε → ∀ y x, x ∈ (chartAt FB y).target →
      0 ≤ topFormCoefficient (compactVolumeFrame m) (affineBaseTopForm R β t) y x) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    letI := linearRechart_isManifold (M := U) L
    letI : MeasurableSpace B := borel B
    letI : BorelSpace B := ⟨rfl⟩
    ∀ [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U] (W : SymplecticForm V U)
      (_hW : ∀ z : U, (show AlternatingFiber V 2 from W.form z) =
        (show AlternatingFiber (EL × ℝ) 2 from couplingForm R.quotient R.reduced α z.val).compContinuousLinearMap L.symm.toContinuousLinearMap)
      (η : LiouvilleMeasure (n := m+1) W),
      ∃ P : Polynomial ℝ, P.natDegree ≤ m ∧
        ∃ C : ℕ → PrincipalCylinderOwner R.action R.quotient,
          (⋃ i, (C i).basePatch) = univ ∧
          let ρ : ℝ → ℝ≥0∞ := fun t => ∑' i,
            ∫⁻ x in (chartAt FB (C i).center) '' (disjointed (fun k => (C k).basePatch) i),
              extendedModelReducedOwnerCoefficient R β (C i).center (x,t) ∂volume
          Measurable ρ ∧
          Measure.map (cylinderTime (Z := Z) ε) η.measure =
            ((volume : Measure ℝ).restrict {t : ℝ | |t| < ε}).withDensity ρ ∧
          ∀ t : ℝ, |t| < ε → ρ t = ENNReal.ofReal (P.eval t) ∧ ρ t < (∞ : ℝ≥0∞) := by
  dsimp only
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  letI := linearRechart_isManifold (M := U) L
  letI : MeasurableSpace B := borel B
  letI : BorelSpace B := ⟨rfl⟩
  intro mU bU scU W hW η
  obtain ⟨P,hP,hVol⟩ := affineReducedLiouvilleMass_polynomial R β ε ho hs
  obtain ⟨C,hC,hm,hMap,hVolModel⟩ :=
    actualModelCylinder_density_eq_reducedLiouvilleMass R α hα β hβ p ε hε W hW η
  refine ⟨P,hP,C,hC,hm,hMap,?_⟩
  intro t ht
  obtain ⟨Wt,htForm,⟨ηt⟩,hMass⟩ := hVolModel t ht
  have h := hMass ηt
  dsimp only at h
  rw [h]
  exact hVol t ht Wt htForm ηt

end Model

#print axioms compactLiouvilleMass_eq_orientedTopIntegral
#print axioms affineReducedLiouvilleMass_eq_compactVolume
#print axioms affineReducedLiouvilleMass_polynomial
#print axioms actualModelCylinder_density_polynomial
end CannasHarness.Smooth.Ch30LocalDHDensity
