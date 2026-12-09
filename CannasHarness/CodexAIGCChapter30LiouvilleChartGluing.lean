import CannasHarness.CodexAIGCChapter30CouplingEuclideanModel
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Cannas da Silva §§30.1, 30.3. Actual local Liouville measures and countable atlas gluing. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Module MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch17HodgeCovector Ch15ChartNaturality Ch17HodgeOverlap

section Patch
variable {m : ℕ} {M : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (RealCoordinates (2*m)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ M]
local notation "V" => RealCoordinates (2*m)

private def extendChartInverse (p : M) : V → M := by
  classical
  exact (chartAt V p).target.piecewise (chartAt V p).symm (fun _ => p)

omit [IsManifold 𝓘(ℝ,V) ∞ M] in
private theorem extendChartInverse_measurable (p : M) :
    Measurable (extendChartInverse (m := m) p) := by
  classical
  exact (chartAt V p).continuousOn_symm.measurable_piecewise continuous_const.continuousOn
    (chartAt V p).open_target.measurableSet

/-- The actual reference chart density pushed into the manifold. Values
of the inverse outside the chart target are irrelevant to this measure. -/
def localLiouvilleChartMeasure (w : SymplecticForm V M) (p : M) : Measure M :=
  let c := chartAt V p
  Measure.map (extendChartInverse (m := m) p)
    (((volume : Measure V).restrict c.target).withDensity
      (fun y => ENNReal.ofReal (liouvilleDensity w p y)))

omit [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ,V) ∞ M] in
private theorem chartImage_eq_preimage_restrict (p : M) (S : Set M)
    (hCS : S ⊆ (chartAt V p).source) :
    (chartAt V p) '' S = extendChartInverse (m := m) p ⁻¹' S ∩ (chartAt V p).target := by
  classical
  let c := chartAt V p
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hy := c.map_source (hCS hx)
    refine ⟨?_,hy⟩
    change (extendChartInverse (m := m) p) (c x) ∈ S
    rw [extendChartInverse,piecewise_eq_of_mem _ _ _ hy,c.left_inv (hCS hx)]
    exact hx
  · rintro ⟨hy,ht⟩
    change (extendChartInverse (m := m) p) y ∈ S at hy
    rw [extendChartInverse,piecewise_eq_of_mem _ _ _ ht] at hy
    exact ⟨c.symm y,hy,c.right_inv ht⟩

omit [IsManifold 𝓘(ℝ,V) ∞ M] in
theorem chartImage_measurable (p : M) {S : Set M} (hS : MeasurableSet S)
    (hCS : S ⊆ (chartAt V p).source) : MeasurableSet ((chartAt V p) '' S) := by
  rw [chartImage_eq_preimage_restrict p S hCS]
  exact ((extendChartInverse_measurable p) hS).inter (chartAt V p).open_target.measurableSet

theorem localLiouvilleChartMeasure_apply (w : SymplecticForm V M) (p : M)
    (S : Set M) (hS : MeasurableSet S) (hCS : S ⊆ (chartAt V p).source) :
    localLiouvilleChartMeasure w p S =
      ∫⁻ y in (chartAt V p) '' S, ENNReal.ofReal (liouvilleDensity w p y) ∂volume := by
  let g := extendChartInverse (m := m) p
  have hg : Measurable g := extendChartInverse_measurable p
  unfold localLiouvilleChartMeasure
  rw [Measure.map_apply hg hS,withDensity_apply _ (hg hS),Measure.restrict_restrict (hg hS),
    chartImage_eq_preimage_restrict p S hCS]

omit [MeasurableSpace M] [BorelSpace M] in
private theorem literalDensityBasis (w : SymplecticForm V M) (p : M) (y : V) :
    liouvilleDensity w p y = Real.sqrt
      (nativeDensitySkew (EuclideanSpace.basisFun (Fin (2*m)) ℝ).toBasis (Form.inChart w.form p y)).det := by
  unfold liouvilleDensity nativeDensitySkew
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The actual density transforms across each true native chart transition
by the real absolute Jacobian, prior to assuming any global measure. -/
theorem nativeLiouvilleDensity_transition (w : SymplecticForm V M) (p q : M) (y : V)
    (hy : y ∈ (chartTransition (E := V) p q).source) :
    liouvilleDensity w p y =
      |LinearMap.det (fderiv ℝ (chartTransition (E := V) p q) y).toLinearMap| *
        liouvilleDensity w q (chartTransition (E := V) p q y) := by
  rw [literalDensityBasis,literalDensityBasis,realForm_inChart_overlap w.form p q y hy,
    nativeDensitySqrt_det_pullback,← chartOverlapEquiv_deriv p q y hy,LinearMap.det_toMatrix]

/-- Real change of variables proves the two patch measures agree on every
measurable subset of an actual native chart overlap. -/
theorem localLiouvilleChartMeasure_overlap (w : SymplecticForm V M) (p q : M)
    (S : Set M) (hS : MeasurableSet S)
    (hp : S ⊆ (chartAt V p).source) (hq : S ⊆ (chartAt V q).source) :
    localLiouvilleChartMeasure w p S = localLiouvilleChartMeasure w q S := by
  let c := chartAt V p
  let d := chartAt V q
  let T := chartTransition (E := V) p q
  let U := c '' S
  have hU : MeasurableSet U := chartImage_measurable p hS hp
  have hUT : U ⊆ T.source := by
    rintro _ ⟨z,hz,rfl⟩
    change c z ∈ c.target ∧ c.symm (c z) ∈ d.source
    exact ⟨c.map_source (hp hz),by rw [c.left_inv (hp hz)]; exact hq hz⟩
  have hder (y : V) (hy : y ∈ U) :
      HasFDerivWithinAt T (fderiv ℝ T y) U y :=
    ((chartTransition_contDiffAt p q y (hUT hy)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hImage : T '' U = d '' S := by
    ext q'
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,congrArg d (c.left_inv (hp hz)).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨c z,⟨z,hz,rfl⟩,congrArg d (c.left_inv (hp hz))⟩
  rw [localLiouvilleChartMeasure_apply w p S hS hp,localLiouvilleChartMeasure_apply w q S hS hq]
  change (∫⁻ y in U, ENNReal.ofReal (liouvilleDensity w p y) ∂volume) =
    ∫⁻ y in d '' S, ENNReal.ofReal (liouvilleDensity w q y) ∂volume
  rw [← hImage,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hder (T.injOn.mono hUT)]
  apply setLIntegral_congr_fun hU
  intro y hy
  change ENNReal.ofReal (liouvilleDensity w p y) =
    ENNReal.ofReal |LinearMap.det (fderiv ℝ T y).toLinearMap| * ENNReal.ofReal (liouvilleDensity w q (T y))
  rw [nativeLiouvilleDensity_transition w p q y (hUT hy),ENNReal.ofReal_mul (abs_nonneg _)]

/-- Patch compatibility and a true countable chart cover produce a
bundled Liouville measure. The union is made disjoint, not normalized
by an assumed partition of unity. -/
theorem liouvilleMeasure_of_countable_native_cover (w : SymplecticForm V M)
    (p : ℕ → M) (hcover : (⋃ j, (chartAt V (p j)).source) = univ) :
    Nonempty (LiouvilleMeasure (n := m) w) := by
  classical
  let U : ℕ → Set M := fun j => (chartAt V (p j)).source
  let D := disjointed U
  let μ : Measure M := Measure.sum (fun j => (localLiouvilleChartMeasure w (p j)).restrict (D j))
  have hU (j : ℕ) : MeasurableSet (U j) := (chartAt V (p j)).open_source.measurableSet
  have hD : ∀ j, MeasurableSet (D j) := MeasurableSet.disjointed hU
  have hUnion : (⋃ j, D j) = univ := iUnion_disjointed.trans hcover
  have hAgree (q : M) (S : Set M) (hS : MeasurableSet S)
      (hSq : S ⊆ (chartAt V q).source) :
      μ S = localLiouvilleChartMeasure w q S := by
    unfold μ
    rw [Measure.sum_apply _ hS]
    have hParts : (⋃ j, S ∩ D j) = S := by rw [← inter_iUnion,hUnion,inter_univ]
    have hsum : localLiouvilleChartMeasure w q S =
        ∑' j, localLiouvilleChartMeasure w q (S ∩ D j) :=
      (congrArg (localLiouvilleChartMeasure w q) hParts.symm).trans
        (measure_iUnion (pairwise_disjoint_mono (disjoint_disjointed U)
          (fun j => inter_subset_right)) (fun j => hS.inter (hD j)))
    rw [hsum]
    apply tsum_congr
    intro j
    rw [Measure.restrict_apply hS]
    exact localLiouvilleChartMeasure_overlap w (p j) q _ (hS.inter (hD j))
      (inter_subset_right.trans (disjointed_le U j)) (inter_subset_left.trans hSq)
  refine ⟨⟨μ,fun q T hT ht => ?_⟩⟩
  let c := chartAt V q
  let S := c.symm '' T
  have hSq : S ⊆ c.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact c.map_target (ht hy)
  have hImage : c '' S = T := by
    ext y
    constructor
    · rintro ⟨_,⟨t,hT',rfl⟩,rfl⟩
      simpa only [c.right_inv (ht hT')] using hT'
    · intro hy
      exact ⟨c.symm y,⟨y,hy,rfl⟩,c.right_inv (ht hy)⟩
  have hS : MeasurableSet S := by
    let f : M → V := c.source.piecewise c (fun _ => 0)
    have hf : Measurable f := c.continuousOn.measurable_piecewise
      continuous_const.continuousOn c.open_source.measurableSet
    have he : S = f ⁻¹' T ∩ c.source := by
      ext y
      constructor
      · rintro ⟨t,ht',rfl⟩
        have hy := c.map_target (ht ht')
        refine ⟨?_,hy⟩
        change f (c.symm t) ∈ T
        rw [show f (c.symm t) = c (c.symm t) from piecewise_eq_of_mem _ _ _ hy,
          c.right_inv (ht ht')]
        exact ht'
      · rintro ⟨hy,hsrc⟩
        change f y ∈ T at hy
        rw [show f y = c y from piecewise_eq_of_mem _ _ _ hsrc] at hy
        exact ⟨c y,hy,c.left_inv hsrc⟩
    rw [he]
    exact (hf hT).inter c.open_source.measurableSet
  rw [hAgree q S hS hSq,localLiouvilleChartMeasure_apply w q S hS hSq,hImage]
  
/-- Actual existence of the textbook carrier for a second-countable
Euclidean-model symplectic manifold. No prior carrier is a premise. -/
theorem liouvilleMeasure_exists_secondCountable [SecondCountableTopology M]
    (w : SymplecticForm V M) : Nonempty (LiouvilleMeasure (n := m) w) := by
  cases isEmpty_or_nonempty M with
  | inl h =>
      letI := h
      exact ⟨⟨0,fun p => isEmptyElim p⟩⟩
  | inr h =>
      letI := h
      let c : M → Set M := fun q => (chartAt V q).source
      have hc : (univ : Set M) ⊆ ⋃ q, c q :=
        fun q _ => mem_iUnion.mpr ⟨q,mem_chart_source V q⟩
      obtain ⟨p,hp⟩ := isLindelof_univ.indexed_countable_subcover c
        (fun q => (chartAt V q).open_source) hc
      exact liouvilleMeasure_of_countable_native_cover w p (eq_univ_of_univ_subset hp)

end Patch
section ActualCylinder
open Ch30CouplingNearZero
variable {m : ℕ} {Z B G : Type*}
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z] [CompactSpace Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B]
  [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
local notation "EL" => LevelModel m
local notation "FL" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local instance (priority := 10) carrierNativeCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ
local instance carrierNativeManifold : IsManifold 𝓘(ℝ,EL × ℝ) ∞ (Z × ℝ) := by
  have h : IsManifold (𝓘(ℝ,EL).prod 𝓘(ℝ,ℝ)) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- The actual Euclidean recharted moment cylinder has a compatible native
Liouville measure. There is no extra second-countability hypothesis: compact
Z is sigma-compact and its native Euclidean atlas gives second countability. -/
theorem couplingForm_euclideanOpenStrip_liouville
    (ψ : SmoothAction ℝ G EL Z) (π : Z → B) (P : IsPrincipalBundle (F := FL) ψ π)
    (w : SymplecticForm FL B) (α : Form EL Z 1) (hα : IsNormalizedCircleConnection ψ α) :
    ∃ ε : ℝ, 0 < ε ∧
      let U := momentOpenStrip Z ε
      let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
      letI := linearRechart (M := U) L
      letI := linearRechart_isManifold (M := U) L
      letI : MeasurableSpace U := borel U
      letI : BorelSpace U := ⟨rfl⟩
      ∃ W : SymplecticForm V U,
        (∀ z : U, (show AlternatingFiber V 2 from W.form z) =
          (show AlternatingFiber (EL × ℝ) 2 from couplingForm π w α z.val).compContinuousLinearMap
            L.symm.toContinuousLinearMap) ∧ Nonempty (LiouvilleMeasure (n := m+1) W) := by
  obtain ⟨ε,hε,W,hW⟩ := couplingForm_euclideanOpenStrip ψ π P w α hα
  letI : SecondCountableTopology Z := ChartedSpace.secondCountable_of_sigmaCompact EL Z
  refine ⟨ε,hε,W,hW,?_⟩
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := momentOpenStrip Z ε) L
  letI := linearRechart_isManifold (M := momentOpenStrip Z ε) L
  letI : MeasurableSpace (momentOpenStrip Z ε) := borel _
  letI : BorelSpace (momentOpenStrip Z ε) := ⟨rfl⟩
  exact liouvilleMeasure_exists_secondCountable W

end ActualCylinder

#print axioms chartImage_measurable
#print axioms localLiouvilleChartMeasure_apply
#print axioms nativeLiouvilleDensity_transition
#print axioms localLiouvilleChartMeasure_overlap
#print axioms liouvilleMeasure_of_countable_native_cover
#print axioms liouvilleMeasure_exists_secondCountable
#print axioms couplingForm_euclideanOpenStrip_liouville
end CannasHarness.Smooth.Ch30LocalDHDensity
