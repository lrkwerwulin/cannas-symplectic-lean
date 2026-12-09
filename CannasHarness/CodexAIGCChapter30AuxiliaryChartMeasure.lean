import CannasHarness.CodexAIGCChapter30PrincipalTurnMeasure

/-! Cannas da Silva §30.3, PDF203 / printed195, b015–017.
Disjoint measurable reassembly on the actual auxiliary product chart. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Module TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch17HodgeCovector Ch30CouplingNearZero

section Auxiliary
variable {m : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (RealCoordinates (2*m)) M] [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ M]
local notation "V" => RealCoordinates (2*m)
local notation "IV" => 𝓘(ℝ,V)

omit [ChartedSpace V M] [IsManifold IV ∞ M] in
private theorem auxiliaryChart_image_measurable (e : OpenPartialHomeomorph V M) {A : Set V}
    (hA : MeasurableSet A) (hAE : A ⊆ e.source) : MeasurableSet (e '' A) := by
  classical
  let f : M → V := e.target.piecewise e.symm (fun _ => 0)
  have hf : Measurable f := e.continuousOn_symm.measurable_piecewise
    continuous_const.continuousOn e.open_target.measurableSet
  have hEq : e '' A = f ⁻¹' A ∩ e.target := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have ht := e.map_source (hAE hx)
      refine ⟨?_,ht⟩
      change f (e x) ∈ A
      simpa [f,Set.piecewise_eq_of_mem e.target _ _ ht,e.left_inv (hAE hx)] using hx
    · intro h
      have ht := h.2
      refine ⟨e.symm z,?_,e.right_inv ht⟩
      have hm : f z ∈ A := h.1
      simpa [f,Set.piecewise_eq_of_mem e.target _ _ ht] using hm
  rw [hEq]
  exact (hf hA).inter e.open_target.measurableSet

set_option maxHeartbeats 600000 in
/-- The actual Liouville measure is the chart-density integral on any
measurable subset of a smooth auxiliary chart source. The measure identity
is assembled from an actual countable cover, not assumed across overlaps. -/
theorem liouvilleMeasure_auxiliaryChart_full [SecondCountableTopology M]
    (W : SymplecticForm V M) (η : LiouvilleMeasure (n := m) W)
    (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source) (he' : ContMDiffOn IV IV ∞ e.symm e.target)
    (A : Set V) (hA : MeasurableSet A) (hAE : A ⊆ e.source) :
    η.measure (e '' A) = ∫⁻ z in A, ENNReal.ofReal
      |nativeSignedTopCoefficient (EuclideanSpace.basisFun (Fin (2*m)) ℝ).toBasis
        (Form.pullback e W.form z)| ∂volume := by
  classical
  by_cases hne : Nonempty M
  · letI := hne
    let cs : M → Set M := fun q => (chartAt V q).source
    have hcov : (univ : Set M) ⊆ ⋃ q, cs q :=
      fun q _ => mem_iUnion.mpr ⟨q,mem_chart_source V q⟩
    obtain ⟨p,hp⟩ := isLindelof_univ.indexed_countable_subcover cs
      (fun q => (chartAt V q).open_source) hcov
    let U : ℕ → Set V := fun j => e.source ∩ e ⁻¹' cs (p j)
    let D := disjointed U
    let P : ℕ → Set V := fun j => A ∩ D j
    have hU (j : ℕ) : MeasurableSet (U j) :=
      (e.isOpen_inter_preimage (chartAt V (p j)).open_source).measurableSet
    have hD := MeasurableSet.disjointed hU
    have hUs : (⋃ j, U j) = e.source := by
      ext z
      constructor
      · intro hz
        obtain ⟨j,hj⟩ := mem_iUnion.mp hz
        exact hj.1
      · intro hz
        obtain ⟨j,hj⟩ := mem_iUnion.mp (hp (mem_univ (e z)))
        exact mem_iUnion.mpr ⟨j,hz,hj⟩
    have hUnion : (⋃ j, P j) = A := by
      change ⋃ j, A ∩ D j = A
      rw [← inter_iUnion,iUnion_disjointed,hUs]
      exact inter_eq_left.mpr hAE
    have hPA (j : ℕ) : MeasurableSet (P j) := hA.inter (hD j)
    have hPU (j : ℕ) : P j ⊆ U j := inter_subset_right.trans (disjointed_subset U j)
    have hPE (j : ℕ) : P j ⊆ e.source := (hPU j).trans inter_subset_left
    have hPDisj : Pairwise (Disjoint on P) :=
      pairwise_disjoint_mono (disjoint_disjointed U) (fun j => inter_subset_right)
    have hIDisj : Pairwise (Disjoint on fun j => e '' P j) := by
      intro i j hij
      change Disjoint (e '' P i) (e '' P j)
      rw [Set.disjoint_left]
      rintro y ⟨u,hu,rfl⟩ ⟨v,hv,heq⟩
      have hh := e.injOn (hPE j hv) (hPE i hu) heq
      exact (Set.disjoint_left.mp (hPDisj hij) hu) (hh ▸ hv)
    calc
      η.measure (e '' A) = η.measure (⋃ j, e '' P j) := by rw [← image_iUnion,hUnion]
      _ = ∑' j, η.measure (e '' P j) := measure_iUnion hIDisj
        (fun j => auxiliaryChart_image_measurable e (hPA j) (hPE j))
      _ = ∑' j, ∫⁻ z in P j, ENNReal.ofReal
          |nativeSignedTopCoefficient (EuclideanSpace.basisFun (Fin (2*m)) ℝ).toBasis
             (Form.pullback e W.form z)| ∂volume :=
        tsum_congr (fun j => liouvilleMeasure_additionalChart_abs_normalized W η (p j) e he he'
          (P j) (hPA j) (hPU j))
      _ = _ := by rw [← lintegral_iUnion hPA hPDisj,hUnion]
  · have hE : e.source = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun z _ => hne ⟨e z⟩
    have hEmpty : A = ∅ := subset_empty_iff.mp (hAE.trans_eq hE)
    simp [hEmpty]


variable [SecondCountableTopology M]

/-- Tonelli on any supported window of the auxiliary chart, not requiring
containment in a single native comparison chart. -/
theorem liouvilleMeasure_productWindow_full
    (W : SymplecticForm V M) (η : LiouvilleMeasure (n := m) W)
    (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source) (he' : ContMDiffOn IV IV ∞ e.symm e.target)
    {A : Type*} [MeasurableSpace A] (ν : Measure A) [SFinite ν]
    (q : V ≃ᵐ A × ℝ) (hq : MeasurePreserving q volume (ν.prod volume))
    (S : Set A) (hs : MeasurableSet S) (J : Set ℝ) (hj : MeasurableSet J)
    (hwin : q ⁻¹' (S ×ˢ J) ⊆ e.source)
    (f : A → ℝ≥0∞) (hf : Measurable f)
    (hcoeff : ∀ v ∈ q ⁻¹' (S ×ˢ J), ENNReal.ofReal
      |nativeSignedTopCoefficient (EuclideanSpace.basisFun (Fin (2*m)) ℝ).toBasis
        (Form.pullback e W.form v)| = f (q v).1) :
    η.measure (e '' (q ⁻¹' (S ×ˢ J))) =
      (∫⁻ x in S, f x ∂ν) * volume J := by
  have hT := hs.prod hj
  have hU := q.measurable hT
  rw [liouvilleMeasure_auxiliaryChart_full W η e he he' _ hU hwin]
  calc
    _ = ∫⁻ v in q ⁻¹' (S ×ˢ J), f (q v).1 ∂volume := setLIntegral_congr_fun hU hcoeff
    _ = ∫⁻ z in S ×ˢ J, f z.1 ∂ν.prod volume := by
      rw [← lintegral_indicator hU,← lintegral_indicator hT,
        hq.lintegral_map_equiv ((S ×ˢ J).indicator (fun z => f z.1)) q]
      congr 1
    _ = _ := periodWindow_lintegral ν f hf S J

/-- A supported angular cut in a genuine auxiliary chart has zero
actual Liouville mass, with no completely containing native chart. -/
theorem liouvilleMeasure_angularCut_full
    (W : SymplecticForm V M) (η : LiouvilleMeasure (n := m) W)
    (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source) (he' : ContMDiffOn IV IV ∞ e.symm e.target)
    {A : Type*} [MeasurableSpace A] (ν : Measure A) [SFinite ν]
    (q : V ≃ᵐ A × ℝ) (hq : MeasurePreserving q volume (ν.prod volume))
    (S : Set A) (hs : MeasurableSet S) (a : ℝ)
    (hcut : q ⁻¹' (S ×ˢ {a}) ⊆ e.source) :
    η.measure (e '' (q ⁻¹' (S ×ˢ {a}))) = 0 := by
  have hT := hs.prod (measurableSet_singleton a)
  have hU := q.measurable hT
  have hz : volume (q ⁻¹' (S ×ˢ {a})) = 0 := by
    rw [← Measure.map_apply q.measurable hT,hq.map_eq,Measure.prod_prod]
    simp
  rw [liouvilleMeasure_auxiliaryChart_full W η e he he' _ hU hcut,
    Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure]

end Auxiliary

section Actual
open Ch30CouplingNearZero Ch17HodgeCovector Ch17IntegratedAdjoint Ch17CoordinateWedge Ch30ReducedVolume Ch17TopFormLinearity
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X] [IsManifold 𝓘(ℝ,AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z] [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B] [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "EL" => LevelModel m
local notation "FB" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,FB)
local notation "IT" => 𝓘(ℝ,EL × ℝ)
local notation "IP" => (ModelWithCorners.prod IB IR)
local notation "IQ" => (ModelWithCorners.prod IP IR)
local instance (priority := 10) fullTurnCylinderCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ
local instance fullTurnCylinderManifold : IsManifold IT ∞ (Z × ℝ) := by
  have h : IsManifold (ModelWithCorners.prod IL IR) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

open Ch23ProperSlice

private theorem auxiliary_absCoefficient_continuousOn_full
    {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold IV ∞ M]
    (W : SymplecticForm V M) (e : OpenPartialHomeomorph V M)
    (he : ContMDiffOn IV IV ∞ e e.source) (he' : ContMDiffOn IV IV ∞ e.symm e.target) :
    ContinuousOn (fun z => |nativeSignedTopCoefficient (EuclideanSpace.basisFun (Fin (2*(m+1))) ℝ).toBasis
      (Form.pullback e W.form z)|) e.source := by
  let c := (EuclideanSpace.basisFun (Fin (2*(m+1))) ℝ).toBasis
  have h := (form₂_pullback_smoothOn e e.open_source he W.form W.isSymplectic.1 (0:V)).continuousOn
  simp only [Form.inChart,chartAt_self_eq,OpenPartialHomeomorph.refl_symm] at h
  have h0 : ContinuousOn (fun z => (show AlternatingFiber V 2 from Form.pullback e W.form z)) e.source := by
    have hh : (fun z => (show AlternatingFiber V 2 from Form.pullback e W.form z)) =
        Form.pullback (E := V) (id : V → V) (Form.pullback (E := V) e W.form) := by
      funext z
      unfold Form.pullback
      rw [mfderiv_id]
      rfl
    rw [hh]
    simpa using h
  have hK : ContinuousOn (fun z => nativeDensitySkew c (Form.pullback e W.form z)) e.source := by
    intro z hz
    exact continuousWithinAt_pi.mpr (fun i => continuousWithinAt_pi.mpr (fun j =>
      (ContinuousAlternatingMap.apply ℝ V ℝ ![c i,c j]).continuous.continuousAt.comp_continuousWithinAt (h0 z hz)))
  have hd := Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hK)
  exact hd.congr fun z hz => (actualAdditionalChartDensity_eq_abs_normalized W e ⟨he.mdifferentiableOn (by simp),he'.mdifferentiableOn (by simp)⟩ z hz).symm


set_option maxHeartbeats 1400000 in
/-- The actual period-one turn has unit angular factor. Measure comparison
works on the entire supported auxiliary chart; measurability of the reduced
coefficient is proved, not assumed. -/
theorem actualPrincipalStrip_turn_measure_full
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FB) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    {D : Set B} (hD : IsOpen D) (e₀ : OpenPartialHomeomorph Z (B × G))
    (hS : e₀.source = R.quotient ⁻¹' D) (hE : e₀.target = D ×ˢ (univ : Set G))
    (he₀ : ContMDiffOn IL IP ∞ e₀ e₀.source)
    (he₀' : ContMDiffOn IP IL ∞ e₀.symm e₀.target)
    (hP : ∀ z ∈ e₀.source, (e₀ z).1 = R.quotient z)
    (hact : ∀ z ∈ e₀.source, ∀ g : G, (e₀ (R.action.action g z)).2 = g * (e₀ z).2)
    (y : B) (hy : y ∈ D) (p : PeriodOneCircleCoordinates G) (ε : ℝ) (hε : 0 < ε) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    letI := linearRechart_isManifold (M := U) L
    ∀ [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U] (W : SymplecticForm V U)
      (_hW : ∀ z : U, (show AlternatingFiber V 2 from W.form z) =
        (show AlternatingFiber (EL × ℝ) 2 from couplingForm R.quotient R.reduced α z.val).compContinuousLinearMap L.symm.toContinuousLinearMap)
      (η : LiouvilleMeasure (n := m+1) W),
      ∃ e : OpenPartialHomeomorph V U,
        e.source = (principalEuclideanLinearSplit m) ⁻¹'
          ((((chartAt FB y).target ∩ (chartAt FB y).symm ⁻¹' D) ×ˢ Ioo (0:ℝ) 1) ×ˢ
            {x : ℝ | |x| < ε}) ∧
        EqOn ((Subtype.val : U → Z × ℝ) ∘ e)
          (principalPeriodTimeLift (m := m) e₀ y p ∘ principalEuclideanLinearSplit m) e.source ∧
        ∀ (A : Set (FB × ℝ)), MeasurableSet A →
          (principalAngleLastSplit m) ⁻¹' (A ×ˢ Ioo (0:ℝ) 1) ⊆
            e.source →
          η.measure (e '' ((principalAngleLastSplit m) ⁻¹' (A ×ˢ Ioo (0:ℝ) 1))) =
            ∫⁻ u in A, ENNReal.ofReal |((↑m.factorial : ℝ)⁻¹) *
              Form.inChart (affineBaseTopForm R β u.2) y u.1 (fun i => EuclideanSpace.single i 1)| ∂volume := by
  dsimp only
  classical
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  letI := linearRechart_isManifold (M := U) L
  intro _ _ _ W hW η
  have hJ : Ioo (0:ℝ) 1 ∈ ({Ioo (0:ℝ) 1,Ioo (-1/2:ℝ) (1/2)} : Set (Set ℝ)) := by simp
  obtain ⟨e,hs,hpoint,he,he'⟩ :=
    actualPrincipalStrip_turn_and_cut ε hε y p D hy e₀ hE he₀ he₀' _ hJ
  refine ⟨e,hs,hpoint,?_⟩
  intro A hA hwin
  let J := Ioo (0:ℝ) 1
  let K := (principalAngleLastSplit m) ⁻¹' (A ×ˢ J)
  let c := (EuclideanSpace.basisFun (Fin (2*(m+1))) ℝ).toBasis
  let g : FB × ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal |((↑m.factorial : ℝ)⁻¹) *
    Form.inChart (affineBaseTopForm R β u.2) y u.1 (fun i => EuclideanSpace.single i 1)|
  have hc (z : V) (hz : z ∈ K) :
      ENNReal.ofReal |nativeSignedTopCoefficient c (Form.pullback e W.form z)| =
        g ((principalAngleLastSplit m z).1) := by
    have hsrc := hwin hz
    have hbase := hsrc
    rw [hs] at hbase
    rw [principalAngleLastSplit_pair]
    unfold g c
    rw [actualPrincipalStrip_coefficient R α hα β hβ hD e₀ hS hE he₀' hP hact y p ε
      W hW e he hpoint z hsrc hbase.1.1.1 hbase.1.1.2]
  let s : FB × ℝ → V := fun u => (principalEuclideanLinearSplit m).symm ((u.1,1/2),u.2)
  have hs' (u : FB × ℝ) : principalAngleLastSplit m (s u) = (u,1/2) := by
    change angleLastReorder (principalEuclideanLinearSplit m (s u)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hts : MapsTo s A K := by
    intro u hu
    change principalAngleLastSplit m (s u) ∈ A ×ˢ J
    rw [hs']
    exact ⟨hu, by dsimp [J]; constructor <;> norm_num⟩
  have hn : Continuous s := (principalEuclideanLinearSplit m).symm.continuous.comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  let d : FB × ℝ → ℝ≥0∞ := fun u =>
    ENNReal.ofReal |nativeSignedTopCoefficient c (Form.pullback e W.form (s u))|
  have hd : ContinuousOn d A := ENNReal.continuous_ofReal.comp_continuousOn
    ((auxiliary_absCoefficient_continuousOn_full W e he he').comp hn.continuousOn
      fun u hu => hwin (hts hu))
  have heq : EqOn d g A := by
    intro u hu
    simpa [d,hs'] using hc (s u) (hts hu)
  let f := A.piecewise g (fun _ => (0 : ℝ≥0∞))
  have hf : Measurable f := (hd.congr (fun u hu => (heq hu).symm)).measurable_piecewise
    continuous_const.continuousOn hA
  have hcoef (z : V) (hz : z ∈ K) :
      ENNReal.ofReal |nativeSignedTopCoefficient c (Form.pullback e W.form z)| =
        f ((principalAngleLastSplit m z).1) := by
    exact (hc z hz).trans (Set.piecewise_eq_of_mem A g _ hz.1).symm
  have H := liouvilleMeasure_productWindow_full W η e he he' volume (principalAngleLastSplit m)
    (principalAngleLastSplit_preserves_volume m) A hA J
    measurableSet_Ioo hwin f hf hcoef
  have hvol : volume J = 1 := by rw [Real.volume_Ioo]; norm_num
  rw [hvol,mul_one] at H
  refine H.trans (setLIntegral_congr_fun hA ?_)
  intro u hu
  exact Set.piecewise_eq_of_mem A g _ hu

omit [IsManifold IL ∞ Z] in
theorem actualPrincipalStrip_cut_null_full
    (ε : ℝ) (hε : 0 < ε) (y : B) (p : PeriodOneCircleCoordinates G)
    (D : Set B) (hy : y ∈ D) (e₀ : OpenPartialHomeomorph Z (B × G))
    (ht : e₀.target = D ×ˢ (univ : Set G))
    (he : ContMDiffOn IL (ModelWithCorners.prod IB IR) ∞ e₀ e₀.source)
    (he' : ContMDiffOn (ModelWithCorners.prod IB IR) IL ∞ e₀.symm e₀.target) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    ∃ e : OpenPartialHomeomorph V U,
      EqOn ((Subtype.val : U → Z × ℝ) ∘ e)
        (principalPeriodTimeLift (m := m) e₀ y p ∘ principalEuclideanLinearSplit m) e.source ∧
      ∀ (_im : IsManifold IV ∞ U) (_mm : MeasurableSpace U),
      letI := _im
      letI := _mm
      ∀ [BorelSpace U] [SecondCountableTopology U]
        (W : SymplecticForm V U) (η : LiouvilleMeasure (n := m+1) W)
        (A : Set (FB × ℝ)) (_hA : MeasurableSet A)
        (_hwin : A ⊆ ((chartAt FB y).target ∩ (chartAt FB y).symm ⁻¹' D) ×ˢ {t : ℝ | |t| < ε}),
        η.measure (e '' ((principalAngleLastSplit m) ⁻¹' (A ×ˢ ({0} : Set ℝ)))) = 0 := by
  dsimp only
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  obtain ⟨e,hs,hpt,hf,hi⟩ := actualPrincipalStrip_turn_and_cut ε hε y p D hy e₀ ht he he'
    (Ioo (-1/2:ℝ) (1/2)) (by simp)
  refine ⟨e,hpt,?_⟩
  intro im mm _ _ W η A hA hwin
  letI := im
  letI := mm
  apply liouvilleMeasure_angularCut_full W η e hf hi volume (principalAngleLastSplit m)
    (principalAngleLastSplit_preserves_volume m) A hA 0
  intro v hv
  rw [hs]
  let a := principalEuclideanLinearSplit m v
  have hAwin : (a.1.1,a.2) ∈ A ∧ a.1.2 ∈ ({0} : Set ℝ) := hv
  have hD : (a.1.1,a.2) ∈ ((chartAt FB y).target ∩ (chartAt FB y).symm ⁻¹' D) ×ˢ {t : ℝ | |t| < ε} :=
    hwin hAwin.1
  have ha : a.1.2 = 0 := hAwin.2
  exact ⟨⟨hD.1,by rw [ha]; constructor <;> norm_num⟩,hD.2⟩

end Actual

#print axioms actualPrincipalStrip_turn_measure_full
#print axioms actualPrincipalStrip_cut_null_full
#print axioms liouvilleMeasure_auxiliaryChart_full
#print axioms liouvilleMeasure_productWindow_full
#print axioms liouvilleMeasure_angularCut_full
end CannasHarness.Smooth.Ch30LocalDHDensity
