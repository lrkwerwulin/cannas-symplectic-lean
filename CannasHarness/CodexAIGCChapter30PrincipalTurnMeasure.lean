import CannasHarness.CodexAIGCChapter30ActualPrincipalStripChart

/-! Cannas da Silva §30.3, PDF203 / printed195, b015–017. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Module TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch30LocalDHDensity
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
local instance (priority := 10) turnCylinderCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ
local instance turnCylinderManifold : IsManifold IT ∞ (Z × ℝ) := by
  have h : IsManifold (ModelWithCorners.prod IL IR) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

set_option maxHeartbeats 1000000 in
theorem actualPrincipalStrip_coefficient
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FB) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    {D : Set B} (hD : IsOpen D) (e₀ : OpenPartialHomeomorph Z (B × G))
    (hS : e₀.source = R.quotient ⁻¹' D) (hE : e₀.target = D ×ˢ (univ : Set G))
    (he₀' : ContMDiffOn IP IL ∞ e₀.symm e₀.target)
    (hP : ∀ z ∈ e₀.source, (e₀ z).1 = R.quotient z)
    (hact : ∀ z ∈ e₀.source, ∀ g : G, (e₀ (R.action.action g z)).2 = g * (e₀ z).2)
    (y : B) (p : PeriodOneCircleCoordinates G) (ε : ℝ) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    letI := linearRechart_isManifold (M := U) L
    ∀ (W : SymplecticForm V U)
      (_hW : ∀ z : U, (show AlternatingFiber V 2 from W.form z) =
        (show AlternatingFiber (EL × ℝ) 2 from couplingForm R.quotient R.reduced α z.val).compContinuousLinearMap L.symm.toContinuousLinearMap)
      (e : OpenPartialHomeomorph V U) (_he : ContMDiffOn IV IV ∞ e e.source)
      (_hpoint : EqOn ((Subtype.val : U → Z × ℝ) ∘ e)
        (principalPeriodTimeLift (m := m) e₀ y p ∘ principalEuclideanLinearSplit m) e.source)
      (z : V) (_hz : z ∈ e.source)
      (_hv : (principalEuclideanLinearSplit m z).1.1 ∈ (chartAt FB y).target)
      (_hu : (chartAt FB y).symm (principalEuclideanLinearSplit m z).1.1 ∈ D),
      nativeSignedTopCoefficient (EuclideanSpace.basisFun (Fin (2*(m+1))) ℝ).toBasis (Form.pullback e W.form z) =
        ((↑m.factorial : ℝ)⁻¹) *
          Form.inChart (affineBaseTopForm R β (principalEuclideanLinearSplit m z).2)
            y (principalEuclideanLinearSplit m z).1.1 (fun i => EuclideanSpace.single i 1) := by
  dsimp only
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  letI := linearRechart_isManifold (M := U) L
  intro W hW e he hpoint z hz hv hu
  let S := principalEuclideanLinearSplit m
  let T := principalPeriodTimeLift (m := m) e₀ y p
  have hF := (principalLift_derivative_columns R.action R.quotient R.principal hD
    e₀ hS hE he₀' hP hact y p (S z).1 hv hu).1
  have hT : MDifferentiableAt IQ IT T (S z) := by
    rw [← modelWithCornersSelf_prod]
    exact hF.prodMap (mdifferentiableAt_id (I := IR))
  have ht := rechartedStrip_auxiliary_pullback_exact (m := m) ε
    (couplingForm R.quotient R.reduced α) W hW e he T z hz hpoint hT
  let b := (EuclideanSpace.basisFun (Fin (2*(m+1))) ℝ).toBasis.map
    (euclideanLastLinearSplit (2*m+1)).toLinearEquiv
  apply principalWindowCoefficient_of_exactDerivative R α hα β hβ b hD e₀ hS hE he₀'
    hP hact y p (S z).1 (S z).2 hv hu
  exact ht


open scoped ENNReal
open Ch23ProperSlice

theorem principalAngleLastSplit_pair (z : V) :
    (principalAngleLastSplit m z).1 =
      ((principalEuclideanLinearSplit m z).1.1,(principalEuclideanLinearSplit m z).2) := rfl

private theorem auxiliary_absCoefficient_continuousOn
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
uses a specified native-chart overlap; measurability of the reduced
coefficient is proved, not assumed. -/
theorem actualPrincipalStrip_turn_measure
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
    ∀ [MeasurableSpace U] (W : SymplecticForm V U)
      (_hW : ∀ z : U, (show AlternatingFiber V 2 from W.form z) =
        (show AlternatingFiber (EL × ℝ) 2 from couplingForm R.quotient R.reduced α z.val).compContinuousLinearMap L.symm.toContinuousLinearMap)
      (η : LiouvilleMeasure (n := m+1) W),
      ∃ e : OpenPartialHomeomorph V U,
        e.source = (principalEuclideanLinearSplit m) ⁻¹'
          ((((chartAt FB y).target ∩ (chartAt FB y).symm ⁻¹' D) ×ˢ Ioo (0:ℝ) 1) ×ˢ
            {x : ℝ | |x| < ε}) ∧
        ∀ (q : U) (A : Set (FB × ℝ)), MeasurableSet A →
          (principalAngleLastSplit m) ⁻¹' (A ×ˢ Ioo (0:ℝ) 1) ⊆
            e.source ∩ e ⁻¹' (chartAt V q).source →
          η.measure (e '' ((principalAngleLastSplit m) ⁻¹' (A ×ˢ Ioo (0:ℝ) 1))) =
            ∫⁻ u in A, ENNReal.ofReal |((↑m.factorial : ℝ)⁻¹) *
              Form.inChart (affineBaseTopForm R β u.2) y u.1 (fun i => EuclideanSpace.single i 1)| ∂volume := by
  dsimp only
  classical
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  letI := linearRechart_isManifold (M := U) L
  intro _ W hW η
  have hJ : Ioo (0:ℝ) 1 ∈ ({Ioo (0:ℝ) 1,Ioo (-1/2:ℝ) (1/2)} : Set (Set ℝ)) := by simp
  obtain ⟨e,hs,hpoint,he,he'⟩ :=
    actualPrincipalStrip_turn_and_cut ε hε y p D hy e₀ hE he₀ he₀' _ hJ
  refine ⟨e,hs,?_⟩
  intro q A hA hwin
  let J := Ioo (0:ℝ) 1
  let K := (principalAngleLastSplit m) ⁻¹' (A ×ˢ J)
  let c := (EuclideanSpace.basisFun (Fin (2*(m+1))) ℝ).toBasis
  let g : FB × ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal |((↑m.factorial : ℝ)⁻¹) *
    Form.inChart (affineBaseTopForm R β u.2) y u.1 (fun i => EuclideanSpace.single i 1)|
  have hc (z : V) (hz : z ∈ K) :
      ENNReal.ofReal |nativeSignedTopCoefficient c (Form.pullback e W.form z)| =
        g ((principalAngleLastSplit m z).1) := by
    have hsrc := (hwin hz).1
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
    ((auxiliary_absCoefficient_continuousOn W e he he').comp hn.continuousOn
      fun u hu => (hwin (hts hu)).1)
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
  have H := liouvilleMeasure_principalAngleWindow W η q e he he' A hA J
    measurableSet_Ioo hwin f hf hcoef
  have hvol : volume J = 1 := by rw [Real.volume_Ioo]; norm_num
  rw [hvol,mul_one] at H
  refine H.trans (setLIntegral_congr_fun hA ?_)
  intro u hu
  exact Set.piecewise_eq_of_mem A g _ hu

#print axioms actualPrincipalStrip_coefficient
#print axioms principalAngleLastSplit_pair
#print axioms actualPrincipalStrip_turn_measure
end CannasHarness.Smooth.Ch30LocalDHDensity
