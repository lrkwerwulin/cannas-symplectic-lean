import CannasHarness.CodexAIGCChapter25GaugeParameterTest
import CannasHarness.CodexAIGCUnnumbered17TopIntegralPositivity

/-! §25.4, physical PDF167:b005: the zero level of the genuine
integrated curvature moment equals the actual flat level. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25InvariantWedge Ch25BasicDescent Ch25IntegratedWedge
  Ch17EuclideanStokes Ch17HodgeOverlap Ch17TopFormLinearity Ch17TopFormPartition
  Ch17TopFormChartIntegral Ch17CompactTopIntegral

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SurfaceModel B]
  [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B] [T2Space B] [CompactSpace B]
local notation "X" => SurfaceModel

private theorem weightedIntegral_positive_of_center
    (ho : PositiveAtlas (l2Frame 1) B) (A : Form X B 2) (hA : A.IsSmooth) (p : B)
    (hp : 0 < topFormCoefficient (l2Frame 1) A p (chartAt X p p)) :
    ∃ r : B → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ r ∧
      0 < compactTopIntegral (volume : Measure X) (l2Frame 1) (weightForm r A) := by
  let e := chartAt X p
  let f := topFormCoefficient (l2Frame 1) A p
  let U := e.target ∩ f ⁻¹' Ioi (0 : ℝ)
  have hU : IsOpen U :=
    (topFormCoefficient_isSmooth (l2Frame 1) A hA p).continuousOn.isOpen_inter_preimage
      e.open_target isOpen_Ioi
  let V := e.source ∩ e ⁻¹' U
  have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source hU
  have hc : p ∈ e.source := mem_chart_source X p
  have hpc : p ∈ V := ⟨hc,e.map_source hc,hp⟩
  obtain ⟨W,hW,hpW,hWV⟩ := normal_exists_closure_subset
    (isClosed_singleton (x := p)) hV (singleton_subset_iff.mpr hpc)
  obtain ⟨r,hr,hr01,hrS,hr1⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := 𝓘(ℝ,X)) (n := (⊤ : ℕ∞)) hW (isClosed_singleton (x := p)) hpW
  have hrp : r p = 1 := (hr1 p).mp (mem_singleton p)
  have hs : tsupport r ⊆ V := by
    change closure (Function.support r) ⊆ V
    rw [hrS]
    exact hWV
  have hsrc : tsupport r ⊆ e.source := fun x hx => (hs hx).1
  have hk : IsCompact (tsupport r) := isClosed_closure.isCompact
  let Q := weightForm r A
  have hQ : Q.IsSmooth := weightForm_isSmooth r hr A hA
  refine ⟨r,hr,?_⟩
  rw [compactTopIntegral_eq_singleChart volume (l2Frame 1) ho Q hQ p hk hsrc
    (fun z hz => by
      have hrz : r z = 0 := Function.notMem_support.mp (fun h => hz (subset_closure h))
      simp [Q,weightForm,hrz]) ]
  let g := topFormCoefficient (l2Frame 1) Q p
  change 0 < ∫ y in e.target, g y ∂(volume : Measure X)
  have hgi : IntegrableOn g e.target volume :=
    weighted_fullChart_integrable volume (l2Frame 1) A hA p r hr hk hsrc
  have hsgn (y : X) (hy : y ∈ e.target) : 0 ≤ g y := by
    change 0 ≤ topFormCoefficient (l2Frame 1) (weightForm r A) p y
    rw [topFormCoefficient_weight]
    by_cases hz : r (e.symm y) = 0
    · rw [hz,zero_mul]
    · have hb : e.symm y ∈ tsupport r := subset_closure hz
      have hY : e (e.symm y) ∈ U := (hs hb).2
      rw [e.right_inv hy] at hY
      exact mul_nonneg (hr01 (mem_range_self (e.symm y))).1 (le_of_lt hY.2)
  have hgn : 0 ≤ᵐ[(volume : Measure X).restrict e.target] g := by
    apply (ae_restrict_iff' e.open_target.measurableSet).mpr
    exact Eventually.of_forall hsgn
  have hgp : 0 < g (e p) := by
    change 0 < topFormCoefficient (l2Frame 1) (weightForm r A) p (e p)
    rw [topFormCoefficient_weight,e.left_inv hc,hrp,one_mul]
    exact hp
  rw [setIntegral_pos_iff_support_of_nonneg_ae hgn hgi]
  let T := e.target ∩ g ⁻¹' Ioi (0 : ℝ)
  have hT : IsOpen T :=
    (topFormCoefficient_isSmooth (l2Frame 1) Q hQ p).continuousOn.isOpen_inter_preimage
      e.open_target isOpen_Ioi
  have hne : T.Nonempty := ⟨e p,e.map_source hc,hgp⟩
  have hsub : T ⊆ Function.support g ∩ e.target := fun x hx => ⟨hx.2.ne',hx.1⟩
  exact lt_of_lt_of_le (hT.measure_pos volume hne) (measure_mono hsub)

omit [T2Space B] [CompactSpace B] in
private theorem topCoefficient_center_ne_zero {A : Form X B 2} {p : B}
    (hp : A p ≠ 0) :
    topFormCoefficient (l2Frame 1) A p (chartAt X p p) ≠ 0 := by
  let e := chartAt X p
  let y := e p
  have hs : p ∈ e.source := mem_chart_source X p
  have hd : (show X →L[ℝ] X from mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) e.symm y) =
      ContinuousLinearMap.id ℝ X := by
    have h : (show X →L[ℝ] X from mfderivWithin 𝓘(ℝ,X) 𝓘(ℝ,X)
      (extChartAt 𝓘(ℝ,X) p).symm (range (𝓘(ℝ,X))) y) = ContinuousLinearMap.id ℝ X :=
      mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,X)) (x := p)
    rw [show range (𝓘(ℝ,X)) = (univ : Set X) by simp, mfderivWithin_univ] at h
    exact h
  intro hz
  let Q (q : B) : X [⋀^Fin 2]→L[ℝ] ℝ := A q
  let L : X →L[ℝ] X := mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) e.symm y
  change (Q (e.symm y)).compContinuousLinearMap L (l2Frame 1) = 0 at hz
  rw [e.left_inv hs,show L = ContinuousLinearMap.id ℝ X from hd] at hz
  have h0 : Q p (l2Frame 1) = 0 := hz
  apply hp
  ext w
  have h := (Q p).toAlternatingMap.eq_smul_basis_det (l2Frame 1)
  have h' : (Q p).toAlternatingMap (l2Frame 1) = 0 := h0
  rw [h',zero_smul] at h
  exact DFunLike.congr_fun h w

#print axioms weightedIntegral_positive_of_center
#print axioms topCoefficient_center_ne_zero

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def weightedGaugeParameter (ψ : SmoothAction D G E M)
    (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (r : B → ℝ) (hr : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ r) (ξ : GaugeParameterModule ψ) :
    GaugeParameterModule ψ := by
  refine ⟨fun p => r (π p) • ξ.1 p, ?_, ?_⟩
  · have hf := hr.comp hπ.projection_smooth
    let L : ℝ →L[ℝ] D →L[ℝ] D :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ D)
    exact (L.contDiff.contMDiff.comp hf).clm_apply ξ.2.1
  · intro g p
    have hm : ψ.action g p ∈ ψ.orbit p := ⟨g,rfl⟩
    rw [← hπ.fibers] at hm
    change π (ψ.action g p) = π p at hm
    change r (π (ψ.action g p)) • ξ.1 (ψ.action g p) =
      adjointCLM (D := D) g (r (π p) • ξ.1 p)
    rw [hm,ξ.2.2,map_smul]

omit [T2Space B] [CompactSpace B] in
theorem smoothParameterCurvatureBaseLinear_weight
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (r : B → ℝ) (hr : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ r) (ξ : GaugeParameterModule ψ) :
    (smoothParameterCurvatureBaseLinear ψ π hπ A κ hκ (weightedGaugeParameter ψ π hπ r hr ξ)).1 =
      weightForm r (smoothParameterCurvatureBaseLinear ψ π hπ A κ hκ ξ).1 := by
  let K := smoothParameterCurvatureBaseLinear ψ π hπ A κ hκ
  let η := weightedGaugeParameter ψ π hπ r hr ξ
  let C := curvatureMap ψ A
  have hpull (a : GaugeParameterModule ψ) :
      Form.pullback (E := E) π (K a).1 = pairedLieTwoForm κ a.1 C :=
    (pairedCurvature_descends_native ψ π hπ A κ hκ a.1 a.2.1 a.2.2).exists.choose_spec.2
  apply principalFormPullback_injective hπ 2
  rw [hpull]
  have hW : Form.pullback (E := E) π (weightForm r (K ξ).1) =
      weightForm (r ∘ π) (Form.pullback (E := E) π (K ξ).1) := by
    funext p; ext w; rfl
  rw [hW,hpull]
  funext p
  ext w
  change κ (r (π p) • ξ.1 p) (C p w) = r (π p) • κ (ξ.1 p) (C p w)
  rw [map_smul]
  rfl

theorem gaugeCurvatureAlgebraicMoment_zero_iff_flat
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (hn : ∀ y, (∀ x, κ x y = 0) → y = 0) :
    gaugeCurvatureAlgebraicMoment ψ π hπ A κ hκ = 0 ↔ curvatureMap ψ A = 0 := by
  refine ⟨?_, gaugeCurvatureAlgebraicMoment_zero_of_flat ψ π hπ A κ hκ⟩
  intro hμ
  apply (gaugeCurvature_isFlat_iff_all_baseForms_zero ψ π hπ A κ hκ hn).mpr
  let K := smoothParameterCurvatureBaseLinear ψ π hπ A κ hκ
  have htest (ξ : GaugeParameterModule ψ) (r : B → ℝ)
      (hr : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ r) :
      compactTopIntegral (volume : Measure X) (l2Frame 1) (weightForm r (K ξ).1) = 0 := by
    rw [← smoothParameterCurvatureBaseLinear_weight ψ π hπ A κ hκ r hr ξ]
    exact DFunLike.congr_fun hμ (weightedGaugeParameter ψ π hπ r hr ξ)
  have hno (ξ : GaugeParameterModule ψ) (p : B) :
      ¬ 0 < topFormCoefficient (l2Frame 1) (K ξ).1 p (chartAt X p p) := by
    intro hp
    obtain ⟨r,hr,hpos⟩ := weightedIntegral_positive_of_center ho (K ξ).1 (K ξ).2 p hp
    exact hpos.ne' (htest ξ r hr)
  intro ξ
  change K ξ = 0
  apply Subtype.ext
  funext p
  by_contra hp
  have hc : topFormCoefficient (l2Frame 1) (K ξ).1 p (chartAt X p p) ≠ 0 :=
    topCoefficient_center_ne_zero hp
  have hneg := lt_of_le_of_ne (le_of_not_gt (hno ξ p)) hc
  apply hno (-ξ) p
  have hC : (K (-ξ)).1 = -(K ξ).1 := by rw [map_neg]; rfl
  rw [hC]
  have he : topFormCoefficient (l2Frame 1) (-(K ξ).1) p (chartAt X p p) =
        -topFormCoefficient (l2Frame 1) (K ξ).1 p (chartAt X p p) := rfl
  rw [he]
  exact neg_pos.mpr hneg

#print axioms smoothParameterCurvatureBaseLinear_weight
#print axioms gaugeCurvatureAlgebraicMoment_zero_iff_flat
end CannasHarness.Smooth.Ch25Curvature
