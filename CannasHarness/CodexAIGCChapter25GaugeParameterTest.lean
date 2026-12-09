import CannasHarness.CodexAIGCChapter25GaugeAlgebraicMoment
import CannasHarness.CodexAIGCChapter25LocalTestSmooth

/-! §25.4, physical PDF167:b005: genuine local test parameters for
detecting the flat level of the algebraic curvature functional. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25InvariantWedge Ch25BasicDescent
  Ch25IntegratedWedge Ch17EuclideanStokes Ch17TopFormLinearity

variable {D G E M F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B]
  [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

def principalTestGaugeCoefficient (π : M → B)
    (e : OpenPartialHomeomorph M (B × G)) (b : B → D) (p : M) : D := by
  classical
  exact if p ∈ e.source then adjointCLM (D := D) (e p).2 (b (π p)) else 0

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem principalTestGaugeCoefficient_zero_of_base_zero (π : M → B)
    (e : OpenPartialHomeomorph M (B × G)) (b : B → D) (p : M)
    (hb : b (π p) = 0) : principalTestGaugeCoefficient π e b p = 0 := by
  unfold principalTestGaugeCoefficient
  split
  · rw [hb,map_zero]
  · rfl

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem principalTestGaugeCoefficient_identity_slice (π : M → B)
    (e : OpenPartialHomeomorph M (B × G)) (b : B → D) (p : M)
    (hp : p ∈ e.source) (h1 : (e p).2 = 1) :
    principalTestGaugeCoefficient π e b p = b (π p) := by
  classical
  unfold principalTestGaugeCoefficient
  rw [if_pos hp,h1]
  have hf : (fun z : G => 1 * z * (1 : G)⁻¹) = id := by funext z; simp
  have hAd : adjointCLM (D := D) (1 : G) = ContinuousLinearMap.id ℝ D := by
    unfold adjointCLM
    rw [hf,mfderiv_id]
    rfl
  rw [hAd,ContinuousLinearMap.id_apply]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ B] in
theorem principalTestGaugeCoefficient_contMDiff (π : M → B)
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ π)
    (e : OpenPartialHomeomorph M (B × G)) (U : Set B) (hs : e.source = π ⁻¹' U)
    (he : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,F).prod 𝓘(ℝ,D)) ∞ e e.source)
    (b : B → D) (hb : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,D) ∞ b)
    (hsupp : tsupport b ⊆ U) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ (principalTestGaugeCoefficient π e b) := by
  intro p
  by_cases hp : p ∈ e.source
  · let g : M → G := fun q => (e q).2
    have hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ g p :=
      (contMDiff_snd.contMDiffAt.comp p ((he p hp).contMDiffAt (e.open_source.mem_nhds hp)))
    have had : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] D) ∞
        (fun q => adjointCLM (D := D) (g q)) p :=
      connectionAdjointCLM_contMDiff.contMDiffAt.comp p hg
    have hB := hb.contMDiffAt.comp p hπ.contMDiffAt
    have h := had.clm_apply hB
    apply h.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    classical
    simp only [principalTestGaugeCoefficient,if_pos hq,g,Function.comp_apply]
  · have hn : π p ∉ tsupport b := by
      intro h
      apply hp
      rw [hs]
      exact hsupp h
    apply (contMDiffAt_const (c := (0 : D))).congr_of_eventuallyEq
    filter_upwards [hπ.continuous.continuousAt (isClosed_closure.isOpen_compl.mem_nhds hn)] with q hq
    have hz : b (π q) = 0 := Function.notMem_support.mp (fun j => hq (subset_closure j))
    exact principalTestGaugeCoefficient_zero_of_base_zero π e b q hz

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ B] in
theorem principalTestGaugeCoefficient_equivariant (ψ : SmoothAction D G E M)
    (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (e : OpenPartialHomeomorph M (B × G)) (U : Set B) (hs : e.source = π ⁻¹' U)
    (hg : ∀ p ∈ e.source, ∀ g : G, (e (ψ.action g p)).2 = g * (e p).2)
    (b : B → D) (g : G) (p : M) :
    principalTestGaugeCoefficient π e b (ψ.action g p) =
      adjointCLM (D := D) g (principalTestGaugeCoefficient π e b p) := by
  classical
  have hπg : π (ψ.action g p) = π p := by
    have hm : ψ.action g p ∈ ψ.orbit p := ⟨g,rfl⟩
    rw [← hπ.fibers] at hm
    exact hm
  have hmem : ψ.action g p ∈ e.source ↔ p ∈ e.source := by
    rw [hs]
    change π (ψ.action g p) ∈ U ↔ π p ∈ U
    rw [hπg]
  by_cases hp : p ∈ e.source
  · unfold principalTestGaugeCoefficient
    rw [if_pos (hmem.mpr hp),if_pos hp,hg p hp g,hπg,connectionAdjointCLM_mul]
    rfl
  · unfold principalTestGaugeCoefficient
    rw [if_neg (fun h => hp (hmem.mp h)),if_neg hp,map_zero]

def principalTestGaugeParameter (ψ : SmoothAction D G E M)
    (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (e : OpenPartialHomeomorph M (B × G)) (U : Set B) (hs : e.source = π ⁻¹' U)
    (he : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,F).prod 𝓘(ℝ,D)) ∞ e e.source)
    (hg : ∀ p ∈ e.source, ∀ g : G, (e (ψ.action g p)).2 = g * (e p).2)
    (b : B → D) (hb : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,D) ∞ b) (hsupp : tsupport b ⊆ U) :
    GaugeParameterModule ψ :=
  ⟨principalTestGaugeCoefficient π e b,
    principalTestGaugeCoefficient_contMDiff π hπ.projection_smooth e U hs he b hb hsupp,
    principalTestGaugeCoefficient_equivariant ψ π hπ e U hs hg b⟩

#print axioms principalTestGaugeCoefficient_identity_slice
#print axioms principalTestGaugeCoefficient_contMDiff
#print axioms principalTestGaugeParameter

variable [FiniteDimensional ℝ F] [T2Space B] [CompactSpace B]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Every Lie algebra vector occurs as the value of a genuine global
smooth equivariant parameter. The construction uses a local smooth
bump and actual principal chart extension, not a prescribed value axiom. -/
theorem gaugeParameter_eval_surjective
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (p : M) : Function.Surjective (fun ξ : GaugeParameterModule ψ => ξ.1 p) := by
  intro Y
  let x := π p
  obtain ⟨U,hU,hx,e,hs,ht,he,hei,hbase,hg⟩ := hπ.locally_trivial x
  have hp : p ∈ e.source := by rw [hs]; exact hx
  obtain ⟨V,hV,hxV,hcV⟩ := normal_exists_closure_subset
    (isClosed_singleton (x := x)) hU (singleton_subset_iff.mpr hx)
  obtain ⟨r,hr,_,hSupp,hR⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := 𝓘(ℝ,F)) (n := (⊤ : ℕ∞)) hV (isClosed_singleton (x := x)) hxV
  have hrx : r x = 1 := (hR x).mp (mem_singleton x)
  let g := (e p).2
  let Z := adjointCLM (D := D) g⁻¹ Y
  let b : B → D := fun y => r y • Z
  have hb : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,D) ∞ b :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Z).contDiff.contMDiff.comp hr
  have hbs : tsupport b ⊆ U := by
    apply subset_trans (closure_mono ?_) hcV
    rw [← hSupp]
    intro y hy
    by_contra hn
    have hz : r y = 0 := Function.notMem_support.mp hn
    exact hy (by change r y • Z = 0; rw [hz,zero_smul])
  let ξ := principalTestGaugeParameter ψ π hπ e U hs he hg b hb hbs
  refine ⟨ξ, ?_⟩
  change principalTestGaugeCoefficient π e b p = Y
  classical
  unfold principalTestGaugeCoefficient
  rw [if_pos hp]
  change adjointCLM (D := D) g (r x • Z) = Y
  rw [hrx,one_smul]
  have hcomp := DFunLike.congr_fun (connectionAdjointCLM_mul (D := D) g g⁻¹) Y
  rw [mul_inv_cancel] at hcomp
  have h1 : adjointCLM (D := D) (1 : G) = ContinuousLinearMap.id ℝ D := by
    unfold adjointCLM
    have hf : (fun z : G => 1 * z * (1 : G)⁻¹) = id := by funext z; simp
    rw [hf,mfderiv_id]
    rfl
  rw [h1] at hcomp
  exact hcomp.symm

#print axioms gaugeParameter_eval_surjective

section Surface
variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfaceModel S]
  [IsManifold 𝓘(ℝ,SurfaceModel) ∞ S] [T2Space S] [CompactSpace S]

theorem gaugeCurvature_isFlat_iff_all_baseForms_zero
    (ψ : SmoothAction D G E M) (π : M → S) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (hn : ∀ y, (∀ x, κ x y = 0) → y = 0) :
    curvatureMap ψ A = 0 ↔
      ∀ ξ : GaugeParameterModule ψ, smoothParameterCurvatureBaseLinear ψ π hπ A κ hκ ξ = 0 := by
  have hpull (ξ : GaugeParameterModule ψ) :
      Form.pullback (E := E) π (smoothParameterCurvatureBaseLinear ψ π hπ A κ hκ ξ).1 =
        pairedLieTwoForm κ ξ.1 (curvatureMap ψ A) :=
    (pairedCurvature_descends_native ψ π hπ A κ hκ ξ.1 ξ.2.1 ξ.2.2).exists.choose_spec.2
  constructor
  · intro h ξ
    apply Subtype.ext
    apply principalFormPullback_injective hπ 2
    change Form.pullback (E := E) π (smoothParameterCurvatureBaseLinear ψ π hπ A κ hκ ξ).1 = 0
    rw [hpull,h]
    funext p; ext w
    change κ (ξ.1 p) 0 = 0
    exact map_zero _
  · intro h
    funext p; ext w
    change curvatureMap ψ A p w = 0
    apply hn
    intro x
    obtain ⟨ξ,hξ⟩ := gaugeParameter_eval_surjective ψ π hπ p x
    have hh := hpull ξ
    rw [h ξ] at hh
    have hz := congrArg (fun a : Form E M 2 => a p w) hh
    change 0 = κ (ξ.1 p) (curvatureMap ψ A p w) at hz
    change ξ.1 p = x at hξ
    rw [hξ] at hz
    exact hz.symm

theorem gaugeCurvatureAlgebraicMoment_zero_of_flat
    (ψ : SmoothAction D G E M) (π : M → S) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (hflat : curvatureMap ψ A = 0) :
    gaugeCurvatureAlgebraicMoment ψ π hπ A κ hκ = 0 := by
  ext ξ
  have hh : smoothParameterCurvatureBaseLinear ψ π hπ A κ hκ ξ = 0 := by
    apply Subtype.ext
    apply principalFormPullback_injective hπ 2
    change Form.pullback (E := E) π (smoothParameterCurvatureBaseLinear ψ π hπ A κ hκ ξ).1 = 0
    have he : Form.pullback (E := E) π (smoothParameterCurvatureBaseLinear ψ π hπ A κ hκ ξ).1 =
        pairedLieTwoForm κ ξ.1 (curvatureMap ψ A) :=
      (pairedCurvature_descends_native ψ π hπ A κ hκ ξ.1 ξ.2.1 ξ.2.2).exists.choose_spec.2
    rw [he,hflat]
    funext p; ext w
    change κ (ξ.1 p) 0 = 0
    exact map_zero _
  change compactTopIntegralLinear (volume : Measure SurfaceModel) (l2Frame 1)
    (smoothParameterCurvatureBaseLinear ψ π hπ A κ hκ ξ) = 0
  rw [hh,map_zero]

#print axioms gaugeCurvature_isFlat_iff_all_baseForms_zero
#print axioms gaugeCurvatureAlgebraicMoment_zero_of_flat
end Surface
end CannasHarness.Smooth.Ch25Curvature
