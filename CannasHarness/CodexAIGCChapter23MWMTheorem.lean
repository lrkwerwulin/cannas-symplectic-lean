import CannasHarness.CodexAIGCChapter23FreeRegular
import CannasHarness.CodexAIGCChapter23NativeReducedSmooth

/-! Cannas da Silva Theorem 23.1, PDF149:b005, with proof PDF152:b006
and PDF153:b001,b004–PDF154:b001: the actual native regular quotient
under freeness, its principal projection, and the reduced symplectic
form with the literal pullback identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23ProperSlice
open Ch23MomentImage

section Generic
variable {D G E X H : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  [MulAction G X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "B" => Quotient (MulAction.orbitRel G X)
local notation "π" => Quotient.mk (MulAction.orbitRel G X)

private theorem orbitData_compatible
    (s : ∀ b : B, NativeOrbitChartData D G E X H b)
    (b : B) (v : NativeOrbitChartData D G E X H b) :
    letI := nativeOrbitQuotientChartedSpace s
    recodeOrbitChart v.A v.chart ∈ IsManifold.maximalAtlas 𝓘(ℝ,H) ∞ B := by
  letI := nativeOrbitQuotientChartedSpace s
  letI := nativeOrbitQuotientIsManifold s
  change recodeOrbitChart v.A v.chart ∈ (contDiffGroupoid ∞ 𝓘(ℝ,H)).maximalAtlas B
  rintro e ⟨p,rfl⟩
  have hs₁ := nativeOrbitQuotientTransition_contDiffOn v.product (s p).product
    v.chart (s p).chart v.sourceProduct v.write (s p).preimageChart
    (s p).read v.smoothProduct (s p).smoothProductInv
  have hs₂ := nativeOrbitQuotientTransition_contDiffOn (s p).product v.product
    (s p).chart v.chart (s p).sourceProduct (s p).write v.preimageChart
    v.read (s p).smoothProduct v.smoothProductInv
  have h₁ := recodeOrbitChart_transition_contDiffOn v.A (s p).A v.chart (s p).chart hs₁
  have h₂ := recodeOrbitChart_transition_contDiffOn (s p).A v.A (s p).chart v.chart hs₂
  constructor <;> rw [contDiffGroupoid,mem_groupoid_of_pregroupoid,contDiffPregroupoid] <;>
    constructor <;> first
      | simpa only [← OpenPartialHomeomorph.symm_source,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
      range_id,Function.comp_id,Function.id_comp,preimage_id,inter_univ] using h₁
      | simpa only [← OpenPartialHomeomorph.symm_source,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
      range_id,Function.comp_id,Function.id_comp,preimage_id,inter_univ] using h₂

/-- An actual saturated slice product gives the exact smooth equivariant
local trivialization over the native quotient, even if the product is a
different compatible choice from the atlas's chosen witness. -/
theorem nativeOrbitBundleTrivialization
    (s : ∀ b : B, NativeOrbitChartData D G E X H b)
    (b : B) (v : NativeOrbitChartData D G E X H b)
    (hv : ∀ (g : G) (w : v.K), w ∈ v.chart.target →
      v.product (g,w) = g • v.product (1,w)) :
    letI := nativeOrbitQuotientChartedSpace s
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ t : OpenPartialHomeomorph X (B × G),
      t.source = π ⁻¹' U ∧ t.target = U ×ˢ (univ : Set G) ∧
      ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,H).prod 𝓘(ℝ,D)) ∞ t t.source ∧
      ContMDiffOn (𝓘(ℝ,H).prod 𝓘(ℝ,D)) 𝓘(ℝ,E) ∞ t.symm t.target ∧
      (∀ p ∈ t.source, (t p).1 = π p) ∧
      ∀ (p : X), p ∈ t.source → ∀ g : G, (t (g • p)).2 = g * (t p).2 := by
  letI := nativeOrbitQuotientChartedSpace s
  letI := nativeOrbitQuotientIsManifold s
  let c := v.chart
  let d := v.product
  let r := recodeOrbitChart v.A c
  have hr := orbitData_compatible s b v
  have hrF := contMDiffOn_of_mem_maximalAtlas hr
  have hrI := contMDiffOn_symm_of_mem_maximalAtlas hr
  have hcF : ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,v.K) ∞ c c.source := by
    have hh := v.A.contDiff.contMDiff.comp_contMDiffOn hrF
    rw [recodeOrbitChart_source] at hh
    apply hh.congr
    intro x _
    exact (v.A.apply_symm_apply (c x)).symm
  have hcI : ContMDiffOn 𝓘(ℝ,v.K) 𝓘(ℝ,H) ∞ c.symm c.target := by
    have hh := hrI.comp v.A.symm.contDiff.contMDiff.contMDiffOn
      (fun x (hx : x ∈ c.target) ↦ by
        rw [recodeOrbitChart_target]
        change v.A (v.A.symm x) ∈ c.target
        rwa [v.A.apply_symm_apply])
    apply hh.congr
    intro x _
    change c.symm x = c.symm (v.A (v.A.symm x))
    rw [v.A.apply_symm_apply]
  let l : OpenPartialHomeomorph (G × v.K) (B × G) :=
    (Homeomorph.prodComm G v.K).toOpenPartialHomeomorph.trans
      (c.symm.prod (OpenPartialHomeomorph.refl G))
  let t := d.symm.trans l
  have hls : l.source = univ ×ˢ c.target := by
    ext ⟨g,w⟩
    constructor
    · rintro ⟨_, hw,_⟩
      exact ⟨mem_univ _,hw⟩
    · rintro ⟨_,hw⟩
      exact ⟨mem_univ _,hw,mem_univ _⟩
  have hlt : l.target = c.source ×ˢ (univ : Set G) := by
    ext ⟨q,g⟩
    constructor
    · exact fun h ↦ h.1
    · exact fun h ↦ ⟨h,mem_univ _⟩
  have ht : t.source = d.target := by
    ext x
    constructor
    · exact fun h ↦ h.1
    · intro hx
      refine ⟨hx,?_⟩
      change d.symm x ∈ l.source
      rw [hls,← v.sourceProduct]
      exact d.map_target hx
  have htt : t.target = c.source ×ˢ (univ : Set G) := by
    rw [OpenPartialHomeomorph.trans_target,hlt]
    ext x
    constructor
    · exact fun h ↦ h.1
    · intro hx
      refine ⟨hx,?_⟩
      change l.symm x ∈ d.source
      rw [v.sourceProduct]
      exact ⟨mem_univ _,c.map_source hx.1⟩
  have hId : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (id : G → G) univ :=
    contMDiff_id.contMDiffOn
  have hlF : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) (𝓘(ℝ,H).prod 𝓘(ℝ,D)) ∞ l l.source := by
    have hp : ContMDiff
        (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) (𝓘(ℝ,v.K).prod 𝓘(ℝ,D)) ∞
        (Prod.swap : G × v.K → v.K × G) := contMDiff_snd.prodMk contMDiff_fst
    have hh := hcI.prodMap hId
    exact hh.comp hp.contMDiffOn (fun x hx ↦ by
      rw [hls] at hx
      exact ⟨hx.2,mem_univ _⟩)
  have hlI : ContMDiffOn (𝓘(ℝ,H).prod 𝓘(ℝ,D)) (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) ∞ l.symm l.target := by
    have hp : ContMDiff (𝓘(ℝ,v.K).prod 𝓘(ℝ,D)) (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) ∞
        (Prod.swap : v.K × G → G × v.K) := contMDiff_snd.prodMk contMDiff_fst
    rw [hlt]
    exact hp.comp_contMDiffOn (hcF.prodMap hId)
  have htF : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,H).prod 𝓘(ℝ,D)) ∞ t t.source :=
    hlF.comp (v.smoothProductInv.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  have htI : ContMDiffOn (𝓘(ℝ,H).prod 𝓘(ℝ,D)) 𝓘(ℝ,E) ∞ t.symm t.target :=
    v.smoothProduct.comp (hlI.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  refine ⟨c.source,c.open_source,v.center,t,ht.trans v.preimageChart.symm,htt,htF,htI,?_,?_⟩
  · intro x hx
    have hxd : x ∈ d.target := ht ▸ hx
    change c.symm (d.symm x).2 = π x
    rw [← v.read x hxd]
    have hx' : π x ∈ c.source := by
      change x ∈ π ⁻¹' c.source
      exact v.preimageChart.symm ▸ hxd
    exact c.left_inv hx'
  · intro x hx g
    have hxd : x ∈ d.target := ht ▸ hx
    let p := d.symm x
    have hp := d.map_target hxd
    have hw : p.2 ∈ c.target := (v.sourceProduct ▸ hp).2
    have hg : (g * p.1,p.2) ∈ d.source := v.sourceProduct.symm ▸ ⟨mem_univ _,hw⟩
    have heq : d (g * p.1,p.2) = g • x := by
      have h₁ : d p = p.1 • d (1,p.2) := hv p.1 p.2 hw
      have h₂ : d p = x := d.right_inv hxd
      exact (hv (g * p.1) p.2 hw).trans ((mul_smul _ _ _).trans
        (congrArg (g • ·) (h₁.symm.trans h₂)))
    change (d.symm (g • x)).1 = g * p.1
    rw [← heq, d.left_inv hg]

#print axioms nativeOrbitBundleTrivialization
end Generic

section Level

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
variable (μ : M → D →L[ℝ] ℝ)
local notation "Z" => {x : M // μ x = 0}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q - Module.finrank ℝ D))

/-- The literal quotient projection, with the already installed atlas,
is the actual principal bundle in the project's smooth definition. -/
theorem regularZeroNativeQuotient_isPrincipalBundle
    (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    IsPrincipalBundle (F := H) (regularZeroSmoothAction ψ η μ h hr)
      (Quotient.mk (MulAction.orbitRel G Z)) := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  let a := regularZeroSmoothAction ψ η μ h hr
  refine ⟨regularZeroNativeQuotientProjection_contMDiff ψ η μ h hr hf,?_,?_,?_⟩
  · intro p
    ext g
    change a.action g p = p ↔ g = 1
    exact ⟨fun hg ↦ hf p g (congrArg Subtype.val hg),fun hg ↦ hg.symm ▸ a.one p⟩
  · intro p
    ext y
    change Quotient.mk (MulAction.orbitRel G Z) y = Quotient.mk (MulAction.orbitRel G Z) p ↔ _
    rw [Quotient.eq]
    rfl
  · intro b
    let p := b.out
    have hp : Quotient.mk (MulAction.orbitRel G Z) p = b := Quotient.out_eq b
    obtain ⟨K,W,d,c,hK,_,_,hd,_,he,hF,hI,_,hcp,hct,hpre,hco,hci⟩ :=
      (exists_regularZeroOrbitQuotientChart ψ η μ h hr p (hf p)).2.2
    rw [hp] at hcp
    rw [← hct] at hd
    have hci' : ∀ w ∈ c.target, c.symm w = Quotient.mk (MulAction.orbitRel G Z) (chartSlice p K w) := by
      simpa only [hct] using hci
    let v : NativeOrbitChartData D G Q Z H b := {
      K := K
      A := orbitComplementModel (orbitLinear a p)
        (regularZeroSmoothAction_orbit_injective ψ η μ h hr p) K hK
      product := d
      chart := c
      center := hcp
      sourceProduct := hd
      preimageChart := hpre
      read := hco
      write := nativeOrbitQuotientIdentitySlice_eq (chartSlice p K) d c hd he hci'
      smoothProduct := hF
      smoothProductInv := hI }
    have hv (g : G) (w : v.K) (hw : w ∈ v.chart.target) :
        v.product (g,w) = g • v.product (1,w) := by
      change w ∈ c.target at hw
      have hgw : (g,w) ∈ d.source := hd.symm ▸ ⟨mem_univ _,hw⟩
      have h1w : ((1 : G),w) ∈ d.source := hd.symm ▸ ⟨mem_univ _,hw⟩
      change d (g,w) = a.action g (d (1,w))
      rw [he hgw,he h1w]
      change a.action g (chartSlice p K w) = a.action g (a.action 1 (chartSlice p K w))
      rw [a.one]
    exact nativeOrbitBundleTrivialization (regularZeroNativeOrbitData ψ η μ h hr hf) b v hv

/-- The actual projection pullback is injective on two-form fields;
no smoothness hypothesis is needed for uniqueness. -/
theorem regularZeroNativeQuotient_twoForm_pullback_injective
    (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    Function.Injective (Form.pullback (E := Q) (F := H)
      (Quotient.mk (MulAction.orbitRel G Z)) :
      Form H (Quotient (MulAction.orbitRel G Z)) 2 → Form Q Z 2) := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  let π := Quotient.mk (MulAction.orbitRel G Z)
  intro α β hab
  funext b
  refine Quotient.inductionOn b ?_
  intro p
  let L : Q →L[ℝ] H := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,H) π p
  have hL : Function.Surjective L :=
    (regularZeroNativeQuotientDifferential_surjective_ker ψ η μ h hr hf p).1
  apply ContinuousAlternatingMap.ext
  intro u
  have he (j : Fin 2) := (hL (u j)).choose_spec
  let v : Fin 2 → Q := fun j ↦ (hL (u j)).choose
  have hv : L ∘ v = u := funext he
  have hp := congrFun hab p
  change (α (π p)).compContinuousLinearMap L = (β (π p)).compContinuousLinearMap L at hp
  have hu := DFunLike.congr_fun hp v
  let A : H [⋀^Fin 2]→L[ℝ] ℝ := α (π p)
  let B' : H [⋀^Fin 2]→L[ℝ] ℝ := β (π p)
  change A (L ∘ v) = B' (L ∘ v) at hu
  rw [hv] at hu
  exact hu

private theorem symplecticForm_eq_of_form_eq
    {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]
    (a b : SymplecticForm F B) (h : a.form = b.form) : a = b := by
  rcases a with ⟨a,ha⟩
  rcases b with ⟨b,hb⟩
  change a = b at h
  subst b
  rfl

/-- The actual reduced form is the unique symplectic form with the
printed pullback identity in the installed native atlas. -/
theorem regularZeroNativeSymplecticForm_existsUnique
    (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (hη : ψ.IsSymplectic η) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    letI := regularZeroNativeQuotientIsManifold ψ η μ h hr hf
    ∃! β : SymplecticForm H (Quotient (MulAction.orbitRel G Z)),
      Form.pullback (E := Q) (Quotient.mk (MulAction.orbitRel G Z)) β.form =
        Form.pullback (Subtype.val : Z → M) η.form := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  letI := regularZeroNativeQuotientIsManifold ψ η μ h hr hf
  let β := regularZeroNativeSymplecticForm ψ η μ h hr hf hη
  have hβ := regularZeroNativeSymplecticForm_pullback ψ η μ h hr hf hη
  refine ⟨β,hβ,?_⟩
  intro α hα
  have he : α.form = β.form :=
    regularZeroNativeQuotient_twoForm_pullback_injective ψ η μ h hr hf (hα.trans hβ.symm)
  exact symplecticForm_eq_of_form_eq α β he

/-- All three printed conclusions of Cannas Theorem 23.1, on the exact
preexisting project statement. Regularity is derived from freeness,
not added to the hypotheses. -/
theorem marsdenWeinsteinMeyer_verified [T2Space G] :
    marsdenWeinsteinMeyerStatement ψ η μ := by
  intro hη h hfree
  let hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1 :=
    fun p ↦ hfree p.val p.property
  have hr := momentZero_regular_of_free ψ η μ h hf
  letI : MulAction G Z := zeroLevelAction h
  let zCharts := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  let qCharts := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  letI := zCharts
  letI := qCharts
  have hz := regularFiberIsManifold (E := E) μ 0 h.smooth hr
  have hq := regularZeroNativeQuotientIsManifold ψ η μ h hr hf
  letI := hz
  letI := hq
  let a := regularZeroSmoothAction ψ η μ h hr
  exact ⟨_,_,zCharts,qCharts,hz,hq,regularFiber_isClosedSmoothEmbedding μ 0 h.smooth hr,
    a,fun _ _ ↦ rfl,regularZeroNativeQuotient_isPrincipalBundle ψ η μ h hr hf,
    regularZeroNativeSymplecticForm ψ η μ h hr hf hη,
    (regularZeroNativeSymplecticForm_pullback ψ η μ h hr hf hη).symm⟩

/-- The canonical actual quotient produced from the printed hypotheses also
has a unique reduced symplectic form, with no extra regularity hypothesis. -/
theorem marsdenWeinsteinMeyer_unique_nativeForm
    (h : IsMomentMap ψ η μ) (hη : ψ.IsSymplectic η)
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1) :
    let hr := momentZero_regular_of_free ψ η μ h hf
    letI : MulAction G Z := zeroLevelAction h
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    letI := regularZeroNativeQuotientIsManifold ψ η μ h hr hf
    ∃! β : SymplecticForm H (Quotient (MulAction.orbitRel G Z)),
      Form.pullback (E := Q) (Quotient.mk (MulAction.orbitRel G Z)) β.form =
        Form.pullback (Subtype.val : Z → M) η.form :=
  regularZeroNativeSymplecticForm_existsUnique ψ η μ h
    (momentZero_regular_of_free ψ η μ h hf) hf hη

#print axioms regularZeroNativeSymplecticForm_existsUnique
#print axioms marsdenWeinsteinMeyer_verified
#print axioms marsdenWeinsteinMeyer_unique_nativeForm
#print axioms regularZeroNativeQuotient_isPrincipalBundle
#print axioms regularZeroNativeQuotient_twoForm_pullback_injective
end Level

end CannasHarness.Smooth.Ch23ProperSlice
