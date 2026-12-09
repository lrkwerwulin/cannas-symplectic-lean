import CannasHarness.CodexAIGCChapter25GaugePathDerivative
import CannasHarness.CodexAIGCUnnumbered25BasicSmoothDescent

/-! §25.4, physical PDF167:b002–004: the genuine basic scalar
one-form used in the covariant Stokes argument. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction Ch25InvariantWedge Ch25BasicDescent

variable {D G E M F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace F B]
  [IsManifold 𝓘(ℝ,F) ∞ B]

def gaugeParameterScalarCovector (κ : D →L[ℝ] D →L[ℝ] ℝ) (ξ : M → D)
    (a : LieValuedOneForm E M D) (p : M) : E →L[ℝ] ℝ :=
  (κ (ξ p)).comp (show E →L[ℝ] D from a p)

def gaugeParameterScalarForm (κ : D →L[ℝ] D →L[ℝ] ℝ) (ξ : M → D)
    (a : LieValuedOneForm E M D) : Form E M 1 :=
  fun p => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
    (gaugeParameterScalarCovector κ ξ a p)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem gaugeParameterScalarCovector_fundamental_zero
    (ψ : SmoothAction D G E M) (κ : D →L[ℝ] D →L[ℝ] ℝ) (ξ : M → D)
    (a : differenceForms ψ) (p : M) (X : D) :
    gaugeParameterScalarCovector κ ξ a.1 p (ψ.fundamental X p) = 0 := by
  change κ (ξ p) (a.1 p (ψ.fundamental X p)) = 0
  rw [a.2.horizontal, map_zero]

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem gaugeParameterScalarCovector_invariant
    (ψ : SmoothAction D G E M) (κ : D →L[ℝ] D →L[ℝ] ℝ)
    (hκ : IsAdInvariant (G := G) κ) (ξ : M → D)
    (hAd : ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointAtOne (D := D) g (ξ p))
    (a : differenceForms ψ) (g : G) (p : M) (v : E) :
    let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
    gaugeParameterScalarCovector κ ξ a.1 (ψ.action g p) (dg v) =
      gaugeParameterScalarCovector κ ξ a.1 p v := by
  let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
  intro _
  have ha : a.1 (ψ.action g p) (dg v) = adjointAtOne (D := D) g (a.1 p v) :=
    a.2.equivariant g p v
  change κ (ξ (ψ.action g p)) (a.1 (ψ.action g p) (dg v)) = κ (ξ p) (a.1 p v)
  rw [hAd,ha]
  exact hκ g (ξ p) (a.1 p v)

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem gaugeParameterScalarForm_isSmooth
    (ψ : SmoothAction D G E M) (κ : D →L[ℝ] D →L[ℝ] ℝ) (ξ : M → D)
    (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ) (a : differenceForms ψ) :
    (gaugeParameterScalarForm κ ξ a.1).IsSmooth := by
  intro p
  let e := chartAt E p
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
    (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hs : ContDiffOn ℝ ∞ (fun y => ξ (e.symm y)) e.target := by
    intro y hy
    have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
    exact (hξ.contMDiffAt.comp y hi).contDiffAt.contDiffWithinAt
  have ht := L.contDiff.comp_contDiffOn
    ((κ.contDiff.comp_contDiffOn hs).clm_comp (a.2.smooth p))
  apply ht.congr
  intro y _
  ext v
  rfl

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ B] in
private theorem gaugeScalar_section_derivative
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    {U : Set B} {s : B → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U)
    (hπs : ∀ y ∈ U, π (s y) = y) {y : B} (hy : y ∈ U) (v : F) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π (s y) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s y v) = v := by
  have he : (π ∘ s) =ᶠ[𝓝 y] id := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hπs
  have hsm := ((hs y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hD := (mfderiv_comp y (hπ.projection_smooth.mdifferentiableAt (by simp)) hsm).symm.trans
    ((he.mfderiv_eq (I := 𝓘(ℝ,F)) (I' := 𝓘(ℝ,F))).trans mfderiv_id)
  exact congrArg (fun L : F →L[ℝ] F => L v) hD

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ B] in
theorem gaugeParameterScalarCovector_eq_section
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ) (ξ : M → D)
    (hAd : ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointAtOne (D := D) g (ξ p))
    (a : differenceForms ψ)
    {U : Set B} {s : B → M} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U)
    (hπs : ∀ y ∈ U, π (s y) = y) (p : M) (hp : π p ∈ U) (v : E) :
    let Q := gaugeParameterScalarCovector κ ξ a.1
    let ds : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s (π p)
    let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
    Q p v = Q (s (π p)) (ds (dπ v)) := by
  let Q := gaugeParameterScalarCovector κ ξ a.1
  let ds : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s (π p)
  let dπ (q : M) : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π q
  have hmem : s (π p) ∈ ψ.orbit p := by
    rw [← hπ.fibers p]
    exact hπs (π p) hp
  obtain ⟨g,hg⟩ := hmem
  change ψ.action g p = s (π p) at hg
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
  have hpres (q : M) : π (ψ.action g q) = π q := by
    have hq : ψ.action g q ∈ ψ.orbit q := ⟨g,rfl⟩
    rw [← hπ.fibers q] at hq
    exact hq
  have hcomm : dπ (s (π p)) (L v) = dπ p v := by
    have H := mfderiv_comp p (hπ.projection_smooth.mdifferentiableAt (by simp))
      ((action_map_contMDiff ψ g).mdifferentiableAt (by simp))
    rw [show π ∘ ψ.action g = π from funext hpres, hg] at H
    exact (congrArg (fun K : E →L[ℝ] F => K v) H).symm
  have hv : dπ (s (π p)) (ds (dπ p v)) = dπ p v :=
    gaugeScalar_section_derivative ψ π hπ hU hs hπs hp (dπ p v)
  have hker : L v - ds (dπ p v) ∈ verticalSpace (F := F) π (s (π p)) := by
    change dπ (s (π p)) (L v - ds (dπ p v)) = 0
    rw [map_sub,hcomm,hv,sub_self]
  have hrange : L v - ds (dπ p v) ∈ Set.range
      (fun X : D => ψ.fundamental X (s (π p))) :=
    (fundamental_image_eq_vertical ψ π hπ _).symm ▸ hker
  obtain ⟨X,hX⟩ := hrange
  let u : E := ψ.fundamental X (s (π p))
  change u = L v - ds (dπ p v) at hX
  have hz := gaugeParameterScalarCovector_fundamental_zero ψ κ ξ a (s (π p)) X
  change Q (s (π p)) u = 0 at hz
  rw [hX, map_sub] at hz
  have he : Q (ψ.action g p) (L v) = Q p v :=
    gaugeParameterScalarCovector_invariant ψ κ hκ ξ hAd a g p v
  rw [hg] at he
  exact he.symm.trans (sub_eq_zero.mp hz)

#print axioms gaugeParameterScalarCovector_fundamental_zero
#print axioms gaugeParameterScalarCovector_invariant
#print axioms gaugeParameterScalarForm_isSmooth
#print axioms gaugeParameterScalarCovector_eq_section
omit [IsManifold 𝓘(ℝ,F) ∞ B] in
/-- The literal descended scalar field, represented by the pullback
through every smooth local section (smoothness of this field is separate). -/
theorem gaugeParameterScalarForm_exists_descendedField
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ) (ξ : M → D)
    (hAd : ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointAtOne (D := D) g (ξ p))
    (a : differenceForms ψ) :
    ∃ β : Form F B 1, Form.pullback (E := E) π β = gaugeParameterScalarForm κ ξ a.1 ∧
      ∀ (U : Set B) (s : B → M), IsOpen U →
        ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U →
        (∀ y ∈ U, π (s y) = y) →
        ∀ y ∈ U, β y = (Form.pullback (E := F) s (gaugeParameterScalarForm κ ξ a.1)) y := by
  let Q := gaugeParameterScalarCovector κ ξ a.1
  let η := gaugeParameterScalarForm κ ξ a.1
  choose U s hU hy hs hπs using hπ.exists_localSmoothSection
  let β : Form F B 1 := fun y => (Form.pullback (E := F) (s y) η) y
  refine ⟨β, ?_, ?_⟩
  · funext p
    apply ContinuousAlternatingMap.ext
    intro w
    let v := w 0
    let dp : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
    let ds : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) (s (π p)) (π p)
    change Q (s (π p) (π p)) (ds (dp v)) = Q p v
    exact (gaugeParameterScalarCovector_eq_section ψ π hπ κ hκ ξ hAd a
      (hU (π p)) (hs (π p)) (hπs (π p)) p (hy (π p)) v).symm
  · intro V t hV ht hπt y hyv
    apply ContinuousAlternatingMap.ext
    intro w
    let v := w 0
    let p := s y y
    let ds : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) (s y) y
    let dt (q : B) : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) t q
    let dp : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
    have hP : π p = y := hπs y y (hy y)
    have hπv : π p ∈ V := by rw [hP]; exact hyv
    have hh := gaugeParameterScalarCovector_eq_section ψ π hπ κ hκ ξ hAd a
      hV ht hπt p hπv (ds v)
    change Q p (ds v) = Q (t (π p)) (dt (π p) (dp (ds v))) at hh
    have hv : dp (ds v) = v :=
      gaugeScalar_section_derivative ψ π hπ (hU y) (hs y) (hπs y) (hy y) v
    rw [hv,hP] at hh
    exact hh

#print axioms gaugeParameterScalarForm_exists_descendedField
private theorem gaugeScalar_altComp_contDiffAt
    {a : F → E [⋀^Fin 1]→L[ℝ] ℝ} {l : F → F →L[ℝ] E} {x : F}
    (ha : ContDiffAt ℝ ∞ a x) (hl : ContDiffAt ℝ ∞ l x) :
    ContDiffAt ℝ ∞ (fun z => (a z).compContinuousLinearMap (l z)) x := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
    (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.symm.toContinuousLinearMap
  let K := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F)
    (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hc := (L.contDiff.contDiffAt.comp x ha).clm_comp hl
  have ht := K.contDiff.contDiffAt.comp x hc
  have he : (fun z => K ((L (a z)).comp (l z))) =
      (fun z => (a z).compContinuousLinearMap (l z)) := by
    funext z
    ext v
    change a z (fun _ => l z (v 0)) = a z (fun i => l z (v i))
    congr 1
    funext i
    fin_cases i
    rfl
  change ContDiffAt ℝ ∞ (fun z => K ((L (a z)).comp (l z))) x at ht
  rwa [he] at ht

private theorem gaugeScalar_smooth_of_sections
    {η : Form E M 1} (hη : η.IsSmooth) (β : Form F B 1)
    (hloc : ∀ y : B, ∃ (U : Set B) (s : B → M), IsOpen U ∧ y ∈ U ∧
      ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U ∧
      ∀ q ∈ U, β q = (Form.pullback (E := F) s η) q) :
    β.IsSmooth := by
  intro p z hz
  let e := chartAt F p
  let y := e.symm z
  obtain ⟨U,s,hU,hy,hs,heq⟩ := hloc y
  let f : F → M := s ∘ e.symm
  let i := chartAt E (f z)
  let g : F → E := i ∘ f
  have hz' : z ∈ e.target := hz
  have he : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,F)) p) hz'
  have hf : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f z :=
    ((hs y hy).contMDiffAt (hU.mem_nhds hy)).comp z he
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i (f z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (f z))
      (mem_chart_source E _)
  have hg : ContDiffAt ℝ ∞ g z := (hi.comp z hf).contDiffAt
  have hT : g z ∈ i.target := i.map_source (mem_chart_source E _)
  have hη' : ContDiffAt ℝ ∞ (Form.inChart η (f z)) (g z) :=
    ((hη (f z)) (g z) hT).contDiffAt (i.open_target.mem_nhds hT)
  have hn : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  have hsmooth := gaugeScalar_altComp_contDiffAt (hη'.comp z hg) (hg.fderiv_right hn)
  apply (hsmooth.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hEU : ∀ᶠ w in 𝓝 z, e.symm w ∈ U := he.continuousAt.eventually_mem (hU.mem_nhds hy)
  have hSI : ∀ᶠ w in 𝓝 z, f w ∈ i.source :=
    hf.continuousAt.eventually_mem (i.open_source.mem_nhds (mem_chart_source E _))
  filter_upwards [e.open_target.mem_nhds hz', hEU, hSI] with w hw hwU hwS
  have hEw : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e.symm w :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,F)) p) hw
  have hsw := ((hs (e.symm w) hwU).contMDiffAt (hU.mem_nhds hwU))
  have hfw : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f w := hsw.comp w hEw
  have hiw : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i.symm (g w) :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (f z)) (i.map_source hwS)
  have hgw : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ g w :=
    (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (f z)) hwS).comp w hfw
  have hcomp : (i.symm ∘ g) =ᶠ[𝓝 w] f := by
    filter_upwards [hfw.continuousAt.eventually_mem (i.open_source.mem_nhds hwS)] with w' hw'
    exact i.left_inv hw'
  have hD₁ := mfderiv_comp w (hiw.mdifferentiableAt (by simp)) (hgw.mdifferentiableAt (by simp))
  rw [hcomp.mfderiv_eq (I := 𝓘(ℝ,F)) (I' := 𝓘(ℝ,E)), mfderiv_eq_fderiv] at hD₁
  have hD₂ := mfderiv_comp w (hsw.mdifferentiableAt (by simp)) (hEw.mdifferentiableAt (by simp))
  change (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f w : F →L[ℝ] E) = _ at hD₂
  let A : E [⋀^Fin 1]→L[ℝ] ℝ := η (f w)
  let L : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) e.symm w
  let K : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s (e.symm w)
  let J : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) i.symm (g w)
  let k : F →L[ℝ] E := fderiv ℝ g w
  have hDJ : K.comp L = J.comp k := hD₂.symm.trans hD₁
  calc
    (Form.inChart β p) w = (A.compContinuousLinearMap K).compContinuousLinearMap L := by
      change (β (e.symm w)).compContinuousLinearMap L = _
      rw [heq (e.symm w) hwU]
      rfl
    _ = A.compContinuousLinearMap (K.comp L) := by ext v; rfl
    _ = A.compContinuousLinearMap (J.comp k) := congrArg A.compContinuousLinearMap hDJ
    _ = ((Form.inChart η (f z)) (g w)).compContinuousLinearMap (fderiv ℝ g w) := by
      change A.compContinuousLinearMap (J.comp k) =
        ((η (i.symm (g w))).compContinuousLinearMap
          (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) i.symm (g w))).compContinuousLinearMap (fderiv ℝ g w)
      let ηv : M → E [⋀^Fin 1]→L[ℝ] ℝ := fun x ↦ η x
      have hEq : ηv (i.symm (g w)) = A := congrArg ηv (i.left_inv hwS)
      change A.compContinuousLinearMap (J.comp k) =
        ((ηv (i.symm (g w))).compContinuousLinearMap J).compContinuousLinearMap k
      rw [hEq]
      ext v
      rfl

theorem gaugeParameterScalarForm_existsUnique_smoothDescent
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ) (ξ : M → D)
    (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hAd : ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointAtOne (D := D) g (ξ p))
    (a : differenceForms ψ) :
    ∃! β : Form F B 1, β.IsSmooth ∧ Form.pullback (E := E) π β = gaugeParameterScalarForm κ ξ a.1 := by
  obtain ⟨β,hβ,hs⟩ := gaugeParameterScalarForm_exists_descendedField ψ π hπ κ hκ ξ hAd a
  refine ⟨β, ⟨gaugeScalar_smooth_of_sections (gaugeParameterScalarForm_isSmooth ψ κ ξ hξ a)
    β ?_, hβ⟩, ?_⟩
  · intro y
    obtain ⟨U,s,hU,hy,hsmooth,hS⟩ := hπ.exists_localSmoothSection y
    exact ⟨U,s,hU,hy,hsmooth,hs U s hU hsmooth hS⟩
  · intro γ hγ
    exact principalFormPullback_injective hπ 1 (hγ.2.trans hβ.symm)

#print axioms gaugeParameterScalarForm_existsUnique_smoothDescent
end CannasHarness.Smooth.Ch25Curvature
