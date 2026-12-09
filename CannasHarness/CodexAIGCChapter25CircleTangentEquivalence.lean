import CannasHarness.CodexAIGCChapter25CircleBaseStokes

/-! §25.5, PDF167:b010: the native affine tangent space for the circle
is linearly equivalent to every smooth scalar one-form on the base. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction Ch25IntegratedWedge Ch25BasicDescent
  Ch27CP1Moment Ch17TopFormLinearity

local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "R" => 𝓘(ℝ,ℝ)
local notation "X" => SurfaceModel

variable {E M F B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

private theorem scalarOneForm_altComp_contDiffAt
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

private theorem scalarOneForm_smooth_of_local_pullbacks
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
  have hsmooth := scalarOneForm_altComp_contDiffAt (hη'.comp z hg) (hg.fderiv_right hn)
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

/-- Actual smooth pullback of a scalar one-form through a smooth map. -/
theorem scalarOneForm_pullback_isSmooth
    (f : B → M) (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    (α : Form E M 1) (hα : α.IsSmooth) : (Form.pullback (E := F) f α).IsSmooth :=
  scalarOneForm_smooth_of_local_pullbacks hα _
    (fun y => ⟨univ,f,isOpen_univ,mem_univ y,hf.contMDiffOn,fun _ _ => rfl⟩)

private def scalarCovector
    {N V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N]
    (α : Form V N 1) (p : N) : V →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V)
    (F := ℝ) (0 : Fin 1)).symm (α p)

private def circleGeneratorCLM : ℝ →L[ℝ] C :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight cp1CircleGenerator

private theorem circleAngularGenerator_inverse (Y : C) :
    circleGeneratorCLM (unitAngularCovector Y) = Y := by
  have hs : Function.Surjective unitAngularCovector := by
    intro r
    refine ⟨r • cp1CircleGenerator, ?_⟩
    rw [map_smul,unitAngularCovector_apply_generator,smul_eq_mul,mul_one]
  have hi : Function.Injective unitAngularCovector :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_euclideanSpace_fin,Module.finrank_self])).2 hs
  apply hi
  change unitAngularCovector (unitAngularCovector Y • cp1CircleGenerator) = _
  rw [map_smul,unitAngularCovector_apply_generator,smul_eq_mul,mul_one]

def circleLiftScalarTangent (π : M → B) (α : Form F B 1) : LieValuedOneForm E M C :=
  fun p => (circleGeneratorCLM.comp
    (show E →L[ℝ] ℝ from scalarCovector (Form.pullback (E := E) π α) p))

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ B] in
theorem circleLiftScalarTangent_eval (π : M → B) (α : Form F B 1) (p : M) (v : E) :
    let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
    circleLiftScalarTangent π α p v =
      Form.eval₁ α (π p) (dπ v) • cp1CircleGenerator := by
  intro dπ
  change α (π p) (fun _ : Fin 1 => dπ v) • cp1CircleGenerator =
    α (π p) ![dπ v] • cp1CircleGenerator
  congr 2
  funext i
  fin_cases i
  rfl

theorem circleLiftScalarTangent_inChart_smooth (π : M → B)
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ π) (α : Form F B 1) (hα : α.IsSmooth) (p : M) :
    ContDiffOn ℝ ∞ ((circleLiftScalarTangent π α).inChart p) (chartAt E p).target := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
    (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.symm.toContinuousLinearMap
  let K := ContinuousLinearMap.compL ℝ E ℝ C circleGeneratorCLM
  have hs := (K.comp L).contDiff.comp_contDiffOn
    (scalarOneForm_pullback_isSmooth π hπ α hα p)
  apply hs.congr
  intro y _
  ext v
  rfl

#print axioms scalarOneForm_pullback_isSmooth
#print axioms circleLiftScalarTangent_inChart_smooth

variable [FiniteDimensional ℝ E]

def circleLiftScalarDifferenceForm
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (α : Form F B 1) (hα : α.IsSmooth) : differenceForms ψ := by
  refine ⟨circleLiftScalarTangent π α, circleLiftScalarTangent_inChart_smooth π hπ.projection_smooth α hα,
    ?_, ?_⟩
  · intro g p v
    let dA : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p
    let dπ (q : M) : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π q
    have hPg (q : M) : π (ψ.action g q) = π q := by
      have h : ψ.action g q ∈ ψ.orbit q := ⟨g,rfl⟩
      rw [← hπ.fibers] at h
      exact h
    have hcomp : (show E →L[ℝ] F from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (π ∘ ψ.action g) p) =
        (dπ (ψ.action g p)).comp dA :=
      mfderiv_comp p (hπ.projection_smooth.mdifferentiableAt (by simp))
        ((action_map_contMDiff ψ g).mdifferentiableAt (by simp))
    rw [show π ∘ ψ.action g = π from funext hPg] at hcomp
    have hDv : dπ (ψ.action g p) (dA v) = dπ p v :=
      (DFunLike.congr_fun hcomp v).symm
    change circleLiftScalarTangent π α (ψ.action g p) (dA v) =
      adjointCLM (D := C) g (circleLiftScalarTangent π α p v)
    rw [connectionAdjointCLM_eq_id_of_comm,ContinuousLinearMap.id_apply,
      circleLiftScalarTangent_eval,circleLiftScalarTangent_eval]
    change Form.eval₁ α (π (ψ.action g p)) (dπ (ψ.action g p) (dA v)) • cp1CircleGenerator =
      Form.eval₁ α (π p) (dπ p v) • cp1CircleGenerator
    rw [hDv,hPg]
  · intro Y p
    let u : E := ψ.fundamental Y p
    let dπ : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
    let S : Set E := ((verticalSpace (E := E) (F := F) π p) : Set (TangentSpace 𝓘(ℝ,E) p))
    let K : C → E := fun z => ψ.fundamental z p
    have h : Set.range K = S := fundamental_image_eq_vertical ψ π hπ p
    have hr : u ∈ Set.range K := ⟨Y,rfl⟩
    have hv : u ∈ S := h ▸ hr
    have hz : dπ u = 0 := hv
    change circleLiftScalarTangent π α p u = 0
    rw [circleLiftScalarTangent_eval]
    change Form.eval₁ α (π p) (dπ u) • cp1CircleGenerator = 0
    rw [hz]
    have hh : Form.eval₁ α (π p) (0 : F) = 0 :=
      (α (π p)).map_coord_zero (0 : Fin 1) (by rfl)
    rw [hh,zero_smul]

section Surface
variable {S : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]

theorem circleLiftScalarDifferenceForm_descends
    (ψ : SmoothAction C Circle E M) (π : M → S) (hπ : IsPrincipalBundle (F := X) ψ π)
    (α : SmoothForms (E := X) (M := S) 1) :
    circleScalarTangentBase ψ π hπ (circleLiftScalarDifferenceForm ψ π hπ α.1 α.2) = α := by
  apply Subtype.ext
  apply principalFormPullback_injective hπ 1
  rw [circleScalarTangentBase_pullback]
  funext p
  ext w
  let v : E := w 0
  let dπ : E →L[ℝ] X := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,X) π p
  have he : (fun i : Fin 1 => dπ (w i)) = ![dπ v] := by
    funext i; fin_cases i; rfl
  change unitAngularCovector (circleLiftScalarTangent π α.1 p v) =
    α.1 (π p) (fun i => dπ (w i))
  rw [he,circleLiftScalarTangent_eval,map_smul,unitAngularCovector_apply_generator]
  simp only [smul_eq_mul,mul_one]
  rfl

theorem circleLiftScalarDifferenceForm_descended_inverse
    (ψ : SmoothAction C Circle E M) (π : M → S) (hπ : IsPrincipalBundle (F := X) ψ π)
    (a : differenceForms ψ) :
    let β := circleScalarTangentBase ψ π hπ a
    circleLiftScalarDifferenceForm ψ π hπ β.1 β.2 = a := by
  let β := circleScalarTangentBase ψ π hπ a
  apply Subtype.ext
  funext p
  apply ContinuousLinearMap.ext
  intro v
  let ap : E →L[ℝ] C := a.1 p
  change circleGeneratorCLM (scalarCovector (Form.pullback (E := E) π β.1) p v) = ap v
  have hp : Form.pullback (E := E) π β.1 =
      fun q => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (unitAngularCovector.comp (show E →L[ℝ] C from a.1 q)) :=
    circleScalarTangentBase_pullback ψ π hπ a
  rw [hp]
  exact circleAngularGenerator_inverse (ap v)

/-- The literal C∞ scalar one-forms on the surface form the full affine
direction space, not merely a subspace of descended test forms. -/
def circleScalarTangentLinearEquiv
    (ψ : SmoothAction C Circle E M) (π : M → S) (hπ : IsPrincipalBundle (F := X) ψ π) :
    SmoothForms (E := X) (M := S) 1 ≃ₗ[ℝ] differenceForms ψ := by
  refine
    { toFun := fun α => circleLiftScalarDifferenceForm ψ π hπ α.1 α.2
      invFun := fun a => circleScalarTangentBase ψ π hπ a
      map_add' := ?_
      map_smul' := ?_
      left_inv := circleLiftScalarDifferenceForm_descends ψ π hπ
      right_inv := circleLiftScalarDifferenceForm_descended_inverse ψ π hπ }
  · intro α β
    apply Subtype.ext
    funext p
    apply ContinuousLinearMap.ext
    intro v
    change circleLiftScalarTangent π (α.1 + β.1) p v =
      circleLiftScalarTangent π α.1 p v + circleLiftScalarTangent π β.1 p v
    rw [circleLiftScalarTangent_eval,circleLiftScalarTangent_eval,circleLiftScalarTangent_eval]
    change (Form.eval₁ α.1 _ _ + Form.eval₁ β.1 _ _) • cp1CircleGenerator = _
    rw [add_smul]
  · intro r α
    apply Subtype.ext
    funext p
    apply ContinuousLinearMap.ext
    intro v
    change circleLiftScalarTangent π (r • α.1) p v = r • circleLiftScalarTangent π α.1 p v
    rw [circleLiftScalarTangent_eval,circleLiftScalarTangent_eval]
    change (r • Form.eval₁ α.1 _ _) • cp1CircleGenerator = _
    rw [smul_smul]
    rfl

#print axioms circleLiftScalarDifferenceForm
#print axioms circleLiftScalarDifferenceForm_descends
#print axioms circleLiftScalarDifferenceForm_descended_inverse
#print axioms circleScalarTangentLinearEquiv

/-- After choosing the genuine reference connection A₀, every smooth
base one-form gives exactly one connection by the native affine action. -/
def circleConnectionAffineEquiv
    (ψ : SmoothAction C Circle E M) (π : M → S) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A₀ : ConnectionForms ψ) :
    letI := connectionFormsTorsor ψ ⟨A₀⟩
    SmoothForms (E := X) (M := S) 1 ≃ᵃ[ℝ] ConnectionForms ψ := by
  letI ch25ReferenceCircleAffineTorsor := connectionFormsTorsor ψ ⟨A₀⟩
  exact (circleScalarTangentLinearEquiv ψ π hπ).toAffineEquiv.trans (AffineEquiv.vaddConst ℝ A₀)

theorem circleConnectionAffineEquiv_apply
    (ψ : SmoothAction C Circle E M) (π : M → S) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A₀ : ConnectionForms ψ) (α : SmoothForms (E := X) (M := S) 1) :
    letI := connectionFormsTorsor ψ ⟨A₀⟩
    circleConnectionAffineEquiv ψ π hπ A₀ α =
      circleLiftScalarDifferenceForm ψ π hπ α.1 α.2 +ᵥ A₀ := rfl

#print axioms circleConnectionAffineEquiv
#print axioms circleConnectionAffineEquiv_apply
end Surface
end CannasHarness.Smooth.Ch25Curvature
