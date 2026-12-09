import CannasHarness.CodexAIGCChapter30CircleFixedCoverSignedClass
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch30Chern
variable {E M F B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B] in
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

theorem scalarOneForm_pullback_smoothOn
    {η : Form E M 1} (hη : η.IsSmooth) {U : Set B} (hU : IsOpen U)
    (s : B → M) (hs : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U) :
    (Form.pullback (E := F) s η).IsSmoothOn U := by
  intro p z hz
  let e := chartAt F p
  let y := e.symm z
  have hy : y ∈ U := hz.2
  let f : F → M := s ∘ e.symm
  let i := chartAt E (f z)
  let g : F → E := i ∘ f
  have hz' : z ∈ e.target := hz.1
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
    (Form.inChart (Form.pullback (E := F) s η) p) w =
        (A.compContinuousLinearMap K).compContinuousLinearMap L := rfl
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


theorem principalChart_pullback_smoothOn
    {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Group G] [TopologicalSpace G] [ChartedSpace D G]
    {act : SmoothAction D G E M} {π : M → B}
    (c : PrincipalChart (F := F) act π) {α : Form E M 1} (hα : α.IsSmooth) :
    (Form.pullback (E := F) c.section α).IsSmoothOn c.patch := by
  apply scalarOneForm_pullback_smoothOn hα c.open_patch c.section
  intro y hy
  have ht := c.section_target hy
  have hf : ContMDiff 𝓘(ℝ,F) (𝓘(ℝ,F).prod 𝓘(ℝ,D)) ∞
      (fun y : B => (y,(1:G))) := contMDiff_id.prodMk contMDiff_const
  exact (((c.smooth_inv _ ht).contMDiffAt (c.chart.open_target.mem_nhds ht)).comp y
    hf.contMDiffAt).contMDiffWithinAt

#print axioms scalarOneForm_pullback_smoothOn
#print axioms principalChart_pullback_smoothOn

theorem principalConnection_curvature_closed_of_cover
    {D G ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Group G] [TopologicalSpace G] [ChartedSpace D G]
    {act : SmoothAction D G E M} {π : M → B}
    (h : IsPrincipalBundle (F := F) act π) (C : ι → PrincipalChart (F := F) act π)
    (hcover : ∀ x : B, ∃ i, x ∈ (C i).patch)
    (α : Form E M 1) (hα : α.IsSmooth) (β : Form F B 2)
    (hβ : α.exteriorDerivative = Form.pullback π β) :
    β.exteriorDerivative = 0 := by
  funext x
  obtain ⟨i,hx⟩ := hcover x
  let c := C i
  let a := Form.pullback (E := F) c.section α
  have hs : a.IsSmoothOn c.patch := principalChart_pullback_smoothOn c hα
  have he := exteriorDerivative_restrict_at (A := a.exteriorDerivative) (H := β)
    c.open_patch (fun y hy => principalConnection_localCurvature h c α hα β hβ y hy) ⟨x,hx⟩
  exact he.symm.trans (exteriorDerivative_sq_onOpen a c.open_patch hs x hx)

omit [IsManifold 𝓘(ℝ,F) ∞ B] in
theorem oppositeForm_smooth_closed {k : ℕ} (β : Form F B k)
    (hβ : β.IsSmooth) (hc : β.exteriorDerivative = 0) :
    (-β).IsSmooth ∧ (-β).exteriorDerivative = 0 := by
  have hs : (0 : Form F B k) - β = -β := zero_sub _
  constructor
  · intro p
    have he : Form.inChart (-β) p = -Form.inChart β p := by
      funext y
      apply ContinuousAlternatingMap.ext
      intro v
      rfl
    rw [he]
    exact (hβ p).neg
  · funext p
    have hz : ChartDifferentiableAt (0 : Form F B k) p := by
      have he : Form.inChart (0 : Form F B k) p = 0 := by
        funext y
        apply ContinuousAlternatingMap.ext
        intro v
        rfl
      unfold ChartDifferentiableAt
      rw [he]
      exact differentiableAt_const _
    let e := chartAt F p
    have he : e p ∈ e.target := e.map_source (mem_chart_source F p)
    have hdiff : ChartDifferentiableAt β p :=
      ((hβ p _ he).contDiffAt (e.open_target.mem_nhds he)).differentiableAt (by simp)
    have hz' : (0 : Form F B k).exteriorDerivative p = 0 := by
      have heq := exteriorDerivative_add_at (0 : Form F B k) 0 p hz hz
      rw [zero_add] at heq
      exact add_left_cancel (heq.symm.trans (add_zero _).symm)
    rw [← hs, exteriorDerivative_sub_at _ _ p hz hdiff, hc, hz']
    simp

#print axioms principalConnection_curvature_closed_of_cover
#print axioms oppositeForm_smooth_closed


/-- The genuine fixed-cover signed comparison with no separate assumptions
on section-pullback smoothness or curvature closedness. -/
theorem principalConnection_fixedCoverTotalH2_eq_of_cover
    [FiniteDimensional ℝ F] {ι : Type*}
    {act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle E M} {π : M → B}
    {C : ι → PrincipalChart (F := F) act π}
    (h : IsPrincipalBundle (F := F) act π) (f : RealTransitionLifts C)
    (hcover : ∀ x : B, ∃ i, x ∈ (C i).patch)
    (α : Form E M 1) (hα : α.IsSmooth)
    (hi : ∀ g : Circle, Form.pullback (act.action g) α = α)
    (hn : ∀ p : M, Form.eval₁ α p
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
        (fun t : ℝ => act.action (Circle.exp (2*Real.pi*t)) p) 0 (1 : ℝ)) = 1)
    (β : Form F B 2) (hβ : α.exteriorDerivative = Form.pullback π β)
    (hβs : β.IsSmooth) :
    let hU : ∀ i, IsOpen (chartPatches C i) := fun i => (C i).open_patch
    let hc := principalConnection_curvature_closed_of_cover h C hcover α hα β hβ
    let hs := oppositeForm_smooth_closed β hβs hc
    (Quotient.mk (totalTwoSetoid (E := F) hU) (integralCechTotal hU (principalIntegerCechCocycle h f))
      : FixedCoverTotalH2 (E := F) hU) =
      Quotient.mk (totalTwoSetoid (E := F) hU) (curvatureTotal hU (-β) hs.1 hs.2) :=
  by
    let hc := principalConnection_curvature_closed_of_cover h C hcover α hα β hβ
    let hs := oppositeForm_smooth_closed β hβs hc
    exact principalConnection_fixedCoverTotalH2_eq h f α hα hi hn
      (fun i => principalChart_pullback_smoothOn (C i) hα) β hβ hs.1 hs.2

#print axioms principalConnection_fixedCoverTotalH2_eq_of_cover

end CannasHarness.Smooth.Ch30Chern

