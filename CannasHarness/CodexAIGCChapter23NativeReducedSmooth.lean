import CannasHarness.CodexAIGCChapter23NativeReducedDescent
import CannasHarness.CodexAIGCUnnumbered25BasicSmoothDescent

/-! Cannas da Silva §23.3 PDF153:b004 and PDF154:b001:
actual scalar two-form smoothness by local pullback, applied to the
genuinely descended form on the installed native regular zero quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23ProperSlice
open Ch23MomentImage

section Locality
variable {E P F B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ,E) ∞ P]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]

-- The chart calculation from Ch25BasicSmoothDescent, separated here
-- from the principal bundle hypothesis for native local pullback.
/- Smooth variable pullback for distinct finite-dimensional source and ambient target. -/
private theorem altComp_contDiffAt
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {a : A → E [⋀^Fin 2]→L[ℝ] ℝ} {l : A → F →L[ℝ] E} {x : A}
    (ha : ContDiffAt ℝ ∞ a x) (hl : ContDiffAt ℝ ∞ l x) :
    ContDiffAt ℝ ∞ (fun z ↦ (a z).compContinuousLinearMap (l z)) x := by
  let b := Module.finBasis ℝ F
  let W := Fin 2 → Fin (Module.finrank ℝ F)
  let U := F [⋀^Fin 2]→L[ℝ] ℝ
  let evalMap : U →ₗ[ℝ] (W → ℝ) :=
    {toFun := fun J w ↦ J (fun j ↦ b (w j))
     map_add' := by intro J K; ext w; rfl
     map_smul' := by intro t J; ext w; rfl}
  have hi : Function.Injective evalMap := by
    intro J K h
    have hm := Module.Basis.ext_multilinear (f := J.toAlternatingMap.toMultilinearMap)
      (g := K.toAlternatingMap.toMultilinearMap) (fun _ ↦ b)
      (fun w ↦ congrFun h w)
    ext w
    exact DFunLike.congr_fun hm w
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective evalMap (LinearMap.ker_eq_bot.mpr hi)
  let Lc := L.toContinuousLinearMap
  let T := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin 2 ↦ F) (fun _ ↦ E) ℝ
  let C := fun z ↦ T (fun _ : Fin 2 ↦ l z) ((a z).toContinuousMultilinearMap)
  have hC : ContDiffAt ℝ ∞ C x := by
    apply ContDiffAt.clm_apply
    · have ht : ContDiff ℝ ∞ T := ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (ι := Fin 2)
        (E := fun _ ↦ F →L[ℝ] E)
        (F := ((E [×2]→L[ℝ] ℝ) →L[ℝ] (F [×2]→L[ℝ] ℝ))) T
      exact ht.contDiffAt.comp x (contDiffAt_pi.2 (fun _ ↦ hl))
    · exact (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).contDiff.contDiffAt.comp x ha
  have hV : ContDiffAt ℝ ∞ (fun z ↦ evalMap ((a z).compContinuousLinearMap (l z))) x := by
    apply contDiffAt_pi.2
    intro w
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ F) ℝ
      (fun j ↦ b (w j))).contDiff.contDiffAt.comp x hC
  have hh := Lc.contDiff.contDiffAt.comp x hV
  have he : (fun z ↦ Lc (evalMap ((a z).compContinuousLinearMap (l z)))) =
      fun z ↦ (a z).compContinuousLinearMap (l z) := by
    funext z
    exact LinearMap.congr_fun hL _
  change ContDiffAt ℝ ∞ (fun z ↦ Lc (evalMap ((a z).compContinuousLinearMap (l z)))) x at hh
  rwa [he] at hh


/-- An actual local pullback has smooth chart coefficients and, if its
ambient form is closed, vanishing chart exterior derivative. -/
theorem form₂_local_pullback_chart
    {η : Form E P 2} (hη : η.IsSmooth) (β : Form F B 2)
    (p : B) (z : F) (hz : z ∈ (chartAt F p).target)
    (U : Set B) (s : B → P) (hU : IsOpen U) (hy : (chartAt F p).symm z ∈ U)
    (hs : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U)
    (heq : ∀ q ∈ U, β q = (Form.pullback (E := F) s η) q) :
    ContDiffWithinAt ℝ ∞ (Form.inChart β p) (chartAt F p).target z ∧
      (η.IsClosed → extDerivWithin (Form.inChart β p) (chartAt F p).target z = 0) := by
  let e := chartAt F p
  let y := e.symm z
  let f : F → P := s ∘ e.symm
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
  have hsmooth := altComp_contDiffAt (hη'.comp z hg) (hg.fderiv_right hn)
  have htail : Form.inChart β p =ᶠ[𝓝 z]
      (fun w ↦ ((Form.inChart η (f z)) (g w)).compContinuousLinearMap (fderiv ℝ g w)) := by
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
    let A : E [⋀^Fin 2]→L[ℝ] ℝ := η (f w)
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
        let ηv : P → E [⋀^Fin 2]→L[ℝ] ℝ := fun x ↦ η x
        have hEq : ηv (i.symm (g w)) = A := congrArg ηv (i.left_inv hwS)
        change A.compContinuousLinearMap (J.comp k) =
          ((ηv (i.symm (g w))).compContinuousLinearMap J).compContinuousLinearMap k
        rw [hEq]
        ext v
        rfl


  refine ⟨(hsmooth.congr_of_eventuallyEq htail).contDiffWithinAt,?_⟩
  intro hclosed
  let a := Form.inChart η (f z)
  let ac := Form.inChart β p
  have hg₂ : ContDiffAt ℝ 2 g z := hg.of_le (by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  have hnat := extDeriv_pullback (hη'.differentiableAt (by simp)) hg₂ (by simp)
  have heqβ : extDerivWithin ac e.target z = extDeriv ac z := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds hz)]
  have heqη : extDerivWithin a i.target (g z) = extDeriv a (g z) := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (i.open_target.mem_nhds hT)]
  have hzero : extDerivWithin a i.target (g z) = 0 := hclosed (f z) (g z) hT
  change extDerivWithin ac e.target z = 0
  rw [heqβ, htail.extDeriv_eq, hnat, ← heqη, hzero]
  rfl

/-- Smoothness of a scalar two-form can be checked by actual pullback of
one smooth ambient form throughout an open neighborhood of every point. -/
theorem form₂_smooth_closed_of_local_pullbacks
    {η : Form E P 2} (hη : η.IsSmooth) (β : Form F B 2)
    (hloc : ∀ y : B, ∃ (U : Set B) (s : B → P), IsOpen U ∧ y ∈ U ∧
      ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U ∧
      ∀ q ∈ U, β q = (Form.pullback (E := F) s η) q) :
    β.IsSmooth ∧ (η.IsClosed → β.IsClosed) := by
  have hp (p : B) (z : F) (hz : z ∈ (chartAt F p).target) :=
    show ContDiffWithinAt ℝ ∞ (Form.inChart β p) (chartAt F p).target z ∧
      (η.IsClosed → extDerivWithin (Form.inChart β p) (chartAt F p).target z = 0) from by
    obtain ⟨U,s,hU,hy,hs,heq⟩ := hloc ((chartAt F p).symm z)
    exact form₂_local_pullback_chart hη β p z hz U s hU hy hs heq
  exact ⟨fun p z hz ↦ (hp p z hz).1,fun hc p z hz ↦ (hp p z hz).2 hc⟩

/-- Smoothness of a scalar two-form can be checked by actual pullback of
one smooth ambient form throughout an open neighborhood of every point. -/
theorem form₂_smooth_of_local_pullbacks
    {η : Form E P 2} (hη : η.IsSmooth) (β : Form F B 2)
    (hloc : ∀ y : B, ∃ (U : Set B) (s : B → P), IsOpen U ∧ y ∈ U ∧
      ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U ∧
      ∀ q ∈ U, β q = (Form.pullback (E := F) s η) q) :
    β.IsSmooth := by
  exact (form₂_smooth_closed_of_local_pullbacks hη β hloc).1

/-- Actual smooth pullback in all chart coordinates above an open map domain. -/
theorem form₂_pullback_smoothOn (j : B → P) {U : Set B} (hU : IsOpen U)
    (hj : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ j U) (η : Form E P 2) (hη : η.IsSmooth) (p : B) :
    ContDiffOn ℝ ∞ (Form.inChart (Form.pullback (E := F) j η) p)
      ((chartAt F p).target ∩ (chartAt F p).symm ⁻¹' U) := by
  intro z hz
  exact (form₂_local_pullback_chart hη _ p z hz.1 U j hU hz.2 hj (fun _ _ ↦ rfl)).1.mono
    inter_subset_left

/-- Smooth maps pull back smooth scalar two-forms. -/
theorem form₂_pullback_smooth (j : B → P) (hj : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ j)
    (η : Form E P 2) (hη : η.IsSmooth) : (Form.pullback (E := F) j η).IsSmooth :=
  form₂_smooth_of_local_pullbacks hη _ fun y ↦
    ⟨univ,j,isOpen_univ,mem_univ y,hj.contMDiffOn,fun _ _ ↦ rfl⟩

#print axioms form₂_local_pullback_chart
#print axioms form₂_smooth_closed_of_local_pullbacks
#print axioms form₂_pullback_smoothOn
#print axioms form₂_smooth_of_local_pullbacks
#print axioms form₂_pullback_smooth
end Locality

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

/-- The actual V190 descended two-form is globally smooth. -/
theorem regularZeroReducedForm_smooth (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (hη : ψ.IsSymplectic η) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    (regularZeroReducedForm ψ η μ h hr hf hη).IsSmooth := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  letI := regularZeroNativeQuotientIsManifold ψ η μ h hr hf
  exact form₂_smooth_of_local_pullbacks η.isSymplectic.1 _
    (regularZeroReducedForm_locally_ambientPullback ψ η μ h hr hf hη)

/-- Closedness is the actual chartwise definition, not merely a
vanishing value of a derivative in the chosen center chart. -/
theorem regularZeroReducedForm_closed (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (hη : ψ.IsSymplectic η) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    (regularZeroReducedForm ψ η μ h hr hf hη).IsClosed := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  letI := regularZeroNativeQuotientIsManifold ψ η μ h hr hf
  exact (form₂_smooth_closed_of_local_pullbacks η.isSymplectic.1 _
    (regularZeroReducedForm_locally_ambientPullback ψ η μ h hr hf hη)).2 η.isSymplectic.2.1

/-- The actual reduced form packaged on the actual native regular quotient. -/
def regularZeroNativeSymplecticForm (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (hη : ψ.IsSymplectic η) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    letI := regularZeroNativeQuotientIsManifold ψ η μ h hr hf
    SymplecticForm H (Quotient (MulAction.orbitRel G Z)) := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  letI := regularZeroNativeQuotientIsManifold ψ η μ h hr hf
  exact ⟨regularZeroReducedForm ψ η μ h hr hf hη,
    regularZeroReducedForm_smooth ψ η μ h hr hf hη,
    regularZeroReducedForm_closed ψ η μ h hr hf hη,
    regularZeroReducedForm_nondegenerate ψ η μ h hr hf hη⟩

/-- The packaged symplectic structure satisfies the literal reduction
identity with the actual native projection and zero-level inclusion. -/
theorem regularZeroNativeSymplecticForm_pullback (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (hη : ψ.IsSymplectic η) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    letI := regularZeroNativeQuotientIsManifold ψ η μ h hr hf
    Form.pullback (E := Q) (Quotient.mk (MulAction.orbitRel G Z))
      (regularZeroNativeSymplecticForm ψ η μ h hr hf hη).form =
      Form.pullback (Subtype.val : Z → M) η.form := by
  exact regularZeroReducedForm_pullback ψ η μ h hr hf hη

#print axioms regularZeroNativeSymplecticForm_pullback
#print axioms regularZeroReducedForm_closed
#print axioms regularZeroNativeSymplecticForm
#print axioms regularZeroReducedForm_smooth
end Level

end CannasHarness.Smooth.Ch23ProperSlice
