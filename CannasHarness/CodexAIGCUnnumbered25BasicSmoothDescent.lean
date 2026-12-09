import CannasHarness.CodexAIGCUnnumbered25BasicExistence
import CannasHarness.CodexAIGCUnnumbered25GaugeAction
import CannasHarness.CodexAIGCUnnumbered24ResidualForm
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Cannas da Silva §25.3 PDF166:b009: smooth basic descent in both directions, upgrading the native pointwise
overlap construction. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter

namespace CannasHarness.Smooth.Ch25BasicDescent

open Ch25InvariantWedge Ch25GaugeAction
variable {D G E P F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ,E) ∞ P]
  [TopologicalSpace B] [ChartedSpace F B]
  {ψ : SmoothAction D G E P} {π : P → B}

private theorem twoEval_pullback
    {X Y A C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [TopologicalSpace A] [ChartedSpace X A] [TopologicalSpace C] [ChartedSpace Y C]
    {η : Form Y C 2} (s : A → C) (y : A) (u v : X) :
    Form.eval₂ (Form.pullback (E := X) s η) y u v =
      Form.eval₂ η (s y) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Y) s y u)
        (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Y) s y v) := by
  unfold Form.eval₂ Form.pullback
  change η (s y) ((mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Y) s y) ∘ ![u,v]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

section LocalSmoothness

variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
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

variable [IsManifold 𝓘(ℝ,F) ∞ B]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] in
private theorem descendedField_smooth_of_sections
    {η : Form E P 2} (hη : η.IsSmooth) (β : Form F B 2)
    (hloc : ∀ y : B, ∃ (U : Set B) (s : B → P), IsOpen U ∧ y ∈ U ∧
      ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U ∧
      ∀ q ∈ U, β q = (Form.pullback (E := F) s η) q) :
    β.IsSmooth := by
  intro p z hz
  let e := chartAt F p
  let y := e.symm z
  obtain ⟨U,s,hU,hy,hs,heq⟩ := hloc y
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

/-- Actual smooth descent in the canonical form interface: the
pointwise construction is smooth in the source's chart-based sense. -/
theorem basicTwoForm_exists_smoothDescended
    (h : IsPrincipalBundle (F := F) ψ π)
    {η : Form E P 2} (hη : IsBasicTwoForm (F := F) ψ π η) :
    ∃! β : Form F B 2, β.IsSmooth ∧ Form.pullback (E := E) π β = η := by
  obtain ⟨β, hβ, hloc⟩ := basicTwoForm_exists_descendedField h hη
  apply (principalTwoForm_uniqueSmoothDescent h η).1
  refine ⟨β, descendedField_smooth_of_sections hη.1 β ?_, hβ⟩
  intro y
  obtain ⟨U,s,hU,hy,hs,hπs⟩ := h.exists_localSmoothSection y
  exact ⟨U,s,hU,hy,hs,hloc U s hU hs hπs⟩

/-- The whole b009 pullback characterization in both directions. -/
theorem basicTwoForm_iff_uniqueDescended (h : IsPrincipalBundle (F := F) ψ π)
    (η : Form E P 2) :
    IsBasicTwoForm (F := F) ψ π η ↔
      ∃! β : Form F B 2, β.IsSmooth ∧ Form.pullback (E := E) π β = η := by
  refine ⟨basicTwoForm_exists_smoothDescended h, ?_⟩
  rintro ⟨β, ⟨hβ, rfl⟩, _⟩
  refine ⟨?_, ?_, ?_⟩
  · apply descendedField_smooth_of_sections hβ
    intro p
    exact ⟨univ,π,isOpen_univ,mem_univ _,h.projection_smooth.contMDiffOn,fun _ _ ↦ rfl⟩
  · intro p u v hu
    let L : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p
    let A : F [⋀^Fin 2]→L[ℝ] ℝ := β (π p)
    have hzero : L u = 0 := hu
    rw [twoEval_pullback]
    change A ![L u,L v] = 0
    rw [hzero]
    exact A.toAlternatingMap.map_coord_zero (0 : Fin 2) rfl
  · intro g
    have hpres : π ∘ ψ.action g = π := by
      funext x
      have hx : ψ.action g x ∈ ψ.orbit x := ⟨g,rfl⟩
      rw [← h.fibers x] at hx
      exact hx
    rw [← ch24_formPullback_comp ((action_map_contMDiff ψ g).mdifferentiable (by simp))
      (h.projection_smooth.mdifferentiable (by simp)) β, hpres]

end LocalSmoothness

#print axioms basicTwoForm_exists_smoothDescended
#print axioms basicTwoForm_iff_uniqueDescended

end CannasHarness.Smooth.Ch25BasicDescent
