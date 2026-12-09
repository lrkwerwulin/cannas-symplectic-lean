import CannasHarness.CodexAIGCChapter25PrincipalCartan
import CannasHarness.CodexAIGCChapter25CurvatureVariation
import CannasHarness.CodexAIGCChapter25FormDecomposition

/-! §25.2, physical PDF165:b005: vanishing of mixed components of the
actual exterior derivative, from the native principal-action pullback. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem principalCartanFamily_pullback_eventuallyEq (ψ : SmoothAction D G E M)
    (A : ConnectionForms ψ) (p : M) (X : D) {y : E} (hy : y ∈ (chartAt E p).target)
    (v : E) :
    let h := principalCartanFamily ψ p X
    let e := chartAt E p
    (fun t : ℝ => A.1.inChart p (h (t,y)) (fderiv ℝ h (t,y) (0,v))) =ᶠ[𝓝 0]
      (fun t => adjointCLM (D := D) (unitVelocityCurve (G := G) X t)
        (A.1 (e.symm y) ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y) v))) := by
  let h := principalCartanFamily ψ p X
  let e := chartAt E p
  let z := e.symm y
  let γ := unitVelocityCurve (G := G) X
  have hg : ContinuousAt γ 0 := (unitVelocityCurve_smoothAt X).continuousAt
  have ho : ContinuousAt (fun t => ψ.action (γ t) z) 0 :=
    ((orbit_map_contMDiff ψ z).continuous.continuousAt).comp hg
  have hz : ψ.action (γ 0) z ∈ e.source := by
    rw [show γ 0 = 1 from unitVelocityCurve_zero X, ψ.one]
    exact e.map_target hy
  let c := chartAt D (1 : G)
  let L : ℝ →L[ℝ] D := (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) c (1 : G)) X)
  let l : ℝ → D := fun t => c 1 + L t
  have hL : ContDiff ℝ ∞ l := contDiff_const.add L.contDiff
  have hlt : l 0 ∈ c.target := by
    simpa [l] using c.map_source (mem_chart_source D (1 : G))
  filter_upwards [ho (e.open_source.mem_nhds hz),
    hL.continuous.continuousAt (c.open_target.mem_nhds hlt)] with t ht hct
  let g := γ t
  let f := ψ.action g
  let w := f z
  let j : E → ℝ × E := fun q => (ContinuousLinearMap.inr ℝ ℝ E) q + (t,0)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ E) y :=
    (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt.add_const _
  have hjy : j y = (t,y) := by simp [j]
  have hi : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) f z :=
    ((actionDiffeomorph ψ g).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e w :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) ht :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e w).mdifferentiableAt (by simp)
  have hh : DifferentiableAt ℝ h (j y) := by
    rw [hjy]
    have hγ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ γ t := by
      change ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ (c.symm ∘ l) t
      exact (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas 1) hct :
        ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ c.symm (l t)).comp t hL.contDiffAt.contMDiffAt
    let U : ℝ × E → M := fun ty => ψ.action (γ ty.1) (e.symm ty.2)
    have hp : ContMDiffAt 𝓘(ℝ,ℝ × E) (𝓘(ℝ,D).prod 𝓘(ℝ,E)) ∞
        (fun ty : ℝ × E => (γ ty.1, e.symm ty.2)) (t,y) :=
      (hγ.comp (t,y) (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffAt.contMDiffAt).prodMk
        ((contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy :
          ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y).comp (t,y)
          (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt.contMDiffAt)
    exact (((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) ht :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e w).comp (t,y)
      (ψ.smooth.contMDiffAt.comp (t,y) hp)).contDiffAt).differentiableAt (by simp)
  have hder := (hh.hasFDerivAt.comp y hj).fderiv
  rw [hjy] at hder
  have hslice : h ∘ j = (e : M → E) ∘ f ∘ (e.symm : E → M) := by
    funext q
    simp [h, j, e, f, g, γ, principalCartanFamily]
  rw [hslice] at hder
  let i : E → M := e.symm
  let k : M → E := e
  let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) i y
  let df : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f z
  let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) k w
  have hi' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) i y := hi
  have he' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) k ((f ∘ i) y) := he
  have hcf : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (f ∘ i) y) = df.comp di :=
    mfderiv_comp y hf hi'
  have hce : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (k ∘ f ∘ i) y) =
      de.comp (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (f ∘ i) y) :=
    mfderiv_comp y he' (hf.comp y hi')
  rw [hcf, mfderiv_eq_fderiv] at hce
  have hv : de (df (di v)) = fderiv ℝ h (t,y) (0,v) :=
    DFunLike.congr_fun (hce.symm.trans hder) v
  change A.1.inChart p (e w) (fderiv ℝ h (t,y) (0,v)) =
    adjointCLM (D := D) g (A.1 z (di v))
  rw [← hv]
  have hInv := DFunLike.congr_fun (Ch15ChartNaturality.chartInverse_forwardDeriv p w ht) (df (di v))
  have hpw : e.symm (e w) = w := e.left_inv ht
  let di' : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e w)
  have hInv' : di' (de (df (di v))) = df (di v) := hInv
  change A.1 (e.symm (e w)) (di' (de (df (di v)))) = _
  rw [hInv', hpw]
  exact A.2.equivariant g z (di v)

theorem exteriorDerivative_fundamental_horizontal_zero (ψ : SmoothAction D G E M)
    (A : ConnectionForms ψ) (p : M) (X : D) (v : E) (hv : A.1 p v = 0) :
    exteriorDerivative A.1 p ![ψ.fundamental X p,v] = 0 := by
  let e := chartAt E p
  let y := e p
  let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  have hp : p ∈ e.source := mem_chart_source E p
  have hy : y ∈ e.target := e.map_source hp
  have hl : e.symm y = p := e.left_inv hp
  have hi : di (de v) = v :=
    DFunLike.congr_fun (Ch15ChartNaturality.chartInverse_forwardDeriv p p hp) v
  have hf : fundamentalInChart ψ p y X = de (ψ.fundamental X p) := by
    let f (q : M) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
    change f (e.symm y) (fundamentalCLM ψ (e.symm y) X) = _
    rw [hl]
    rfl
  have hd := principalCartanFamily_pullback_hasDerivAt ψ A p X hy (de v)
  have hE := principalCartanFamily_pullback_eventuallyEq ψ A p X hy (de v)
  have hZ : A.1 (e.symm y) (di (de v)) = 0 := by rw [hi, hl]; exact hv
  have hE' : (fun t : ℝ => A.1.inChart p (principalCartanFamily ψ p X (t,y))
      (fderiv ℝ (principalCartanFamily ψ p X) (t,y) (0,de v))) =ᶠ[𝓝 0]
      (fun _ => (0 : D)) := by
    filter_upwards [hE] with t ht
    change _ = adjointCLM (D := D) (unitVelocityCurve (G := G) X t)
      (A.1 (e.symm y) (di (de v))) at ht
    rw [hZ, map_zero] at ht
    exact ht
  have hzero := (hd.congr_of_eventuallyEq hE'.symm).unique (hasDerivAt_const (0 : ℝ) (0 : D))
  rw [hf] at hzero
  let C : E → E [⋀^Fin 1]→L[ℝ] D := lieFormInChart (lieOneAsForm A.1) p
  have hC : C = (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1)
      (A.1.inChart p q)) := funext (lieOneInChart_eval A.1 p)
  change extDerivWithin (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1)
      (A.1.inChart p q)) e.target y (fun i => de (![ψ.fundamental X p,v] i)) = 0
  rw [← hC]
  have hargs : (fun i => de (![ψ.fundamental X p,v] i)) = ![de (ψ.fundamental X p),de v] := by
    funext i
    fin_cases i <;> rfl
  rw [hargs]
  simpa only [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds (e.open_target.mem_nhds hy)]
    using hzero

#print axioms principalCartanFamily_pullback_eventuallyEq
#print axioms exteriorDerivative_fundamental_horizontal_zero

theorem exteriorDerivative_horizontal_fundamental_zero (ψ : SmoothAction D G E M)
    (A : ConnectionForms ψ) (p : M) (X : D) (v : E) (hv : A.1 p v = 0) :
    exteriorDerivative A.1 p ![v,ψ.fundamental X p] = 0 := by
  let B := exteriorDerivative A.1 p
  let u : E := ψ.fundamental X p
  have h : B ![u,v] = 0 := exteriorDerivative_fundamental_horizontal_zero ψ A p X v hv
  have he : (![u,v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v,u] := by
    funext i; fin_cases i <;> simp
  have hh := B.map_swap ![u,v] (show (0 : Fin 2) ≠ 1 by decide)
  rw [he] at hh
  change B ![v,u] = - B ![u,v] at hh
  rw [h,neg_zero] at hh
  exact hh


theorem curvature_affineLine_hasDerivAt_horizontal (ψ : SmoothAction D G E M)
    (A : ConnectionForms ψ) (a : differenceForms ψ) (p : M) (u v : E) :
    let H := horizontalProjection ψ A.val p
    HasDerivAt (fun t : ℝ => curvature ψ (curvatureConnectionLine ψ A a t).val p ![u,v])
      (exteriorDerivative a.val p ![H u,H v]) 0 := by
  let H := horizontalProjection ψ A.val p
  have hh (w : E) : A.1 p (H w) = 0 :=
    DFunLike.congr_fun (connectionForm_comp_horizontal_eq_zero ψ A p) w
  let N := -((fundamentalCLM ψ p).comp (show E →L[ℝ] D from a.val p))
  have hn (w : E) : N w = ψ.fundamental (-(show D from a.val p w)) p := by
    change -(fundamentalCLM ψ p (a.val p w)) = fundamentalCLM ψ p (-(show D from a.val p w))
    rw [map_neg]
  have h₁ : exteriorDerivative A.val p ![N u,H v] = 0 := by
    rw [hn u]
    exact exteriorDerivative_fundamental_horizontal_zero ψ A p _ _ (hh v)
  have h₂ : exteriorDerivative A.val p ![H u,N v] = 0 := by
    rw [hn v]
    exact exteriorDerivative_horizontal_fundamental_zero ψ A p _ _ (hh u)
  have hd := curvature_affineLine_hasDerivAt_zero ψ A a p u v
  change HasDerivAt _ (exteriorDerivative a.val p ![H u,H v] +
    exteriorDerivative A.val p ![N u,H v] + exteriorDerivative A.val p ![H u,N v]) 0 at hd
  rw [h₁,h₂,add_zero,add_zero] at hd
  exact hd

#print axioms exteriorDerivative_horizontal_fundamental_zero
#print axioms curvature_affineLine_hasDerivAt_horizontal
end CannasHarness.Smooth.Ch25Curvature
