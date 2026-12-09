import CannasHarness.CodexAIGCUnnumbered26ComomentStatement
import CannasHarness.CodexAIGCChapter25MixedVanishing
import CannasHarness.CodexAIGCUnnumbered26InverseContraction

/-! §26.1 PDF172:b011–012: the native infinitesimal generators of a
smooth symplectic action have actual smooth symplectic representatives. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch26Comoment
open Ch25Curvature Ch25GaugeAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiating the actual evaluated coordinate pullback of a two-form. -/
theorem localFlow_pullbackTwo_hasDerivAt (h : ℝ × E → E) (x u v : E)
    (hh : ContDiffAt ℝ ∞ h (0,x)) (h0 : (fun z => h (0,z)) =ᶠ[𝓝 x] id)
    (A : E → E [⋀^Fin 2]→L[ℝ] ℝ) (hA : DifferentiableAt ℝ A x) :
    HasDerivAt (fun t : ℝ => A (h (t,x)) ![fderiv ℝ h (t,x) (0,u),fderiv ℝ h (t,x) (0,v)])
      (fderiv ℝ A x (localFlowVelocity h x) ![u,v] +
        A x ![fderiv ℝ (localFlowVelocity h) x u,v] +
        A x ![u,fderiv ℝ (localFlowVelocity h) x v]) 0 := by
  have hx : h (0,x) = x := h0.eq_of_nhds
  have hp : HasDerivAt (fun t : ℝ => (t,x)) ((1,0) : ℝ × E) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ x)
  have hh' : HasDerivAt (fun t : ℝ => h (t,x)) (localFlowVelocity h x) 0 :=
    (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hhA : HasDerivAt (fun t : ℝ => A (h (t,x)))
      (fderiv ℝ A x (localFlowVelocity h x)) 0 := by
    have hAx : HasFDerivAt A (fderiv ℝ A x) (h (0,x)) := by rw [hx]; exact hA.hasFDerivAt
    exact hAx.comp_hasDerivAt 0 hh'
  have hslice : HasFDerivAt (fun z => h (0,z))
      ((fderiv ℝ h (0,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    (hh.differentiableAt (by simp)).hasFDerivAt.comp x (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt
  have hd0 (z : E) : fderiv ℝ h (0,x) (0,z) = z := by
    have hF := (hslice.congr_of_eventuallyEq h0.symm).unique (hasFDerivAt_id x)
    exact DFunLike.congr_fun hF z
  let B : ℝ → E [⋀^Fin 2]→L[ℝ] ℝ := fun t => A (h (t,x))
  let U : ℝ → E := fun t => fderiv ℝ h (t,x) (0,u)
  let V : ℝ → E := fun t => fderiv ℝ h (t,x) (0,v)
  let g : Fin 2 → ℝ → E := ![U,V]
  have hU := localFlow_spatialDerivative_hasDerivAt h x u hh
  have hV := localFlow_spatialDerivative_hasDerivAt h x v hh
  have hg : ∀ i, DifferentiableAt ℝ (g i) 0 := by
    intro i; fin_cases i
    · exact hU.differentiableAt
    · exact hV.differentiableAt
  let J : ℝ → ℝ := fun t => B t (g · t)
  have hJ : DifferentiableAt ℝ J 0 :=
    (hhA.hasFDerivAt.continuousAlternatingMap_apply
      (fun i => (hg i).hasFDerivAt)).differentiableAt
  have H := fderiv_continuousAlternatingMap_apply_apply (f := B) hhA.differentiableAt hg 1
  change fderiv ℝ J 0 1 = _ at H
  rw [Fin.sum_univ_two] at H
  have hs (t : ℝ) : (g · t) = ![U t,V t] := by ext i; fin_cases i <;> rfl
  have h0' : Function.update (g · (0:ℝ)) (0 : Fin 2) (fderiv ℝ (g 0) 0 1) =
      ![fderiv ℝ U 0 1,V 0] := by
    rw [hs]
    ext i; fin_cases i <;> simp [g,Function.update]
  have h1' : Function.update (g · (0:ℝ)) (1 : Fin 2) (fderiv ℝ (g 1) 0 1) =
      ![U 0,fderiv ℝ V 0 1] := by
    rw [hs]
    ext i; fin_cases i <;> simp [g,Function.update]
  rw [h0',h1',hs] at H
  rw [show U 0 = u from hd0 u,show V 0 = v from hd0 v,
    show B 0 = A x from congrArg A hx,
    show fderiv ℝ B 0 = _ from hhA.hasFDerivAt.fderiv,
    show fderiv ℝ U 0 = _ from hU.hasFDerivAt.fderiv,
    show fderiv ℝ V 0 = _ from hV.hasFDerivAt.fderiv] at H
  simp only [ContinuousLinearMap.toSpanSingleton_apply,one_smul,← add_assoc] at H
  have hEq : J = fun t => A (h (t,x)) ![fderiv ℝ h (t,x) (0,u),fderiv ℝ h (t,x) (0,v)] := by
    funext t
    change B t (g · t) = _
    rw [hs]
  rw [← hEq,← H]
  exact hJ.hasDerivAt

#print axioms localFlow_pullbackTwo_hasDerivAt
private theorem ext_two
    (a : E → E [⋀^Fin 2]→L[ℝ] ℝ) {x : E}
    (ha : DifferentiableAt ℝ a x) (u v w : E) :
    extDeriv a x ![u,v,w] =
      fderiv ℝ a x u ![v,w] - fderiv ℝ a x v ![u,w] +
        fderiv ℝ a x w ![u,v] := by
  rw [extDeriv_apply ha, Fin.sum_univ_three]
  have h1 : (1 : Fin 3).removeNth ![u,v,w] = ![u,w] := by ext k; fin_cases k <;> rfl
  have h2 : (2 : Fin 3).removeNth ![u,v,w] = ![u,v] := by ext k; fin_cases k <;> rfl
  simp [h1,h2,fderiv_continuousAlternatingMap_apply_const_apply ha]
  ring

private theorem ext_one
    (a : E → E [⋀^Fin 1]→L[ℝ] ℝ) {x : E}
    (ha : DifferentiableAt ℝ a x) (u v : E) :
    extDeriv a x ![u,v] = fderiv ℝ a x u ![v] - fderiv ℝ a x v ![u] := by
  rw [extDeriv_apply ha, Fin.sum_univ_two]
  have h1 : (1 : Fin 2).removeNth ![u,v] = ![u] := by ext k; fin_cases k; rfl
  simp [h1,fderiv_continuousAlternatingMap_apply_const_apply ha]
  ring

private theorem pair_skew (a : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    a ![v,u] = - a ![u,v] := by
  have h := a.toAlternatingMap.map_swap (v := ![u,v]) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have he : ![u,v] ∘ (Equiv.swap (0 : Fin 2) 1) = ![v,u] := by
    ext i; fin_cases i <;> simp
  rw [he] at h
  exact h

private theorem pair_derivative
    (a : E → E [⋀^Fin 2]→L[ℝ] ℝ) (X Y : E → E) {x : E}
    (ha : DifferentiableAt ℝ a x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (v : E) :
    fderiv ℝ (fun y => a y ![X y,Y y]) x v =
      fderiv ℝ a x v ![X x,Y x] +
      a x ![fderiv ℝ X x v,Y x] + a x ![X x,fderiv ℝ Y x v] := by
  let g : Fin 2 → E → E := ![X,Y]
  have hg : ∀ i, DifferentiableAt ℝ (g i) x := by
    intro i; fin_cases i
    · exact hX
    · exact hY
  have h := fderiv_continuousAlternatingMap_apply_apply ha hg v
  rw [Fin.sum_univ_two] at h
  have h0 : Function.update (g · x) (0 : Fin 2) (fderiv ℝ (g 0) x v) =
      ![fderiv ℝ X x v,Y x] := by
    ext i; fin_cases i <;> simp [g, Function.update]
  have h1 : Function.update (g · x) (1 : Fin 2) (fderiv ℝ (g 1) x v) =
      ![X x,fderiv ℝ Y x v] := by
    ext i; fin_cases i <;> simp [g, Function.update]
  rw [h0,h1] at h
  have he (y : E) : (g · y) = ![X y,Y y] := by ext i; fin_cases i <;> rfl
  simpa only [he, ← add_assoc] using h

/-- In a symplectic chart, the closedness obstruction to the
infinitesimal generator's contraction is exactly the pullback derivative. -/
theorem localFlow_closedTwo_Cartan_hasDerivAt (h : ℝ × E → E) (x u v : E)
    (hh : ContDiffAt ℝ ∞ h (0,x)) (h0 : (fun z => h (0,z)) =ᶠ[𝓝 x] id)
    (A : E → E [⋀^Fin 2]→L[ℝ] ℝ) (hA : DifferentiableAt ℝ A x)
    (hz : extDeriv A x = 0) :
    HasDerivAt (fun t : ℝ => A (h (t,x)) ![fderiv ℝ h (t,x) (0,u),fderiv ℝ h (t,x) (0,v)])
      (extDeriv (fun z => (A z).curryLeft (localFlowVelocity h z)) x ![u,v]) 0 := by
  let X := localFlowVelocity h
  let B := fun z => (A z).curryLeft (X z)
  have hX : DifferentiableAt ℝ X x := by
    let ev : ((ℝ × E) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ((1,0) : ℝ × E)
    have hs : DifferentiableAt ℝ (fun z : E => fderiv ℝ h (0,z)) x :=
      ((hh.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).comp x
        (ContinuousLinearMap.inr ℝ ℝ E).differentiableAt
    exact ev.differentiableAt.comp x hs
  have hB : DifferentiableAt ℝ B x := by
    let C : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).toContinuousLinearMap
    have hC : DifferentiableAt ℝ (fun a : E [⋀^Fin 2]→L[ℝ] ℝ => C a) (A x) :=
      ContinuousLinearMap.differentiableAt (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ] ℝ)
        (F := E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) C
    have hcomp : DifferentiableAt ℝ (fun z => C (A z)) x :=
      DifferentiableAt.comp (G := E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) x hC hA
    exact hcomp.clm_apply hX
  have hdiffB := ext_one B hB u v
  rw [← fderiv_continuousAlternatingMap_apply_const_apply hB,
    ← fderiv_continuousAlternatingMap_apply_const_apply hB] at hdiffB
  change extDeriv B x ![u,v] =
    fderiv ℝ (fun y => A y ![X y,v]) x u - fderiv ℝ (fun y => A y ![X y,u]) x v at hdiffB
  rw [pair_derivative A X (fun _ => v) hA hX (differentiableAt_const _),
    pair_derivative A X (fun _ => u) hA hX (differentiableAt_const _)] at hdiffB
  have hz0 (a : E) : A x ![a,0] = 0 :=
    (A x).map_coord_zero (1 : Fin 2) (show (![a,0] : Fin 2 → E) 1 = 0 from rfl)
  have hc (c : E) : fderiv ℝ (fun _ : E => c) x = 0 := (hasFDerivAt_const c x).fderiv
  simp only [hc,zero_apply,hz0,add_zero] at hdiffB
  have hclosed := ext_two A hA (X x) u v
  rw [hz] at hclosed
  change (0 : ℝ) = _ at hclosed
  have he : extDeriv B x ![u,v] =
      fderiv ℝ A x (X x) ![u,v] + A x ![fderiv ℝ X x u,v] + A x ![u,fderiv ℝ X x v] := by
    rw [pair_skew (A x) u (fderiv ℝ X x v)] at hdiffB
    linarith
  change HasDerivAt _ (extDeriv B x ![u,v]) 0
  rw [he]
  exact localFlow_pullbackTwo_hasDerivAt h x u v hh h0 A hA

#print axioms localFlow_closedTwo_Cartan_hasDerivAt

variable {D G M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual infinitesimal generator is a smooth native tangent section,
independently of whether the action is symplectic. -/
def smoothFundamentalField (ψ : SmoothAction D G E M) (X : D) : SmoothVectorField E M where
  atPoint := ψ.fundamental X
  smooth := by
    intro p
    let e := chartAt E p
    let τ := trivializationAt E (TangentSpace 𝓘(ℝ,E)) p
    let σ : M → TangentBundle 𝓘(ℝ,E) M := fun q => ⟨q,ψ.fundamental X q⟩
    have hp : p ∈ e.source := mem_chart_source E p
    have hmaps : MapsTo σ e.source τ.source := by
      intro q hq
      change σ q ∈ (trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).source
      rw [TangentBundle.trivializationAt_source]
      exact hq
    have hcoords : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun q => (τ (σ q)).2) e.source := by
      have hC : ContDiffOn ℝ ∞ (fun z => fundamentalInChart ψ p z X) e.target :=
        (fundamentalInChart_smooth ψ p).clm_apply contDiffOn_const
      have h := hC.contMDiffOn.comp (contMDiffOn_chart (I := 𝓘(ℝ,E))) e.mapsTo
      refine h.congr ?_
      intro q hq
      rw [tangentTrivialization_snd_eq_chartDerivative p q hq]
      let d : M → E →L[ℝ] E := fun q => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
      let W : M → E := ψ.fundamental X
      change d q (W q) = d (e.symm (e q)) (W (e.symm (e q)))
      rw [e.left_inv hq]
    exact (((Bundle.Trivialization.contMDiffOn_iff (e := τ) hmaps).mpr
      ⟨contMDiff_id.contMDiffOn,hcoords⟩).contMDiffAt (e.open_source.mem_nhds hp))

private theorem fundamentalTwo_pullback_eventually (ψ : SmoothAction D G E M)
    (w0 : SymplecticForm E M) (hw0 : ψ.IsSymplectic w0) (p : M) (X : D)
    {y : E} (hy : y ∈ (chartAt E p).target) (u v : E) :
    let h := principalCartanFamily ψ p X
    let A := Form.inChart w0.form p
    (fun t : ℝ => A (h (t,y)) ![fderiv ℝ h (t,y) (0,u),fderiv ℝ h (t,y) (0,v)]) =ᶠ[𝓝 0]
      (fun _ => A y ![u,v]) := by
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
  have hv (a : E) : de (df (di a)) = fderiv ℝ h (t,y) (0,a) :=
    DFunLike.congr_fun (hce.symm.trans hder) a
  change Form.inChart w0.form p (e w) ![fderiv ℝ h (t,y) (0,u),fderiv ℝ h (t,y) (0,v)] = _
  rw [← hv u, ← hv v]
  let S : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e w)
  have hInv (a : E) : S (de a) = a :=
    DFunLike.congr_fun (Ch15ChartNaturality.chartInverse_forwardDeriv p w ht) a
  have hpw : e.symm (e w) = w := e.left_inv ht
  let W : M → E [⋀^Fin 2]→L[ℝ] ℝ := fun q => w0.form q
  have hvec (L : E →L[ℝ] E) (a b : E) :
      (fun i : Fin 2 => L (![a,b] i)) = ![L a,L b] := by
    ext i; fin_cases i <;> rfl
  change W (e.symm (e w)) (fun i => S (![de (df (di u)),de (df (di v))] i)) =
    W z (fun i => di (![u,v] i))
  rw [hvec,hvec,hInv,hInv,hpw]
  have hpres := congrArg (fun a : Form E M 2 => a z ![di u,di v]) (hw0 g)
  change W w (fun i => df (![di u,di v] i)) = W z ![di u,di v] at hpres
  rwa [hvec] at hpres

#print axioms smoothFundamentalField

private theorem flow_contraction_matches (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (p : M) (X : D) {y : E}
    (hy : y ∈ (chartAt E p).target) :
    (Form.inChart w.form p y).curryLeft (localFlowVelocity (principalCartanFamily ψ p X) y) =
      Form.inChart (Form.contract w.form (ψ.fundamental X)) p y := by
  rw [principalCartanFamily_velocity ψ p X hy]
  let e := chartAt E p
  let q := e.symm y
  let D' : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
  let S : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form q
  let U : E := ψ.fundamental X q
  have he := mdifferentiable_chart (I := 𝓘(ℝ,E)) p
  have hInv : S.comp D' = ContinuousLinearMap.id ℝ E := by
    have h0 := he.symm_comp_deriv (e.map_target hy)
    let Sf : E → E →L[ℝ] E := fun z => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z
    have h1 : Sf (e q) = S := congrArg Sf (e.right_inv hy)
    exact (congrArg (fun L : E →L[ℝ] E => L.comp D') h1).symm.trans h0
  have hv : S (D' U) = U := DFunLike.congr_fun hInv U
  change (W.compContinuousLinearMap S).curryLeft (D' U) = (W.curryLeft U).compContinuousLinearMap S
  rw [ContinuousAlternatingMap.curryLeft_compContinuousLinearMap,hv]

/-- The native fundamental vector field of a genuine smooth symplectic
action has closed contraction with the actual symplectic form. -/
theorem fundamentalSymplectic_native (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) (X : D) :
    IsSymplecticVectorField w (smoothFundamentalField ψ X) := by
  intro p y hy
  let e := chartAt E p
  let A := Form.inChart w.form p
  let h := principalCartanFamily ψ p X
  let B := fun z => (A z).curryLeft (localFlowVelocity h z)
  have hn := e.open_target.mem_nhds hy
  have h0 : (fun z => h (0,z)) =ᶠ[𝓝 y] id :=
    eventuallyEq_of_mem hn (fun _ hz => principalCartanFamily_zero ψ p X hz)
  have hB : B =ᶠ[𝓝 y] Form.inChart (Form.contract w.form (ψ.fundamental X)) p :=
    eventuallyEq_of_mem hn (fun _ hz => flow_contraction_matches ψ w p X hz)
  have hz : extDeriv A y = 0 := by
    have hw := w.isSymplectic.2.1 p y hy
    unfold extDerivWithin at hw
    rwa [fderivWithin_of_mem_nhds hn] at hw
  have hd (u v : E) : extDeriv B y ![u,v] = 0 := by
    have hf := localFlow_closedTwo_Cartan_hasDerivAt h y u v
      (principalCartanFamily_smoothAt ψ p X hy) h0 A
      (((w.isSymplectic.1 p y hy).contDiffAt hn).differentiableAt (by simp)) hz
    have he := fundamentalTwo_pullback_eventually ψ w hψ p X hy u v
    have hconst : HasDerivAt (fun _ : ℝ => A y ![u,v]) 0 0 := hasDerivAt_const _ _
    exact hf.unique (hconst.congr_of_eventuallyEq he)
  change extDerivWithin (Form.inChart (Form.contract w.form (ψ.fundamental X)) p) e.target y = 0
  have hclose : extDeriv B y = 0 := by
    ext v
    have hvec : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hvec]
    exact hd (v 0) (v 1)
  rw [hB.extDeriv_eq] at hclose
  unfold extDerivWithin
  rw [fderivWithin_of_mem_nhds hn]
  exact hclose


/-- The literal statement already indexed from PDF172:b012. -/
theorem fundamentalSymplectic_verified (ψ : SmoothAction D G E M) (w : SymplecticForm E M) :
    fundamentalSymplecticStatement ψ w := by
  intro hψ X
  exact ⟨smoothFundamentalField ψ X,rfl,fundamentalSymplectic_native ψ w hψ X⟩

#print axioms fundamentalSymplectic_native
#print axioms fundamentalSymplectic_verified
end CannasHarness.Smooth.Ch26Comoment
