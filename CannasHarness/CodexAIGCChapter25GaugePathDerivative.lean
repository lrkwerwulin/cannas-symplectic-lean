import CannasHarness.CodexAIGCChapter25GaugeCovariantDifferential

/-! §25.4, physical PDF167:b002–004: the actual native inverse gauge
pullback along a supplied jointly smooth gauge path. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction

variable {D G E M F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace F B]

def gaugeInverseChartFamily (ψ : SmoothAction D G E M) (π : M → B)
    (g : ℝ → GaugeTransformations ψ π) (p : M) (ty : ℝ × E) : E :=
  let e := chartAt E p
  e ((g ty.1).1.symm (e.symm ty.2))

omit [LieGroup 𝓘(ℝ,D) ∞ G] [TopologicalSpace B] in
private theorem gaugeInverseChartFamily_smoothAt (ψ : SmoothAction D G E M) (π : M → B)
    (g : ℝ → GaugeTransformations ψ π)
    (hG : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun tx : ℝ × M => (g tx.1).1.symm tx.2))
    (p : M) {t : ℝ} {y : E} (hy : y ∈ (chartAt E p).target)
    (hy' : (g t).1.symm ((chartAt E p).symm y) ∈ (chartAt E p).source) :
    ContDiffAt ℝ ∞ (gaugeInverseChartFamily ψ π g p) (t,y) := by
  let e := chartAt E p
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
  have hf : ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,ℝ) ∞ (Prod.fst : ℝ × E → ℝ) (t,y) :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffAt.contMDiffAt
  have hs : ContMDiffAt 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) ∞ (Prod.snd : ℝ × E → E) (t,y) :=
    (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt.contMDiffAt
  have hpair := hf.prodMk (hi.comp (t,y) hs)
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e ((g t).1.symm (e.symm y)) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy'
  exact (he.comp (t,y) (hG.contMDiffAt.comp (t,y) hpair)).contDiffAt

omit [LieGroup 𝓘(ℝ,D) ∞ G] [TopologicalSpace B] in
theorem gaugeInverseChartFamily_pullback_eventuallyEq
    (ψ : SmoothAction D G E M) (π : M → B)
    (g : ℝ → GaugeTransformations ψ π)
    (hG : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun tx : ℝ × M => (g tx.1).1.symm tx.2))
    (h0 : ∀ z : M, (g 0).1.symm z = z)
    (A : LieValuedOneForm E M D) (p : M) (v : E) :
    let h := gaugeInverseChartFamily ψ π g p
    let e := chartAt E p
    let w := (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p) v
    (fun t : ℝ => A.inChart p (h (t,e p)) (fderiv ℝ h (t,e p) (0,w))) =ᶠ[𝓝 0]
      (fun t => pullback (g t).1.symm A p v) := by
  let h := gaugeInverseChartFamily ψ π g p
  let e := chartAt E p
  let x := e p
  let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  let w := de v
  have hp : p ∈ e.source := mem_chart_source E p
  have hx : x ∈ e.target := e.map_source hp
  have hi₀ : e.symm x = p := e.left_inv hp
  have ht0 : (g 0).1.symm p ∈ e.source := by rw [h0]; exact hp
  have htC : ContinuousAt (fun t : ℝ => (g t).1.symm p) 0 :=
    hG.continuous.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [htC (e.open_source.mem_nhds ht0)] with t ht
  let f : M → M := (g t).1.symm
  let q := f p
  have hq : q ∈ e.source := ht
  let j : E → ℝ × E := fun z => (ContinuousLinearMap.inr ℝ ℝ E) z + (t,0)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt.add_const _
  have hjx : j x = (t,x) := by simp [j]
  have hh : DifferentiableAt ℝ h (j x) := by
    rw [hjx]
    exact (gaugeInverseChartFamily_smoothAt ψ π g hG p hx (by
      change f (e.symm x) ∈ e.source; rw [hi₀]; exact hq)).differentiableAt (by simp)
  have hder := (hh.hasFDerivAt.comp x hj).fderiv
  rw [hjx] at hder
  let i : E → M := e.symm
  let k : M → E := e
  have hslice : h ∘ j = k ∘ f ∘ i := by
    funext z
    simp [h, j, k, f, i, e, gaugeInverseChartFamily]
  rw [hslice] at hder
  have hi : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) i x :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i x).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) f (i x) :=
    (g t).1.symm.contMDiff.mdifferentiableAt (by simp)
  have hk : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) k ((f ∘ i) x) := by
    change MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) k (f (e.symm x))
    rw [hi₀]
    exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hq :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k q).mdifferentiableAt (by simp)
  let dk (z : M) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) k z
  let df (z : M) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f z
  let di (z : E) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) i z
  have hcf : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (f ∘ i) x) = (df (i x)).comp (di x) :=
    mfderiv_comp x hf hi
  have hck : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (k ∘ f ∘ i) x) =
      (dk (f (i x))).comp (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (f ∘ i) x) :=
    mfderiv_comp x hk (hf.comp x hi)
  rw [hcf, mfderiv_eq_fderiv] at hck
  have hv : dk (f (e.symm x)) (df (e.symm x) (di x (de v))) = fderiv ℝ h (t,x) (0,w) :=
    DFunLike.congr_fun (hck.symm.trans hder) w
  have hdv : di x (de v) = v :=
    DFunLike.congr_fun (Ch15ChartNaturality.chartInverse_forwardDeriv p p hp) v
  rw [hi₀, hdv] at hv
  have hhF : h (t,x) = e q := by change e (f (e.symm x)) = e (f p); rw [hi₀]
  change A.inChart p (h (t,x)) (fderiv ℝ h (t,x) (0,w)) = A q (df p v)
  rw [hhF, ← hv]
  have hInv : di (e q) (dk q (df p v)) = df p v :=
    DFunLike.congr_fun (Ch15ChartNaturality.chartInverse_forwardDeriv p q hq) (df p v)
  change A (e.symm (e q)) (di (e q) (dk q (df p v))) = _
  rw [hInv, e.left_inv hq]

#print axioms gaugeInverseChartFamily_pullback_eventuallyEq
omit [LieGroup 𝓘(ℝ,D) ∞ G] [TopologicalSpace B] in
private theorem gaugeInverseChartFamily_velocity (ψ : SmoothAction D G E M) (π : M → B)
    (g : ℝ → GaugeTransformations ψ π)
    (hG : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun tx : ℝ × M => (g tx.1).1.symm tx.2))
    (h0 : ∀ z : M, (g 0).1.symm z = z)
    (ξ : M → D) (hVel : ∀ z : M,
      (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => (g t).1.symm z) 0) 1 =
        -(show E from ψ.fundamental (ξ z) z))
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    localFlowVelocity (gaugeInverseChartFamily ψ π g p) y =
      -(fundamentalInChart ψ p y (ξ ((chartAt E p).symm y))) := by
  let e := chartAt E p
  let z := e.symm y
  let h := gaugeInverseChartFamily ψ π g p
  let j : ℝ → ℝ × E := fun t => (ContinuousLinearMap.inl ℝ ℝ E) t + (0,y)
  let K : ℝ → M := fun t => (g t).1.symm z
  have hj : HasFDerivAt j (ContinuousLinearMap.inl ℝ ℝ E) 0 :=
    (ContinuousLinearMap.inl ℝ ℝ E).hasFDerivAt.add_const _
  have hj0 : j 0 = (0,y) := by simp [j]
  have hk0 : K 0 = z := h0 z
  have hh : DifferentiableAt ℝ h (j 0) := by
    rw [hj0]
    exact (gaugeInverseChartFamily_smoothAt ψ π g hG p hy (by
      change K 0 ∈ e.source; rw [hk0]; exact e.map_target hy)).differentiableAt (by simp)
  have hder := (hh.hasFDerivAt.comp 0 hj).fderiv
  rw [hj0] at hder
  have hslice : h ∘ j = (e : M → E) ∘ K := by
    funext t
    simp [h,j,e,K,z,gaugeInverseChartFamily]
  rw [hslice] at hder
  have hK : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) K 0 :=
    (hG.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e (K 0) := by
    rw [hk0]
    exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) (e.map_target hy) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e z).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, mfderiv_comp 0 he hK] at hder
  let de (q : M) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
  let dK : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) K 0
  have hv : de (K 0) (dK 1) = fderiv ℝ h (0,y) (1,0) :=
    DFunLike.congr_fun hder (1 : ℝ)
  have hdz : dK 1 = -(show E from ψ.fundamental (ξ z) z) := hVel z
  rw [hk0, hdz, map_neg] at hv
  exact hv.symm

omit [TopologicalSpace B] in
/-- Exact inverse-pullback derivative of the genuine gauge action.
The actual inverse family and its native velocity are supplied; the
connection derivative is proved. -/
theorem gaugeInverse_pullback_hasDerivAt_zero
    (ψ : SmoothAction D G E M) (π : M → B)
    (g : ℝ → GaugeTransformations ψ π)
    (hG : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun tx : ℝ × M => (g tx.1).1.symm tx.2))
    (h0 : ∀ z : M, (g 0).1.symm z = z)
    (A : ConnectionForms ψ) (ξ : M → D)
    (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hVel : ∀ z : M,
      (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => (g t).1.symm z) 0) 1 =
        -(show E from ψ.fundamental (ξ z) z))
    (p : M) (v : E) :
    HasDerivAt (fun t : ℝ => pullback (g t).1.symm A.1 p v)
      (-(gaugeParameterCovariantDifferential ψ A ξ p v)) 0 := by
  let e := chartAt E p
  let x := e p
  let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm x
  let h := gaugeInverseChartFamily ψ π g p
  let Bc := lieFormInChart (lieOneAsForm A.1) p
  have hp : p ∈ e.source := mem_chart_source E p
  have hx : x ∈ e.target := e.map_source hp
  have hN := e.open_target.mem_nhds hx
  have hi₀ : e.symm x = p := e.left_inv hp
  have hi : di (de v) = v :=
    DFunLike.congr_fun (Ch15ChartNaturality.chartInverse_forwardDeriv p p hp) v
  have hh : ContDiffAt ℝ ∞ h (0,x) :=
    gaugeInverseChartFamily_smoothAt ψ π g hG p hx (by rw [h0,hi₀]; exact hp)
  have hid : (fun z => h (0,z)) =ᶠ[𝓝 x] id := by
    filter_upwards [hN] with z hz
    change e ((g 0).1.symm (e.symm z)) = z
    rw [h0,e.right_inv hz]
  have hcon :
      (fun z => A.1.inChart p z (localFlowVelocity h z)) =ᶠ[𝓝 x]
        (fun z => -ξ (e.symm z)) := by
    filter_upwards [hN] with z hz
    rw [gaugeInverseChartFamily_velocity ψ π g hG h0 ξ hVel p hz, map_neg]
    let q := e.symm z
    let dq : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
    let dI : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z
    let u : E := ψ.fundamental (ξ q) q
    have hs := Ch15ChartNaturality.chartInverse_forwardDeriv p q (e.map_target hz)
    change (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e q)).comp dq = _ at hs
    rw [show e q = z from e.right_inv hz] at hs
    have hu : dI (dq u) = u := DFunLike.congr_fun hs u
    change -A.1 q (dI (dq u)) = -ξ q
    rw [hu]; exact congrArg Neg.neg (A.2.vertical (ξ q) q)
  have dA : DifferentiableAt ℝ (A.1.inChart p) x :=
    ((A.2.smooth p).contDiffAt hN).differentiableAt (by simp)
  have hd := localFlow_pullbackOneForm_Cartan_hasDerivAt h x (de v) hh hid _ dA
  rw [hcon.fderiv_eq] at hd
  have hB : Bc = fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1)
      (A.1.inChart p z) := funext (lieOneInChart_eval A.1 p)
  rw [← hB] at hd
  have hv : localFlowVelocity h x = -(de (ψ.fundamental (ξ p) p)) := by
    rw [gaugeInverseChartFamily_velocity ψ π g hG h0 ξ hVel p hx]
    let d (q : M) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
    change -d (e.symm x) (fundamentalCLM ψ (e.symm x) (ξ (e.symm x))) = _
    rw [hi₀]
    rfl
  rw [hv] at hd
  let T := extDeriv Bc x
  let u : E := ψ.fundamental (ξ p) p
  have hT : T ![-de u,de v] = -exteriorDerivative A.1 p ![u,v] := by
    have hvec : (![-de u,de v] : Fin 2 → E) = Function.update ![de u,de v] 0 ((-1 : ℝ) • de u) := by
      funext i; fin_cases i <;> simp
    have hform : T ![de u,de v] = exteriorDerivative A.1 p ![u,v] := by
      change extDeriv Bc x ![de u,de v] =
        extDerivWithin (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1)
          (A.1.inChart p z)) e.target x (fun i : Fin 2 => de (![u,v] i))
      have he : (fun i : Fin 2 => de (![u,v] i)) = ![de u,de v] := by
        funext i; fin_cases i <;> rfl
      rw [he, ← hB]
      simp only [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds hN]
    rw [hvec, T.map_update_smul]
    have he : Function.update ![de u,de v] (0 : Fin 2) (de u) = ![de u,de v] := by
      funext i; fin_cases i <;> simp
    rw [he,hform,neg_one_smul]
  have hder :
      fderiv ℝ (fun z => -ξ (e.symm z)) x (de v) = -(show E →L[ℝ] D from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ p) v := by
    let i : E → M := e.symm
    let dξ (q : M) : E →L[ℝ] D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ q
    have hi' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) i x :=
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx :
        ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i x).mdifferentiableAt (by simp)
    have hchain : fderiv ℝ (ξ ∘ i) x = (dξ (e.symm x)).comp di := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x (hξ.mdifferentiableAt (by simp)) hi'
    change fderiv ℝ (-(ξ ∘ i)) x (de v) = -dξ p v
    rw [fderiv_neg, hchain, neg_apply, ContinuousLinearMap.comp_apply, hi, hi₀]
  change HasDerivAt _ (T ![-de u,de v] + fderiv ℝ (fun z => -ξ (e.symm z)) x (de v)) 0 at hd
  rw [hT,hder] at hd
  have hgerm := gaugeInverseChartFamily_pullback_eventuallyEq ψ π g hG h0 A.1 p v
  have hres := hd.congr_of_eventuallyEq hgerm.symm
  have hb := exteriorDerivative_fundamental_eq_adjointDifferential ψ A p (ξ p) v
  change exteriorDerivative A.1 p ![u,v] = connectionAdjointDifferential (G := G) (ξ p) (A.1 p v) at hb
  rw [hb, connectionAdjointDifferential_eq_lieBracketAtUnit] at hres
  let dξ : E →L[ℝ] D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D) ξ p
  have hskew : lieBracketAtUnit (G := G) (ξ p) (A.1 p v) =
      -lieBracketAtUnit (G := G) (A.1 p v) (ξ p) :=
    VectorField.mlieBracket_swap_apply
  rw [hskew, neg_neg] at hres
  change HasDerivAt _ (-(dξ v - connectionAdjointDifferential (G := G) (A.1 p v) (ξ p))) 0
  rw [connectionAdjointDifferential_eq_lieBracketAtUnit, neg_sub, sub_eq_add_neg]
  exact hres

#print axioms gaugeInverse_pullback_hasDerivAt_zero
end CannasHarness.Smooth.Ch25Curvature
