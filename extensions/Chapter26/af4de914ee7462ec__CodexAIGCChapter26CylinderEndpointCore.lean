import CannasHarness.CodexAIGCChapter26GlobalCylinderCore

/-! §26.2 PDF173:b007 prerequisite: the chart-free homotopy primitive differentiates
to the actual endpoint pullback difference for each smooth closed positive-degree form. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch26InvariantExtension

section Pullback
variable {X E M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IX" => 𝓘(ℝ,X)
local notation "IE" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a closed native form along an actual smooth Euclidean germ gives a
closed coefficient field at its center. -/
theorem euclideanPullback_extDeriv_zero {k : ℕ} (α : Form E M k) (hα : α.IsSmooth)
    (hc : α.IsClosed) {f : X → M} {x : X} (hf : ContMDiffAt IX IE ∞ f x)
    (hF : ∀ᶠ z in 𝓝 x, ContMDiffAt IX IE ∞ f z) :
    extDeriv (nativeEuclideanPullback f α) x = 0 := by
  let c := chartAt E (f x)
  let l := c ∘ f
  have hx : f x ∈ c.source := mem_chart_source E (f x)
  have he : ∀ᶠ z in 𝓝 x, f z ∈ c.source :=
    hf.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)
  have hl (z : X) (hs : f z ∈ c.source) (hz : ContMDiffAt IX IE ∞ f z) :
      ContDiffAt ℝ ∞ l z :=
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x)) hs).comp z hz).contDiffAt
  have H : (nativeEuclideanPullback f α) =ᶠ[𝓝 x] fun z =>
      (Form.inChart α (f x) (l z)).compContinuousLinearMap (fderiv ℝ l z) := by
    filter_upwards [hF,he] with z hz hsz
    have hlocal : c.symm ∘ l =ᶠ[𝓝 z] f := by
      filter_upwards [hz.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hsz)] with q hq
      exact c.left_inv hq
    have hg : MDifferentiableAt IE IE c.symm (l z) :=
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x))
        (c.map_source hsz) : ContMDiffAt IE IE ∞ c.symm (l z)).mdifferentiableAt (by simp)
    have hD := hlocal.mfderiv_eq (I := IX) (I' := IE)
    rw [mfderiv_comp z hg ((hl z hsz hz).differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv] at hD
    apply ContinuousAlternatingMap.ext
    intro v
    have hq : c.symm (l z) = f z := c.left_inv hsz
    have hvec := congrArg (fun A : X →L[ℝ] E => fun i => A (v i)) hD
    exact (congrArg₂ (fun p : M => fun w : Fin k → E => α p w) hq hvec).symm
  have ht : l x ∈ c.target := c.map_source hx
  have ha := ((hα (f x) (l x) ht).contDiffAt
    (c.open_target.mem_nhds ht)).differentiableAt (by simp)
  have hzero := hc (f x) (l x) ht
  unfold extDerivWithin at hzero
  rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds ht)] at hzero
  have h2 : ContDiffAt ℝ 2 l x := (hl x hx hf).of_le (by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  rw [H.extDeriv_eq, extDeriv_pullback ha h2 (by simp)]
  change (extDeriv (Form.inChart α (f x)) (l x)).compContinuousLinearMap _ = 0
  unfold extDeriv
  rw [hzero]
  rfl
end Pullback

section Cylinder
variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ,D) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E))
local notation "IX" => 𝓘(ℝ,ℝ × E)

omit [IsManifold 𝓘(ℝ,D) ∞ N] in
private theorem endpoint_chartCylinder_map_smoothAt (H : ℝ × M → N) (hH : ContMDiff IC ID ∞ H)
    (p : M) (t : ℝ) {y : E} (hy : y ∈ (chartAt E p).target) :
    ContMDiffAt IX ID ∞ (fun z : ℝ × E => H (z.1,(chartAt E p).symm z.2)) (t,y) := by
  let e := chartAt E p
  have hJ : ContMDiffAt IX IC ∞ (fun z : ℝ × E => (z.1,e.symm z.2)) (t,y) :=
    ((ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffAt.contMDiffAt).prodMk
      ((contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy).comp
        (t,y) (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt.contMDiffAt)
  exact hH.contMDiffAt.comp (t,y) hJ

omit [IsManifold 𝓘(ℝ,D) ∞ N] in
private theorem endpoint_chartCylinder_map_deriv (H : ℝ × M → N) (hH : ContMDiff IC ID ∞ H)
    (p : M) (t : ℝ) {y : E} (hy : y ∈ (chartAt E p).target) :
    let e := chartAt E p
    let S : E →L[ℝ] E := mfderiv IE IE e.symm y
    (show ℝ × E →L[ℝ] D from mfderiv IX ID (fun z : ℝ × E => H (z.1,e.symm z.2)) (t,y)) =
      (mfderiv IC ID H (t,e.symm y)).comp ((ContinuousLinearMap.id ℝ ℝ).prodMap S) := by
  let e := chartAt E p
  let J : ℝ × E → ℝ × M := Prod.map id e.symm
  let S : E →L[ℝ] E := mfderiv IE IE e.symm y
  have he := (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy :
    ContMDiffAt IE IE ∞ e.symm y).mdifferentiableAt (by simp)
  have hJ : MDifferentiableAt ((IR).prod IE) IC J (t,y) :=
    mdifferentiableAt_id.prodMap he
  have hd := mfderiv_prodMap (p := (t,y)) (mdifferentiableAt_id (I := IR)) he
  change (mfderiv ((IR).prod IE) IC J (t,y) : ℝ × E →L[ℝ] ℝ × E) =
    (mfderiv IR IR id t).prodMap S at hd
  rw [mfderiv_id] at hd
  have h := mfderiv_comp (t,y) (hH.mdifferentiableAt (by simp)) hJ
  rw [hd] at h
  change (mfderiv IX ID (H ∘ J) (t,y) : ℝ × E →L[ℝ] D) =
    (mfderiv IC ID H (t,e.symm y)).comp ((ContinuousLinearMap.id ℝ ℝ).prodMap S)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h

private theorem endpoint_inverseChart_center (p : M) :
    (show E →L[ℝ] E from mfderiv IE IE (chartAt E p).symm (chartAt E p p)) =
      ContinuousLinearMap.id ℝ E := by
  let S : E →L[ℝ] E := mfderiv IE IE (chartAt E p).symm (chartAt E p p)
  let T : E →L[ℝ] E := mfderiv IE IE (chartAt E p) p
  have h := (mdifferentiable_chart (I := IE) p).symm_comp_deriv (mem_chart_source E p)
  change S.comp T = ContinuousLinearMap.id ℝ E at h
  have he : (⇑(extChartAt IE p) : M → E) = chartAt E p := by rw [extChartAt_coe]; rfl
  have hT : T = ContinuousLinearMap.id ℝ E := by
    change (mfderiv IE IE (chartAt E p) p : E →L[ℝ] E) = _
    rw [← he,mfderiv_extChartAt_self]
    rfl
  rwa [hT,ContinuousLinearMap.comp_id] at h

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold 𝓘(ℝ,D) ∞ N] in
/-- At a spatial chart center the horizontal slice equals the intrinsic
pullback by the actual time-`t` map. -/
theorem chartCylinderHorizontal_center {k : ℕ} (H : ℝ × M → N)
    (hH : ContMDiff IC ID ∞ H) (α : Form D N k) (p : M) (t : ℝ) :
    cylinderHorizontal (chartCylinderPullback H α p) t (chartAt E p p) =
      (Form.pullback (E := E) (F := D) (fun q => H (t,q)) α) p := by
  let e := chartAt E p
  let y := e p
  have hy : y ∈ e.target := e.map_source (mem_chart_source E p)
  have h := endpoint_chartCylinder_map_deriv H hH p t hy
  let f : ℝ × E → N := fun z => H (z.1,e.symm z.2)
  change (mfderiv IX ID f (t,y) : ℝ × E →L[ℝ] D) =
    (mfderiv IC ID H (t,e.symm y)).comp ((ContinuousLinearMap.id ℝ ℝ).prodMap
      (show E →L[ℝ] E from mfderiv IE IE e.symm y)) at h
  rw [endpoint_inverseChart_center (E := E) p, e.left_inv (mem_chart_source E p)] at h
  let J : M → ℝ × M := fun q => (t,q)
  have hJ : MDifferentiableAt IE IC J p := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hj : (mfderiv IE IC J p : E →L[ℝ] ℝ × E) = ContinuousLinearMap.inr ℝ ℝ E := by
    change (mfderiv IE IC (fun q : M => (t,id q)) p : E →L[ℝ] ℝ × E) = _
    rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const, mfderiv_id]
    rfl
  have hS := mfderiv_comp p (hH.mdifferentiableAt (by simp)) hJ
  rw [hj] at hS
  apply ContinuousAlternatingMap.ext
  intro v
  change (α (H (t,e.symm y))) (fun i => mfderiv IX ID
      (fun z : ℝ × E => H (z.1,e.symm z.2)) (t,y) (0,v i)) =
    (α (H (t,p))) (fun i => mfderiv IE ID (H ∘ J) p (v i))
  rw [e.left_inv (mem_chart_source E p), h, hS]
  rfl

/-- The intrinsic exterior derivative of the actual smooth cylinder primitive
equals the difference of endpoint pullbacks, in every positive degree. -/
theorem manifoldCylinderPrimitive_endpoint [FiniteDimensional ℝ E] {k : ℕ}
    (H : ℝ × M → N) (hH : ContMDiff IC ID ∞ H)
    (α : Form D N (k+1)) (hα : α.IsSmooth) (hc : α.IsClosed) (a b : ℝ) :
    (manifoldCylinderPrimitive (E := E) H α a b).exteriorDerivative =
      Form.pullback (E := E) (F := D) (fun q => H (b,q)) α -
        Form.pullback (E := E) (F := D) (fun q => H (a,q)) α := by
  funext p
  let e := chartAt E p
  let y := e p
  let A := chartCylinderPullback (E := E) H α p
  let B := manifoldCylinderPrimitive (E := E) H α a b
  have hy : y ∈ e.target := e.map_source (mem_chart_source E p)
  have hz (t : ℝ) : extDeriv A (t,y) = 0 := by
    have hnear : ∀ᶠ z : ℝ × E in 𝓝 (t,y), z.2 ∈ e.target :=
      continuous_snd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hy)
    exact euclideanPullback_extDeriv_zero (X := ℝ × E) α hα hc
      (endpoint_chartCylinder_map_smoothAt H hH p t hy)
      (hnear.mono fun z hz => endpoint_chartCylinder_map_smoothAt H hH p z.1 hz)
  have hh := cylinder_closed_local_endpoint_difference e.open_target A
    (chartCylinderPullback_smoothOn H hH α hα p) a b hy hz
  have he : Form.inChart B p =ᶠ[𝓝 y] (fun z => ∫ t in a..b, cylinderVertical A t z) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact manifoldCylinderPrimitive_inChart H hH α hα a b p hz
  have hd : extDerivWithin (Form.inChart B p) e.target y = extDeriv (Form.inChart B p) y := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds hy)]
  have hc' : (mfderiv IE IE e p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
    have he' : (⇑(extChartAt IE p) : M → E) = e := by rw [extChartAt_coe]; rfl
    rw [← he', mfderiv_extChartAt_self]
    rfl
  change (extDerivWithin (Form.inChart B p) e.target y).compContinuousLinearMap
      (mfderiv IE IE e p) = _
  rw [hd, he.extDeriv_eq, hh, hc']
  change cylinderHorizontal A b y - cylinderHorizontal A a y = _
  change cylinderHorizontal (chartCylinderPullback H α p) b (chartAt E p p) -
    cylinderHorizontal (chartCylinderPullback H α p) a (chartAt E p p) = _
  rw [chartCylinderHorizontal_center H hH α p b, chartCylinderHorizontal_center H hH α p a]
  rfl

#print axioms euclideanPullback_extDeriv_zero
#print axioms chartCylinderHorizontal_center
#print axioms manifoldCylinderPrimitive_endpoint
end Cylinder
end CannasHarness.Smooth.Ch26InvariantExtension
