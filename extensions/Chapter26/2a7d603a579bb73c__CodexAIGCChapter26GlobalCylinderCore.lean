import CannasHarness.CodexAIGCChapter26CylinderIntegrationCore
import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! §26.2 PDF173:b007: native manifold cylinder primitive, evaluated on
literal tangent spaces, with the actual smooth chart representation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch26InvariantExtension

section Poly
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def globalCylinderAltCLM (k : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
  ({ toFun := ContinuousMultilinearMap.alternatization
     map_add' := map_add _
     map_smul' := by
       intro r f
       apply ContinuousAlternatingMap.ext
       intro v
       change ContinuousMultilinearMap.alternatization (r • f) v =
         r • ContinuousMultilinearMap.alternatization f v
       simp only [ContinuousMultilinearMap.alternatization_apply_apply,
        ContinuousMultilinearMap.smul_apply, Finset.smul_sum]
       apply Finset.sum_congr rfl
       intro sigma _
       exact smul_comm (Equiv.Perm.sign sigma) r (f (v ∘ sigma)) } :
      ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →ₗ[ℝ] E [⋀^Fin k]→L[ℝ] ℝ).mkContinuous
    k.factorial (by
      intro f
      change ‖ContinuousMultilinearMap.alternatization f‖ ≤ (k.factorial : ℝ) * ‖f‖
      rw [← ContinuousAlternatingMap.norm_toContinuousMultilinearMap,
        ContinuousMultilinearMap.alternatization_apply_toContinuousMultilinearMap]
      refine (norm_sum_le _ _).trans_eq ?_
      simp [norm_units_zsmul, ContinuousMultilinearMap.norm_domDomCongr, Fintype.card_perm])

private theorem globalCylinderAltCLM_of_alt {k : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    globalCylinderAltCLM k a.toContinuousMultilinearMap = (k.factorial : ℝ) • a := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change (ContinuousMultilinearMap.alternatization a.toContinuousMultilinearMap).toAlternatingMap =
    ((k.factorial : ℝ) • a).toAlternatingMap
  rw [ContinuousMultilinearMap.alternatization_apply_toAlternatingMap]
  have h := AlternatingMap.coe_alternatization a.toAlternatingMap
  change MultilinearMap.alternatization a.toContinuousMultilinearMap.toMultilinearMap = _ at h
  rw [h]
  ext v
  change (Fintype.card (Fin k)).factorial • a v = (k.factorial : ℝ) • a v
  simp [nsmul_eq_mul]

private theorem smooth_alternating_precomposition {k : ℕ} :
    ContDiff ℝ ∞ (fun P : (F [⋀^Fin k]→L[ℝ] ℝ) × (E →L[ℝ] F) =>
      P.1.compContinuousLinearMap P.2) := by
  let arg (P : (F [⋀^Fin k]→L[ℝ] ℝ) × (E →L[ℝ] F)) :=
    ((fun _ : Fin k => P.2), P.1.toContinuousMultilinearMap)
  let C : (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  have harg : ContDiff ℝ ∞ arg := (contDiff_pi.mpr fun _ => contDiff_snd).prodMk
    (C.contDiff.comp contDiff_fst)
  let B (P : (Fin k → E →L[ℝ] F) × ContinuousMultilinearMap ℝ (fun _ : Fin k => F) ℝ) :=
    P.2.compContinuousLinearMap P.1
  have hB : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.mpr fun x =>
    (ContinuousMultilinearMap.cpolynomialAt_uncurry_compContinuousLinearMap (q := x)).contDiffAt
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    (k.factorial : ℝ)⁻¹ • globalCylinderAltCLM k
  have h := L.contDiff.comp (hB.comp harg)
  have he : (L ∘ B ∘ arg) = fun P => P.1.compContinuousLinearMap P.2 := by
    funext P
    let v := P.1.compContinuousLinearMap P.2
    change (k.factorial : ℝ)⁻¹ • globalCylinderAltCLM k v.toContinuousMultilinearMap = v
    rw [globalCylinderAltCLM_of_alt, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast Nat.factorial_ne_zero k
  rwa [he] at h
end Poly

section Pullback
variable {X E M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IX" => 𝓘(ℝ,X)
local notation "IE" => 𝓘(ℝ,E)

/-- Pullback whose source is Euclidean, with a fixed Banach codomain of coefficients. -/
def nativeEuclideanPullback {k : ℕ} (f : X → M) (α : Form E M k) (z : X) :
    X [⋀^Fin k]→L[ℝ] ℝ :=
  let L : X →L[ℝ] E := mfderiv IX IE f z
  (α (f z)).compContinuousLinearMap L

set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary-degree smooth manifold form has smooth Euclidean
coefficients after pullback by a smooth germ. -/
theorem euclideanPullback_contDiffAt {k : ℕ} (α : Form E M k) (hα : α.IsSmooth)
    {f : X → M} {x : X} (hf : ContMDiffAt IX IE ∞ f x)
    (hF : ∀ᶠ z in 𝓝 x, ContMDiffAt IX IE ∞ f z) :
    ContDiffAt ℝ ∞ (nativeEuclideanPullback f α) x := by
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
  have hB : ContDiffAt ℝ ∞ (Form.inChart α (f x) ∘ l) x :=
    (((hα (f x)) (l x) (c.map_source hx)).contDiffAt
      (c.open_target.mem_nhds (c.map_source hx))).comp x (hl x hx hf)
  exact (smooth_alternating_precomposition.contDiffAt.comp x
    (hB.prodMk ((hl x hx hf).fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)))).congr_of_eventuallyEq H
end Pullback

#print axioms euclideanPullback_contDiffAt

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

/-- The time contraction of a pullback along an actual native homotopy. -/
def manifoldCylinderVertical {k : ℕ} (H : ℝ × M → N) (α : Form D N (k+1))
    (t : ℝ) (p : M) : E [⋀^Fin k]→L[ℝ] ℝ :=
  cylinderVertical (fun _ =>
    (α (H (t,p))).compContinuousLinearMap (mfderiv IC ID H (t,p))) t 0

/-- The chart-free Bochner integral, which defines a form on actual
native tangent fibers. -/
def manifoldCylinderPrimitive {k : ℕ} (H : ℝ × M → N) (α : Form D N (k+1))
    (a b : ℝ) : Form E M k :=
  fun p =>
    let B : E [⋀^Fin k]→L[ℝ] ℝ := ∫ t in a..b, manifoldCylinderVertical (E := E) H α t p
    B

/-- The actual pulled-back Euclidean cylinder form in a single spatial chart. -/
def chartCylinderPullback {k : ℕ} (H : ℝ × M → N) (α : Form D N k) (p : M)
    (z : ℝ × E) : (ℝ × E) [⋀^Fin k]→L[ℝ] ℝ :=
  nativeEuclideanPullback (fun z : ℝ × E => H (z.1,(chartAt E p).symm z.2)) α z

omit [IsManifold 𝓘(ℝ,D) ∞ N] in
private theorem chartCylinder_map_smoothAt (H : ℝ × M → N) (hH : ContMDiff IC ID ∞ H)
    (p : M) (t : ℝ) {y : E} (hy : y ∈ (chartAt E p).target) :
    ContMDiffAt IX ID ∞ (fun z : ℝ × E => H (z.1,(chartAt E p).symm z.2)) (t,y) := by
  let e := chartAt E p
  have hJ : ContMDiffAt IX IC ∞ (fun z : ℝ × E => (z.1,e.symm z.2)) (t,y) :=
    ((ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffAt.contMDiffAt).prodMk
      ((contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy).comp
        (t,y) (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt.contMDiffAt)
  exact hH.contMDiffAt.comp (t,y) hJ

theorem chartCylinderPullback_smoothOn {k : ℕ} (H : ℝ × M → N)
    (hH : ContMDiff IC ID ∞ H) (α : Form D N k) (hα : α.IsSmooth) (p : M) :
    ContDiffOn ℝ ∞ (chartCylinderPullback H α p) (univ ×ˢ (chartAt E p).target) := by
  rintro ⟨t,y⟩ hy
  have hnear : ∀ᶠ z : ℝ × E in 𝓝 (t,y), z.2 ∈ (chartAt E p).target :=
    continuous_snd.continuousAt.preimage_mem_nhds ((chartAt E p).open_target.mem_nhds hy.2)
  exact (euclideanPullback_contDiffAt α hα (chartCylinder_map_smoothAt H hH p t hy.2)
    (hnear.mono fun z hz => chartCylinder_map_smoothAt H hH p z.1 hz)).contDiffWithinAt

omit [IsManifold 𝓘(ℝ,D) ∞ N] in
private theorem chartCylinder_map_deriv (H : ℝ × M → N) (hH : ContMDiff IC ID ∞ H)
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

omit [IsManifold 𝓘(ℝ,D) ∞ N] in
/-- Exact time contraction transformation under every real spatial chart. -/
theorem chartCylinderVertical_eq_native {k : ℕ} (H : ℝ × M → N)
    (hH : ContMDiff IC ID ∞ H) (α : Form D N (k+1)) (p : M) (t : ℝ)
    {y : E} (hy : y ∈ (chartAt E p).target) :
    cylinderVertical (chartCylinderPullback H α p) t y =
      (manifoldCylinderVertical (E := E) H α t ((chartAt E p).symm y)).compContinuousLinearMap
        (show E →L[ℝ] E from mfderiv IE IE (chartAt E p).symm y) := by
  let e := chartAt E p
  let f : ℝ × E → N := fun z => H (z.1,e.symm z.2)
  let S : E →L[ℝ] E := mfderiv IE IE e.symm y
  let L : ℝ × E →L[ℝ] D := mfderiv IC ID H (t,e.symm y)
  have h := chartCylinder_map_deriv H hH p t hy
  change (mfderiv IX ID f (t,y) : ℝ × E →L[ℝ] D) = L.comp ((ContinuousLinearMap.id ℝ ℝ).prodMap S) at h
  apply ContinuousAlternatingMap.ext
  intro v
  change (α (H (t,e.symm y))) (fun i => mfderiv IX ID f (t,y)
      (@Fin.cons k (fun _ => ℝ × E) (1,0) (fun i => (0,v i)) i)) =
    (α (H (t,e.symm y))) (fun i => L (@Fin.cons k (fun _ => ℝ × E) (1,0) (fun i => (0,S (v i))) i))
  apply congrArg (α (H (t,e.symm y)))
  funext i
  have he := DFunLike.congr_fun h (@Fin.cons k (fun _ => ℝ × E) (1,0) (fun i => (0,v i)) i)
  refine he.trans ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · change L (1,S 0) = L (1,0)
    rw [S.map_zero]
  · rfl


private def timeInsert (k : ℕ) :
    ((ℝ × E) [⋀^Fin (k+1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)).comp
    ((ContinuousLinearMap.apply ℝ ((ℝ × E) [⋀^Fin k]→L[ℝ] ℝ) ((1,0) : ℝ × E)).comp
      ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap)

theorem chartCylinderVertical_smoothOn {k : ℕ} (H : ℝ × M → N)
    (hH : ContMDiff IC ID ∞ H) (α : Form D N (k+1)) (hα : α.IsSmooth) (p : M) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => cylinderVertical (chartCylinderPullback H α p) z.1 z.2)
      (univ ×ˢ (chartAt E p).target) :=
  (timeInsert (E := E) k).contDiff.comp_contDiffOn (chartCylinderPullback_smoothOn H hH α hα p)

private theorem inverseChart_center (p : M) :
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

omit [NormedSpace ℝ E] in
private theorem continuous_time_of_chart {B : Type*} [TopologicalSpace B]
    (K : ℝ × E → B) {s : Set E} (hK : ContinuousOn K ((univ : Set ℝ) ×ˢ s))
    {y : E} (hy : y ∈ s) : Continuous (fun t : ℝ => K (t,y)) := by
  rw [← continuousOn_univ]
  exact hK.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ _ => ⟨mem_univ _,hy⟩)

set_option maxHeartbeats 1000000 in
theorem manifoldCylinderVertical_continuous_time {k : ℕ} (H : ℝ × M → N)
    (hH : ContMDiff IC ID ∞ H) (α : Form D N (k+1)) (hα : α.IsSmooth) (p : M) :
    Continuous (fun t : ℝ => manifoldCylinderVertical (E := E) H α t p) := by
  let e := chartAt E p
  let y := e p
  have hy : y ∈ e.target := e.map_source (mem_chart_source E p)
  let B (z : ℝ × E) : E [⋀^Fin k]→L[ℝ] ℝ :=
    cylinderVertical (chartCylinderPullback H α p) z.1 z.2
  have h : ContinuousOn B ((univ : Set ℝ) ×ˢ e.target) :=
    (chartCylinderVertical_smoothOn H hH α hα p).continuousOn
  have htime : Continuous (fun t : ℝ => cylinderVertical (chartCylinderPullback H α p) t y) := by
    have hB : Continuous (fun t : ℝ => B (t,y)) := continuous_time_of_chart B h hy
    exact hB
  have he : (fun t : ℝ => cylinderVertical (chartCylinderPullback H α p) t y) =
      fun t => manifoldCylinderVertical (E := E) H α t p := by
    funext t
    have hE := chartCylinderVertical_eq_native (E := E) (D := D) H hH α p t hy
    let S : E →L[ℝ] E := mfderiv IE IE e.symm y
    change cylinderVertical (chartCylinderPullback H α p) t y =
      (manifoldCylinderVertical (E := E) H α t (e.symm y)).compContinuousLinearMap S at hE
    rw [e.left_inv (mem_chart_source E p), show S = _ from inverseChart_center (E := E) p] at hE
    exact hE
  rw [← he]; exact htime

/-- The chart coefficients of the chart-free primitive equal the native
local CAM-valued time integral; every spatial chart satisfies this. -/
theorem manifoldCylinderPrimitive_inChart {k : ℕ} (H : ℝ × M → N)
    (hH : ContMDiff IC ID ∞ H) (α : Form D N (k+1)) (hα : α.IsSmooth) (a b : ℝ)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    Form.inChart (manifoldCylinderPrimitive (E := E) H α a b) p y =
      ∫ t in a..b, cylinderVertical (chartCylinderPullback H α p) t y := by
  let q := (chartAt E p).symm y
  let S : E →L[ℝ] E := mfderiv IE IE (chartAt E p).symm y
  let L : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM S
  have hi := (manifoldCylinderVertical_continuous_time H hH α hα q).intervalIntegrable (μ := volume) a b
  change L (∫ t in a..b, manifoldCylinderVertical (E := E) H α t q) = _
  rw [← L.intervalIntegral_comp_comm hi]
  congr 1
  funext t
  exact (chartCylinderVertical_eq_native (E := E) (D := D) H hH α p t hy).symm

/-- The native global cylinder primitive is smooth, with no assumed
compatibility of chartwise integrals. -/
theorem manifoldCylinderPrimitive_smooth [FiniteDimensional ℝ E] {k : ℕ}
    (H : ℝ × M → N) (hH : ContMDiff IC ID ∞ H) (α : Form D N (k+1))
    (hα : α.IsSmooth) (a b : ℝ) : (manifoldCylinderPrimitive (E := E) H α a b).IsSmooth := by
  intro p
  apply (cylinderParametricIntegral_contDiffOn (chartAt E p).open_target
    _ (chartCylinderVertical_smoothOn H hH α hα p) a b).congr
  exact fun y hy => manifoldCylinderPrimitive_inChart H hH α hα a b p hy

#print axioms chartCylinderPullback_smoothOn
#print axioms chartCylinderVertical_eq_native
#print axioms manifoldCylinderPrimitive_inChart
#print axioms manifoldCylinderPrimitive_smooth
end Cylinder
end CannasHarness.Smooth.Ch26InvariantExtension
