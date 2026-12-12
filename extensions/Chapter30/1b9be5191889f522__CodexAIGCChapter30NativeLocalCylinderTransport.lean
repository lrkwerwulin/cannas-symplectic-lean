import CannasHarness.CodexAIGCChapter26CylinderCartan
import CannasHarness.CodexAIGCChapter30NativeDeRhamChart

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

end Cylinder

end CannasHarness.Smooth.Ch26InvariantExtension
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

#print axioms euclideanPullback_extDeriv_zero

#print axioms chartCylinderPullback_smoothOn

#print axioms chartCylinderVertical_eq_native

#print axioms chartCylinderHorizontal_center

end Cylinder

end CannasHarness.Smooth.Ch26InvariantExtension
