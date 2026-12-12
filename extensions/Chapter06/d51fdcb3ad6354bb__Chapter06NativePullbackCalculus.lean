import CannasHarness.CodexAIGCFlow
import CannasHarness.Chapter10GrayFlowCoordinateRepair
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-! Native arbitrary-degree pullback regularity for Cannas Prop6.4.
The actual two-time pullback is differentiable; native moving tangent
frames are removed by genuine atlas derivatives, never presumed smooth. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06PullbackCalculus
open Ch10GrayNativeAtlasRepair Ch10GrayFlowCoordinateRepair Ch10GrayCoordinateVariationRepair
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {k : ℕ}

theorem chart_inverse_base (p : M) :
    chartInverseDerivative p (chartAt E p p)=ContinuousLinearMap.id ℝ E := by
  have H := mfderivWithin_range_extChartAt_symm (I := IE) (x := p)
  rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ] at H
  exact H

theorem inChart_base (α : Form E M k) (p : M) :
    α.inChart p (chartAt E p p)=α p := by
  unfold Form.inChart Form.pullback
  rw [(chartAt E p).left_inv (mem_chart_source E p)]
  let A : E [⋀^Fin k]→L[ℝ] ℝ := α p
  change A.compContinuousLinearMap (chartInverseDerivative p (chartAt E p p))=A
  rw [chart_inverse_base]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem pullback_comp (α : Form E M k) (f g : M → M)
    (hf : MDifferentiable IE IE f) (hg : MDifferentiable IE IE g) :
    Form.pullback (E := E) (F := E) f (Form.pullback (E := E) (F := E) g α)=Form.pullback (E := E) (F := E) (g ∘ f) α := by
  funext x
  unfold Form.pullback
  rw [mfderiv_comp x (hg (f x)) (hf x)]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem pullback_id (α : Form E M k) : Form.pullback (E := E) (F := E) (id : M → M) α=α := by
  funext x
  unfold Form.pullback
  rw [mfderiv_id]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem pullback_inverse (α : Form E M k) (φ : M ≃ₘ⟮IE,IE⟯ M) :
    Form.pullback (E := E) (F := E) φ (Form.pullback (E := E) (F := E) φ.symm α)=α := by
  rw [pullback_comp α φ φ.symm
    (φ.contMDiff.mdifferentiable (by simp)) (φ.symm.contMDiff.mdifferentiable (by simp))]
  have he : (φ.symm : M → M) ∘ φ=id := funext φ.symm_apply_apply
  rw [he,pullback_id]

theorem fixed_point_time_differentiable (α : ℝ → Form E M k)
    (hα : Form.IsSmoothFamily α univ) (p : M) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => α s p) t := by
  let e := chartAt E p
  have hN : (univ : Set ℝ) ×ˢ e.target∈𝓝 (t,e p) :=
    (isOpen_univ.prod e.open_target).mem_nhds ⟨mem_univ _,e.map_source (mem_chart_source E p)⟩
  have hA := ((hα p).contDiffAt hN).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (fun s : ℝ => (s,e p)) t :=
    differentiableAt_id.prodMk (differentiableAt_const (e p))
  have H := hA.comp t hG
  have he : (fun s : ℝ => (α s).inChart p (e p))=(fun s : ℝ => α s p) :=
    funext fun s => inChart_base (α s) p
  change DifferentiableAt ℝ (fun s : ℝ => (α s).inChart p (e p)) t at H
  rw [he] at H
  exact H

def spatialLinear (f : ℝ × E → E) (q : ℝ × E) : E →L[ℝ] E :=
  (fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ ℝ E)

/-- Arbitrary-degree actual tensor-pullback expression in one fixed
target chart, with the genuine spatial derivative of the actual isotopy. -/
theorem pullback_coordinate_at_base (ρ : Isotopy E M) (α : Form E M k)
    (x c : M) (s : ℝ) (hc : ρ.atTime s x∈(chartAt E c).source) :
    (Form.pullback (E := E) (F := E) (ρ.atTime s) α) x=
      (α.inChart c (flowCoordinate ρ x c (s,chartAt E x x))).compContinuousLinearMap
        (spatialLinear (flowCoordinate ρ x c) (s,chartAt E x x)) := by
  let e := chartAt E x
  let y := e x
  let f := flowCoordinate ρ x c
  let r := flowPoint ρ x (s,y)
  have hx : x∈e.source := mem_chart_source E x
  have hy : y∈e.target := e.map_source hx
  have hR : r=ρ.atTime s x := congrArg (fun z : M => ρ.atTime s z) (e.left_inv hx)
  have hr : r∈(chartAt E c).source := hR.symm ▸ hc
  have hY : f (s,y)=chartAt E c r := rfl
  have hInverse : (chartAt E c).symm (f (s,y))=ρ.atTime s x := by
    rw [hY,(chartAt E c).left_inv hr,hR]
  have hL (v : E) :
      chartInverseDerivative c (f (s,y)) (spatialLinear f (s,y) v)=
        mfderiv IE IE (ρ.atTime s) x v := by
    change chartInverseDerivative c (f (s,y)) (dx f (s,y) v)=_
    rw [hY,flowCoordinate_dx ρ x c hy hr v,chartDerivative_left_inv c hr,
      e.left_inv hx,chart_inverse_base]
    rfl
  apply ContinuousAlternatingMap.ext
  intro vs
  unfold Form.inChart Form.pullback
  rw [hInverse]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (α (ρ.atTime s x))
  funext i
  exact (hL (vs i)).symm

def twoTimePullback (ρ : Isotopy E M) (α : ℝ → Form E M k) (x : M)
    (q : ℝ × ℝ) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (Form.pullback (E := E) (F := E) (ρ.atTime q.1) (α q.2)) x

/-- Genuine bivariate differentiability of the actual pulled-back tensor,
not a hypothesis on the derivative of its moving coordinate frame. -/
theorem twoTimePullback_differentiableAt (ρ : Isotopy E M) (α : ℝ → Form E M k)
    (hα : Form.IsSmoothFamily α univ) (x : M) (s t : ℝ) :
    DifferentiableAt ℝ (twoTimePullback ρ α x) (s,t) := by
  let e := chartAt E x
  let y := e x
  let c := ρ.atTime s x
  let f := flowCoordinate ρ x c
  let A := fun q : ℝ × E => (α q.1).inChart c q.2
  have hx : x∈e.source := mem_chart_source E x
  have hy : y∈e.target := e.map_source hx
  have hR : flowPoint ρ x (s,y)=c := congrArg (fun z : M => ρ.atTime s z) (e.left_inv hx)
  have hc : flowPoint ρ x (s,y)∈(chartAt E c).source :=
    hR.symm ▸ mem_chart_source E c
  have hF := flowCoordinate_contDiffAt ρ x c (z := (s,y)) hy hc
  have htarg : f (s,y)∈(chartAt E c).target := (chartAt E c).map_source hc
  have hN : (univ : Set ℝ) ×ˢ (chartAt E c).target∈𝓝 (t,f (s,y)) :=
    (isOpen_univ.prod (chartAt E c).open_target).mem_nhds ⟨mem_univ _,htarg⟩
  have hA : DifferentiableAt ℝ A (t,f (s,y)) :=
    ((hα c).contDiffAt hN).differentiableAt (by simp)
  have hArg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.1,y)) (s,t) :=
    contDiffAt_fst.prodMk contDiffAt_const
  have hFc : ContDiffAt ℝ ∞ f (s,y) := hF
  have hFArg : DifferentiableAt ℝ (fun q : ℝ × ℝ => f (q.1,y)) (s,t) :=
    DifferentiableAt.comp (f := fun q : ℝ × ℝ => (q.1,y)) (g := f) (s,t)
      (hFc.differentiableAt (by simp)) (hArg.differentiableAt (by simp))
  have hQ : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.2,f (q.1,y))) (s,t) :=
    differentiableAt_snd.prodMk hFArg
  have hLS : ContDiffAt ℝ ∞ (spatialLinear f) (s,y) :=
    (hFc.fderiv_right (by simp : (∞ : ℕ∞ω)+1≤∞)).clm_comp contDiffAt_const
  have hL : DifferentiableAt ℝ (fun q : ℝ × ℝ => spatialLinear f (q.1,y)) (s,t) :=
    DifferentiableAt.comp (f := fun q : ℝ × ℝ => (q.1,y)) (g := spatialLinear f) (s,t)
      (hLS.differentiableAt (by simp)) (hArg.differentiableAt (by simp))
  have H := (DifferentiableAt.comp (f := fun q : ℝ × ℝ => (q.2,f (q.1,y)))
    (g := A) (s,t) hA hQ).continuousAlternatingMapCompContinuousLinearMap hL
  have hNear : ∀ᶠ q : ℝ × ℝ in 𝓝 (s,t), ρ.atTime q.1 x∈(chartAt E c).source :=
    ((isotopy_time_contMDiff ρ x).continuous.continuousAt.comp continuousAt_fst).preimage_mem_nhds
      ((chartAt E c).open_source.mem_nhds (mem_chart_source E c))
  apply H.congr_of_eventuallyEq
  filter_upwards [hNear] with q hq
  exact pullback_coordinate_at_base ρ (α q.2) x c q.1 hq

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- The actual diagonal chain rule in a Banach-valued coefficient space. -/
theorem deriv_diagonal_eq_partials (F : ℝ × ℝ → W) (t : ℝ)
    (hF : DifferentiableAt ℝ F (t,t)) :
    deriv (fun s : ℝ => F (s,s)) t=
      deriv (fun s : ℝ => F (s,t)) t+deriv (fun s : ℝ => F (t,s)) t := by
  have hdG : HasDerivAt (fun s : ℝ => (s,s)) ((1,1) : ℝ × ℝ) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_id t)
  have h0G : HasDerivAt (fun s : ℝ => (s,t)) ((1,0) : ℝ × ℝ) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t t)
  have h1G : HasDerivAt (fun s : ℝ => (t,s)) ((0,1) : ℝ × ℝ) t :=
    (hasDerivAt_const t t).prodMk (hasDerivAt_id t)
  have hd := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := ℝ × ℝ) (E := W) (f := fun s : ℝ => (s,s)) (l := F) t hF.hasFDerivAt hdG
  have h0 := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := ℝ × ℝ) (E := W) (f := fun s : ℝ => (s,t)) (l := F) t hF.hasFDerivAt h0G
  have h1 := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := ℝ × ℝ) (E := W) (f := fun s : ℝ => (t,s)) (l := F) t hF.hasFDerivAt h1G
  change HasDerivAt (fun s : ℝ => F (s,s)) (fderiv ℝ F (t,t) (1,1)) t at hd
  change HasDerivAt (fun s : ℝ => F (s,t)) (fderiv ℝ F (t,t) (1,0)) t at h0
  change HasDerivAt (fun s : ℝ => F (t,s)) (fderiv ℝ F (t,t) (0,1)) t at h1
  rw [hd.deriv,h0.deriv,h1.deriv]
  rw [show ((1,1) : ℝ × ℝ)=(1,0)+(0,1) by ext <;> simp,map_add]

#print axioms pullback_comp
#print axioms fixed_point_time_differentiable
#print axioms pullback_coordinate_at_base
#print axioms twoTimePullback_differentiableAt
#print axioms deriv_diagonal_eq_partials
end CannasHarness.Smooth.Ch06PullbackCalculus
