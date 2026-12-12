import CannasHarness.Chapter10GrayNativeContactCoordinates

/-! NEW narrow reconstruction: adapts and rechecks the available archived
Gray coordinate proofs against independently re-proved missing providers.
The historical source remains unchanged; this is a new module and does not
assert recovery of the missing Contact Darboux or Picard source files. -/

/-!
# Gray's equation on each chart of the original atlas

Cannas, Theorem 10.5, proof on printed pp. 59–60 (PDF pp. 67–68).
The exterior derivative in any fixed spatial chart agrees at every
point of that chart with the native manifold exterior derivative.
The regular pair of the Gray construction is therefore available
throughout each chart, not just at its center.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10GrayNativeAtlasRepair

open Ch10GrayRankOneSolver
open Ch10GrayNativeContactCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "IE" => 𝓘(ℝ,E)

/-- The actual intrinsic covector, linearized on the same native tangent fibre. -/
def nativeCovector (α : Form E M 1) (p : M) : Dual E :=
  unbundleOne (α p)

theorem nativeCovector_eval (α : Form E M 1) (p : M) (u : E) :
    nativeCovector α p u = Form.eval₁ α p u :=
  unbundleOne_apply (show Alt1 E from α p) u

/-- Derivatives of the chart and its inverse, on the real model and
actual tangent fibres under their native vector-space identification. -/
def chartDerivative (p x : M) : E →L[ℝ] E :=
  mfderiv IE IE (chartAt E p) x

def chartInverseDerivative (p : M) (y : E) : E →L[ℝ] E :=
  mfderiv IE IE (chartAt E p).symm y

theorem chartCovector_eval (α : Form E M 1) (p : M) (y u : E) :
    chartCovector α p y u =
      Form.eval₁ α ((chartAt E p).symm y) (chartInverseDerivative p y u) := by
  rw [chartCovector,unbundleOne_apply]
  let a : Alt1 E := α ((chartAt E p).symm y)
  change (a.compContinuousLinearMap (chartInverseDerivative p y)) ![u] =
    a ![chartInverseDerivative p y u]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg a
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem chartDerivative_left_inv (p : M) {x : M} (hx : x ∈ (chartAt E p).source) (v : E) :
    chartInverseDerivative p (chartAt E p x) (chartDerivative p x v) = v := by
  have h := (mdifferentiable_chart (I := IE) p).symm_comp_deriv hx
  exact congrArg (fun D : E →L[ℝ] E ↦ D v) h

theorem chartInverseDerivative_left_inv (p : M) {y : E} (hy : y ∈ (chartAt E p).target) (v : E) :
    chartDerivative p ((chartAt E p).symm y) (chartInverseDerivative p y v) = v := by
  have h := (mdifferentiable_chart (I := IE) p).comp_symm_deriv hy
  exact congrArg (fun D : E →L[ℝ] E ↦ D v) h

set_option backward.isDefEq.respectTransparency false in
theorem inChart_exteriorDerivative (α : Form E M 1) (hα : α.IsSmooth)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    extDeriv (α.inChart p) y = α.exteriorDerivative.inChart p y := by
  let e := chartAt E p
  let f : E → M := e.symm
  let x := f y
  let c := chartAt E x
  let g : E → E := c ∘ f
  have hx : x ∈ c.source := mem_chart_source E x
  have hF (z : E) (hz : z ∈ e.target) : ContMDiffAt IE IE ∞ f z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz
  have hC (q : M) (hq : q ∈ c.source) : ContMDiffAt IE IE ∞ c q :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hq
  have hg (z : E) (hz : z ∈ e.target) (hc : f z ∈ c.source) : ContDiffAt ℝ ∞ g z :=
    ((hC (f z) hc).comp z (hF z hz)).contDiffAt
  have hnear : ∀ᶠ z : E in 𝓝 y, z ∈ e.target ∧ f z ∈ c.source :=
    (show ∀ᶠ z : E in 𝓝 y, z ∈ e.target from e.open_target.mem_nhds hy).and
      ((hF y hy).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx))
  have hchange : (α.inChart p) =ᶠ[𝓝 y] fun z =>
      (α.inChart x (g z)).compContinuousLinearMap (fderiv ℝ g z) := by
    filter_upwards [hnear] with z hz
    have hlocal : ((c.symm : E → M) ∘ g) =ᶠ[𝓝 z] f := by
      filter_upwards [(hF z hz.1).continuousAt.preimage_mem_nhds
        (c.open_source.mem_nhds hz.2)] with q hq
      exact c.left_inv hq
    have hD := hlocal.mfderiv_eq (I := IE) (I' := IE)
    have hs : MDifferentiableAt IE IE c.symm (g z) :=
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
        (c.map_source hz.2) : ContMDiffAt IE IE ∞ c.symm (g z)).mdifferentiableAt (by simp)
    rw [mfderiv_comp z hs ((hg z hz.1 hz.2).differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv] at hD
    apply ContinuousAlternatingMap.ext
    intro v
    have hq : c.symm (g z) = f z := c.left_inv hz.2
    have hv := congrArg (fun A : E →L[ℝ] E ↦ fun i : Fin 1 ↦ A (v i)) hD
    exact (congrArg₂ (fun q : M ↦ fun w : Fin 1 → E ↦ α q w) hq hv).symm
  have ht : g y ∈ c.target := c.map_source hx
  have hω : DifferentiableAt ℝ (α.inChart x) (g y) :=
    ((hα x).contDiffAt (c.open_target.mem_nhds ht)).differentiableAt (by simp)
  have h2 : ContDiffAt ℝ 2 g y := (hg y hy hx).of_le (by
    exact WithTop.coe_le_coe.mpr le_top)
  rw [hchange.extDeriv_eq,extDeriv_pullback hω h2 (by simp)]
  have hD : extDerivWithin (α.inChart x) c.target (g y) = extDeriv (α.inChart x) (g y) := by
    unfold extDerivWithin extDeriv
    rw [fderivWithin_of_mem_nhds (c.open_target.mem_nhds ht)]
  have hG : fderiv ℝ g y = (chartDerivative x x).comp (chartInverseDerivative p y) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y ((hC x hx).mdifferentiableAt (by simp))
      ((hF y hy).mdifferentiableAt (by simp))
  apply ContinuousAlternatingMap.ext
  intro v
  change (extDeriv (α.inChart x) (g y)).compContinuousLinearMap (fderiv ℝ g y) v =
    (((extDerivWithin (α.inChart x) c.target (c x)).compContinuousLinearMap
      (chartDerivative x x)).compContinuousLinearMap (chartInverseDerivative p y)) v
  change extDeriv (α.inChart x) (g y) (fderiv ℝ g y ∘ v) =
    extDerivWithin (α.inChart x) c.target (g y)
      (chartDerivative x x ∘ (chartInverseDerivative p y ∘ v))
  rw [hD,hG]
  rfl

/-- The exact exterior pairing is transported under the true inverse
chart derivative at all points of the target. -/
theorem chartExterior_eval (α : Form E M 1) (hα : α.IsSmooth)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) (u v : E) :
    dCoordinate (chartCovector α p) y u v =
      Form.eval₂ α.exteriorDerivative ((chartAt E p).symm y)
        (chartInverseDerivative p y u) (chartInverseDerivative p y v) := by
  have hD := ((hα p).contDiffAt ((chartAt E p).open_target.mem_nhds hy)).differentiableAt (by simp)
  change dCoordinate (fun x ↦ unbundleOne (α.inChart p x)) y u v = _
  rw [dCoordinate_unbundleOne_eq_extDeriv _ hD,inChart_exteriorDerivative α hα p hy]
  let b : E [⋀^Fin 2]→L[ℝ] ℝ := α.exteriorDerivative ((chartAt E p).symm y)
  change (b.compContinuousLinearMap (chartInverseDerivative p y)) ![u,v] =
    b ![chartInverseDerivative p y u,chartInverseDerivative p y v]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg b
  funext i
  fin_cases i <;> rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeCovector_ne_zero {α : Form E M 1} {x : M} (h : α x ≠ 0) :
    nativeCovector α x ≠ 0 := by
  intro hz
  apply h
  exact (unbundleOne (E := E)).injective (hz.trans (map_zero _).symm)

theorem chartCovector_contact_regular (α : Form E M 1)
    (hα : α.IsContactForm) (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    RegularPair (chartCovector α p y) (dCoordinate (chartCovector α p) y) := by
  let e := chartAt E p
  let x := e.symm y
  have hx : x ∈ e.source := e.map_target hy
  have hsur : Function.Surjective (chartInverseDerivative p y) := by
    intro v
    refine ⟨chartDerivative p x v,?_⟩
    have h := chartDerivative_left_inv p hx v
    have he : e x = y := e.right_inv hy
    change chartInverseDerivative p (e x) (chartDerivative p x v) = v at h
    rwa [he] at h
  have hinj : Function.Injective (chartInverseDerivative p y) := by
    intro u v h
    exact (chartInverseDerivative_left_inv p hy u).symm.trans
      ((congrArg (chartDerivative p x) h).trans (chartInverseDerivative_left_inv p hy v))
  refine ⟨?_,dCoordinate_skew _ _,?_⟩
  · intro h
    apply nativeCovector_ne_zero ((hα.2 x).1)
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := hsur v
    rw [nativeCovector_eval,← chartCovector_eval α p y u,h]
    rfl
  · intro u hu hrad
    apply hinj
    rw [map_zero]
    apply (hα.2 x).2 _ ((chartCovector_eval α p y u).symm.trans hu)
    intro v hv
    obtain ⟨w,rfl⟩ := hsur v
    rw [← chartExterior_eval α hα.1 p hy]
    exact hrad w ((chartCovector_eval α p y w).trans hv)

end CannasHarness.Smooth.Ch10GrayNativeAtlasRepair
