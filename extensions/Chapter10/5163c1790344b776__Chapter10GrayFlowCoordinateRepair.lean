import CannasHarness.Chapter10GrayNativeAtlasRepair
import CannasHarness.Chapter10GrayCoordinateVariationRepair

/-! NEW narrow rechecked transport adapter. Historical source is
unchanged; every formerly missing linear/path primitive used here is
provided by the separately checked new reconstruction modules. -/

/-!
# Native space and time derivatives in moving flow charts

A genuine smooth isotopy determines the local time-space map used
in Gray's proof on any two fixed atlas charts around a trajectory
point. Both slices differentiate to the actual manifold derivative;
no spatial variational derivative is included as a hypothesis.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10GrayFlowCoordinateRepair

open Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair Ch10GrayCoordinateVariationRepair

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ × E)

/-- The actual point on the isotopy from fixed spatial chart p. -/
def flowPoint (ρ : Isotopy E M) (p : M) (z : ℝ × E) : M :=
  ρ.atTime z.1 ((chartAt E p).symm z.2)

/-- The actual native joint time-space coordinate expression when
the current point lies in the chart which names c. -/
def flowCoordinate (ρ : Isotopy E M) (p c : M) (z : ℝ × E) : E :=
  chartAt E c (flowPoint ρ p z)

theorem flowPoint_contMDiffAt (ρ : Isotopy E M) (p : M)
    {z : ℝ × E} (hz : z.2 ∈ (chartAt E p).target) :
    ContMDiffAt IP IE ∞ (flowPoint ρ p) z := by
  let e := chartAt E p
  have hE : ContMDiffAt IE IE ∞ e.symm z.2 :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz
  let J : ℝ × E → M × ℝ := fun q ↦ (e.symm q.2,q.1)
  have hJ : ContMDiffAt IP (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℝ)) ∞ J z :=
    (hE.comp z (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt.contMDiffAt).prodMk
      (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contDiffAt.contMDiffAt
  exact ρ.smooth.contMDiffAt.comp z hJ

theorem flowCoordinate_contDiffAt (ρ : Isotopy E M) (p c : M)
    {z : ℝ × E} (hz : z.2 ∈ (chartAt E p).target)
    (hc : flowPoint ρ p z ∈ (chartAt E c).source) :
    ContDiffAt ℝ ∞ (flowCoordinate ρ p c) z := by
  have hC : ContMDiffAt IE IE ∞ (chartAt E c) (flowPoint ρ p z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas c) hc
  exact (hC.comp z (flowPoint_contMDiffAt ρ p hz)).contDiffAt

/-- The canonical intrinsic tangent equation; smoothness comes from
the actual given isotopy at all times. -/
def SolvesIsotopyOn (ρ : Isotopy E M) (V : ℝ → (x : M) → TangentSpace IE x)
    (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ x : M,
    mfderiv IR IE (fun s : ℝ ↦ ρ.atTime s x) t (1 : ℝ) = V t (ρ.atTime t x)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem isotopy_time_contMDiff (ρ : Isotopy E M) (x : M) :
    ContMDiff IR IE ∞ (fun s : ℝ ↦ ρ.atTime s x) :=
  ρ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

/-- The true time derivative of the local expression is the pushforward
of the actual manifold velocity, on the same target chart. -/
theorem flowCoordinate_dt (ρ : Isotopy E M) (p c : M) {t : ℝ} {y : E}
    (hy : y ∈ (chartAt E p).target)
    (hc : flowPoint ρ p (t,y) ∈ (chartAt E c).source) :
    dt (flowCoordinate ρ p c) (t,y) =
      chartDerivative (E := E) c (flowPoint ρ p (t,y))
        (show E from mfderiv IR IE (fun s : ℝ ↦ flowPoint ρ p (s,y)) t (1 : ℝ)) := by
  let f := flowCoordinate ρ p c
  let x := (chartAt E p).symm y
  let q : ℝ × E := (t,y)
  have hF : DifferentiableAt ℝ f q :=
    (flowCoordinate_contDiffAt ρ p c (z := q) hy hc).differentiableAt (by simp)
  have hA : HasFDerivAt (fun s : ℝ ↦ (s,y)) (ContinuousLinearMap.inl ℝ ℝ E) t :=
    hasFDerivAt_prodMk_left t y
  have hD : fderiv ℝ (fun s ↦ f (s,y)) t =
      (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ ℝ E) := by
    have hQ : HasFDerivAt f (fderiv ℝ f q) (t,y) := hF.hasFDerivAt
    exact (hQ.comp t hA).fderiv
  have hC : MDifferentiableAt IE IE (chartAt E c) (ρ.atTime t x) :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas c) hc :
      ContMDiffAt IE IE ∞ (chartAt E c) (ρ.atTime t x)).mdifferentiableAt (by simp)
  have hT := (isotopy_time_contMDiff ρ x).mdifferentiableAt (x := t) (by simp)
  have h := mfderiv_comp t hC hT
  have hh : fderiv ℝ (fun s ↦ f (s,y)) t =
      (chartDerivative c (ρ.atTime t x)).comp
        (show ℝ →L[ℝ] E from mfderiv IR IE (fun s : ℝ ↦ ρ.atTime s x) t) := by
    rw [← mfderiv_eq_fderiv]
    exact h
  rw [hD] at hh
  exact congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) hh

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating the spatial slice gives exactly the composition
of the two real chart differentials with the original isotopy derivative. -/
theorem flowCoordinate_dx (ρ : Isotopy E M) (p c : M) {t : ℝ} {y : E}
    (hy : y ∈ (chartAt E p).target)
    (hc : flowPoint ρ p (t,y) ∈ (chartAt E c).source) (v : E) :
    dx (flowCoordinate ρ p c) (t,y) v =
      chartDerivative (E := E) c (flowPoint ρ p (t,y))
        (show E from mfderiv IE IE (ρ.atTime t) ((chartAt E p).symm y)
          (chartInverseDerivative p y v)) := by
  let f := flowCoordinate ρ p c
  let e := chartAt E p
  let g : M → M := ρ.atTime t
  let x := e.symm y
  let q : ℝ × E := (t,y)
  have hF : DifferentiableAt ℝ f q :=
    (flowCoordinate_contDiffAt ρ p c (z := q) hy hc).differentiableAt (by simp)
  have hA : HasFDerivAt (fun s : E ↦ (t,s)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have hD : fderiv ℝ (fun s ↦ f (t,s)) y =
      (fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hF.hasFDerivAt.comp y hA).fderiv
  have hC : MDifferentiableAt IE IE (chartAt E c) (g x) :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas c) hc :
      ContMDiffAt IE IE ∞ (chartAt E c) (g x)).mdifferentiableAt (by simp)
  have hE : MDifferentiableAt IE IE e.symm y :=
    (mdifferentiable_chart (I := IE) p).mdifferentiableAt_symm hy
  have hG : MDifferentiableAt IE IE g x :=
    ((ρ.atTime t).contMDiff.mdifferentiable (by simp)) x
  have h1 := mfderiv_comp y hG hE
  have h2 := mfderiv_comp y hC (hG.comp y hE)
  rw [h1,mfderiv_eq_fderiv] at h2
  have hh : fderiv ℝ (fun s ↦ f (t,s)) y =
      (chartDerivative c (g x)).comp
        ((show E →L[ℝ] E from mfderiv IE IE g x).comp (chartInverseDerivative p y)) :=
    h2
  rw [hD] at hh
  exact congrArg (fun L : E →L[ℝ] E ↦ L v) hh

theorem flowCoordinate_eval₁ (ρ : Isotopy E M) (α : Form E M 1) (p c : M)
    {t : ℝ} {x : M} (hx : x ∈ (chartAt E p).source)
    (hc : ρ.atTime t x ∈ (chartAt E c).source) (v : E) :
    chartCovector α c (flowCoordinate ρ p c (t,chartAt E p x))
      (dx (flowCoordinate ρ p c) (t,chartAt E p x) (chartDerivative p x v)) =
      Form.eval₁ α (ρ.atTime t x) (mfderiv IE IE (ρ.atTime t) x v) := by
  let e := chartAt E p
  let r := flowPoint ρ p (t,e x)
  have hR : r = ρ.atTime t x := congrArg (fun y : M ↦ ρ.atTime t y) (e.left_inv hx)
  have hr : r ∈ (chartAt E c).source := hR.symm ▸ hc
  have hdx := flowCoordinate_dx ρ p c (e.map_source hx) hr (chartDerivative p x v)
  have hY : flowCoordinate ρ p c (t,e x) = chartAt E c r := rfl
  rw [chartCovector_eval,hY,hdx,(chartAt E c).left_inv hr,chartDerivative_left_inv c hr,
    chartDerivative_left_inv p hx,e.left_inv hx,hR]

end CannasHarness.Smooth.Ch10GrayFlowCoordinateRepair
