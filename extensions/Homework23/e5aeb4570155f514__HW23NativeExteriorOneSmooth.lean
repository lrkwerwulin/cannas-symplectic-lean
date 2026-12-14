import CannasHarness.HW23ChartCovectorSmooth
import CannasHarness.HW23LocalOneCoefficientDerivative
import CannasHarness.HW23ScalarExteriorDerivative

/-! The native ordinary derivative of every genuinely smooth
one-form is a smooth exterior section in the same germ algebra.
This is not yet a statement about invariant forms or higher degrees. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
noncomputable section
open ExteriorAlgebra Set Filter Topology Bundle
open scoped BigOperators Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem scalarDerivativeSection_local
    {U : Set M} (hU : IsOpen U) {f : M → ℝ} (hf : ContMDiffOn IM IR ∞ f U)
    {p : M} (hp : p ∈ U) :
    scalarDerivativeSection IM M f ∈ germAlgebra IM M p := by
  apply Algebra.subset_adjoin
  refine Or.inr (Or.inr ⟨fun q => (mfderiv IM IR f q).toLinearMap,U,hU.mem_nhds hp,?_,rfl⟩)
  have hT : ContMDiffOn (IM).tangent (IR).tangent ∞ (tangentMapWithin IM IR f U)
      {v : TangentBundle IM M | v.1 ∈ U} :=
    hf.contMDiffOn_tangentMapWithin (by simp) hU.uniqueMDiffOn
  have hproj : ContMDiff (IR).tangent IR ∞ (fun p : TangentBundle IR ℝ => (p.2 : ℝ)) :=
    contMDiff_snd_tangentBundle_modelSpace ℝ IR
  refine (hproj.comp_contMDiffOn hT).congr fun v hv => ?_
  change mfderiv IM IR f v.1 v.2 = mfderivWithin IM IR f U v.1 v.2
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hv)]

theorem germAlgebra_eventuallyEq (p : M) {a b : Sections IM M}
    (hb : b ∈ germAlgebra IM M p) (he : ∀ᶠ q in 𝓝 p, a q = b q) :
    a ∈ germAlgebra IM M p := by
  have hv : a-b ∈ germAlgebra IM M p :=
    Algebra.subset_adjoin (Or.inl ⟨{q | a q = b q},he,fun q hq => sub_eq_zero.mpr hq⟩)
  rw [← sub_add_cancel a b]
  exact (germAlgebra IM M p).add_mem hv hb

def scalarPulledByChart (x : M) (f : E → ℝ) : M → ℝ :=
  f ∘ extChartAt IM x

theorem chartScalar_smoothOn (x : M) {f : E → ℝ}
    (h : ContDiffOn ℝ ∞ f (extChartAt IM x).target) :
    ContMDiffOn IM IR ∞ (scalarPulledByChart M x f) (extChartAt IM x).source := by
  refine h.contMDiffOn.comp ?_ (fun _ hq => (extChartAt IM x).map_source hq)
  simpa [extChartAt_source] using (contMDiffOn_extChartAt (I := IM) (x := x) (n := ∞))

theorem chartScalar_derivative (x q : M) (hq : q ∈ (extChartAt IM x).source)
    {f : E → ℝ} (hf : DifferentiableAt ℝ f (extChartAt IM x q)) :
    scalarDerivativeSection IM M (scalarPulledByChart M x f) q =
      ι ℝ ((chartOutLinear M x q).dualMap (fderiv ℝ f (extChartAt IM x q)).toLinearMap) := by
  have hF : MDifferentiableAt IM IR f (extChartAt IM x q) :=
    (mdifferentiableAt_iff_differentiableAt).2 hf
  have hq' : q ∈ (chartAt E x).source := by
    simpa only [extChartAt_source] using hq
  have hC : MDifferentiableAt IM IM (extChartAt IM x) q :=
    mdifferentiableAt_extChartAt (I := IM) hq' 
  unfold scalarDerivativeSection scalarPulledByChart chartOutLinear
  rw [mfderiv_comp q hF hC,mfderiv_eq_fderiv]
  rfl

variable [FiniteDimensional ℝ E]

def dOneNativeSection (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ) : Sections IM M :=
  fun q => dOneNativeAt M w q

theorem dOneNativeSection_germ
    (w : (q : M) → TangentSpace IM q →L[ℝ] ℝ)
    (hw : ContMDiff (IM).tangent IR ∞ (fun p : TangentBundle IM M => w p.1 p.2))
    (p : M) : dOneNativeSection M w ∈ germAlgebra IM M p := by
  let I := Fin (Module.finrank ℝ E)
  let e : I → E := modelFrame
  let ε : I → E →L[ℝ] ℝ := modelCoframe
  let U := (extChartAt IM p).source
  let f (i : I) := fun q : E => chartCovector M p w q (e i)
  let g (i : I) : E → ℝ := ε i
  let a (i : I) := scalarDerivativeSection IM M (scalarPulledByChart M p (f i))
  let b (i : I) := scalarDerivativeSection IM M (scalarPulledByChart M p (g i))
  let s : Sections IM M := ∑ i, a i * b i
  have hU : IsOpen U := isOpen_extChartAt_source p
  have hp : p ∈ U := mem_extChartAt_source p
  have hf (i : I) : ContDiffOn ℝ ∞ (f i) (extChartAt IM p).target :=
    chartCovector_eval_smoothOn M w hw p (e i)
  have hg (i : I) : ContDiffOn ℝ ∞ (g i) (extChartAt IM p).target :=
    (ε i).contDiff.contDiffOn
  have hs : s ∈ germAlgebra IM M p :=
    Subalgebra.sum_mem _ fun i _ => (germAlgebra IM M p).mul_mem
      (scalarDerivativeSection_local M hU (chartScalar_smoothOn M p (hf i)) hp)
      (scalarDerivativeSection_local M hU (chartScalar_smoothOn M p (hg i)) hp)
  refine germAlgebra_eventuallyEq M p hs (Filter.mem_of_superset (hU.mem_nhds hp) ?_)
  intro q hq
  have ht : extChartAt IM p q ∈ (extChartAt IM p).target :=
    (extChartAt IM p).map_source hq
  have hW := chartCovector_differentiableAt M w hw p ht
  change dOneNativeAt M w q = s q
  rw [dOneNativeAt_any_chart M e ε modelCoframe_resolution w q p hq hW, dOneAtChart,
    localOneD_coefficients e ε modelCoframe_resolution _ _ hW, map_sum]
  unfold s
  simp only [Finset.sum_apply,Pi.mul_apply,map_mul,ExteriorAlgebra.map_apply_ι]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfi : DifferentiableAt ℝ (f i) (extChartAt IM p q) :=
    ((hf i).contDiffAt ((standardExtChartTarget_open M p).mem_nhds ht)).differentiableAt (by simp)
  have hgi : DifferentiableAt ℝ (g i) (extChartAt IM p q) := (ε i).differentiableAt
  change ι ℝ ((chartOutLinear M p q).dualMap (fderiv ℝ (f i) (extChartAt IM p q)).toLinearMap) *
    ι ℝ ((chartOutLinear M p q).dualMap (ε i).toLinearMap) = a i q * b i q
  rw [show a i q = _ from chartScalar_derivative M p q hq hfi,
    show b i q = _ from chartScalar_derivative M p q hq hgi]
  rw [show fderiv ℝ (g i) (extChartAt IM p q) = ε i from (ε i).fderiv]

#print axioms scalarDerivativeSection_local
#print axioms germAlgebra_eventuallyEq
#print axioms chartScalar_smoothOn
#print axioms chartScalar_derivative
#print axioms dOneNativeSection_germ

end CannasHarness.HW23
