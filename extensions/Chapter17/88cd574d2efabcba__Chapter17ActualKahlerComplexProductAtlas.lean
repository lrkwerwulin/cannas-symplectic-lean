import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The actual Cartesian product complex atlas and restriction to the
same real atlas. The native real derivative of each complex chart commutes
with the actual multiplication by i; no independent J field is presumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace CannasHarness.Ch17ActualKahlerProduct

section OneFactor

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]

local notation "IR" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℂ,E)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem complexAtlasTransition_contDiff [IsManifold IC ω M]
    {c d : OpenPartialHomeomorph M E} (hc : c ∈ atlas E M) (hd : d ∈ atlas E M) :
    ContDiffOn ℂ ω (c.symm.trans d) (c.symm.trans d).source := by
  have H : c.symm.trans d ∈ contDiffGroupoid ω IC :=
    (contDiffGroupoid ω IC).compatible hc hd
  simpa [contDiffPregroupoid, Function.comp_def] using H.1

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem complexAtlasTransition_analyticAt [IsManifold IC ω M]
    {c d : OpenPartialHomeomorph M E} (hc : c ∈ atlas E M) (hd : d ∈ atlas E M)
    {x : E} (hx : x ∈ (c.symm.trans d).source) :
    AnalyticAt ℂ (c.symm.trans d) x :=
  ((complexAtlasTransition_contDiff hc hd x hx).contDiffAt
    ((c.symm.trans d).open_source.mem_nhds hx)).analyticAt

theorem nativeRealManifoldOfComplex [CompleteSpace E] [IsManifold IC ω M] :
    IsManifold IR ∞ M := by
  refine isManifold_of_contDiffOn IR ∞ M (fun c d hc hd => ?_)
  have h : ContDiffOn ℝ ∞ (c.symm.trans d) (c.symm.trans d).source := by
    intro x hx
    have ha : AnalyticAt ℝ (c.symm.trans d) x :=
      (complexAtlasTransition_analyticAt hc hd hx).restrictScalars
    exact ha.contDiffAt.contDiffWithinAt
  simpa [Function.comp_def] using h

def modelJ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] : E →L[ℝ] E :=
  (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

def tangentJ (p : M) : TangentSpace IR p →L[ℝ] TangentSpace IR p :=
  show E →L[ℝ] E from modelJ E

theorem modelJ_apply (x : E) : modelJ E x = Complex.I • x := rfl

theorem tangentJ_apply (p : M) (x : TangentSpace IR p) :
    tangentJ p x = (show E from Complex.I • (show E from x)) := rfl

theorem tangentJ_sq (p : M) (x : TangentSpace IR p) :
    tangentJ p (tangentJ p x) = -x := by
  change Complex.I • (Complex.I • (show E from x)) = -(show E from x)
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

theorem nativeRealChartDerivative_as_transition [CompleteSpace E] [IsManifold IC ω M]
    {c : OpenPartialHomeomorph M E} (hc : c ∈ atlas E M)
    {p : M} (hp : p ∈ c.source) :
    (mfderiv IR IR c p : E →L[ℝ] E) =
      fderiv ℝ ((chartAt E p).symm.trans c) ((chartAt E p) p) := by
  letI : IsManifold IR ∞ M := nativeRealManifoldOfComplex
  have ha : MDifferentiableAt IR IR c p :=
    (mdifferentiable_of_mem_atlas (I:=IR) hc).mdifferentiableAt hp
  rw [mfderiv,if_pos ha,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  rfl

theorem nativeRealChartDerivative_complex [CompleteSpace E] [IsManifold IC ω M]
    {c : OpenPartialHomeomorph M E} (hc : c ∈ atlas E M)
    {p : M} (hp : p ∈ c.source) :
    (mfderiv IR IR c p : E →L[ℝ] E) =
      (fderiv ℂ ((chartAt E p).symm.trans c) ((chartAt E p) p)).restrictScalars ℝ := by
  rw [nativeRealChartDerivative_as_transition hc hp]
  have hin : (chartAt E p) p ∈ ((chartAt E p).symm.trans c).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(chartAt E p).map_source (mem_chart_source E p),
      by simpa only [Set.mem_preimage,(chartAt E p).left_inv (mem_chart_source E p)] using hp⟩
  exact (complexAtlasTransition_analyticAt (ChartedSpace.chart_mem_atlas p) hc hin).differentiableAt
    |>.fderiv_restrictScalars ℝ

theorem tangentJ_actual_chart [CompleteSpace E] [IsManifold IC ω M]
    {c : OpenPartialHomeomorph M E} (hc : c ∈ atlas E M)
    {p : M} (hp : p ∈ c.source) (u : TangentSpace IR p) :
    mfderiv IR IR c p (tangentJ p u) = modelJ E (mfderiv IR IR c p u) := by
  let w : E := u
  let D : E →L[ℝ] E := mfderiv IR IR c p
  let d := fderiv ℂ ((chartAt E p).symm.trans c) ((chartAt E p) p)
  have h : D = d.restrictScalars ℝ := nativeRealChartDerivative_complex hc hp
  change D (Complex.I • w) = Complex.I • D w
  rw [h]
  exact d.map_smul Complex.I w

end OneFactor

section Product

variable {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

/-- Install Mathlib's literal product atlas on the explicit Cartesian model type. -/
scoped instance (priority := 10) originalProductChartedSpace :
    ChartedSpace (E × F) (M × N) := prodChartedSpace E M F N

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem nativeComplexProductManifold [IsManifold 𝓘(ℂ,E) ω M] [IsManifold 𝓘(ℂ,F) ω N] :
    IsManifold 𝓘(ℂ,E × F) ω (M × N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=𝓘(ℂ,E)) (I':=𝓘(ℂ,F)) M N

theorem nativeRealProductManifold [CompleteSpace E] [CompleteSpace F]
    [IsManifold 𝓘(ℂ,E) ω M] [IsManifold 𝓘(ℂ,F) ω N] :
    IsManifold 𝓘(ℝ,E × F) ∞ (M × N) := by
  letI : IsManifold 𝓘(ℂ,E × F) ω (M × N) := nativeComplexProductManifold
  exact nativeRealManifoldOfComplex

omit [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem nativeProductChartAt (p : M × N) :
    chartAt (E × F) p = (chartAt E p.1).prod (chartAt F p.2) := rfl

omit [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem nativeProductChartTransition (p q : M × N) :
    (chartAt (E × F) p).symm.trans (chartAt (E × F) q) =
      ((chartAt E p.1).symm.trans (chartAt E q.1)).prod
      ((chartAt F p.2).symm.trans (chartAt F q.2)) := by
  rw [nativeProductChartAt,nativeProductChartAt,OpenPartialHomeomorph.prod_symm_trans_prod]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem nativeProductChartTransition_analytic [IsManifold 𝓘(ℂ,E) ω M]
    [IsManifold 𝓘(ℂ,F) ω N] (p q : M × N) :
    ContDiffOn ℂ ω ((chartAt (E × F) p).symm.trans (chartAt (E × F) q))
      ((chartAt (E × F) p).symm.trans (chartAt (E × F) q)).source := by
  letI : IsManifold 𝓘(ℂ,E × F) ω (M × N) := nativeComplexProductManifold
  exact complexAtlasTransition_contDiff (ChartedSpace.chart_mem_atlas p) (ChartedSpace.chart_mem_atlas q)

theorem nativeProductJ_split (p : M × N) (u : TangentSpace 𝓘(ℝ,E × F) p) :
    tangentJ p u = (tangentJ p.1 u.1,tangentJ p.2 u.2) := rfl

theorem nativeProductJ_actual_chart [CompleteSpace E] [CompleteSpace F]
    [IsManifold 𝓘(ℂ,E) ω M] [IsManifold 𝓘(ℂ,F) ω N]
    {c : OpenPartialHomeomorph (M × N) (E × F)} (hc : c ∈ atlas (E × F) (M × N))
    {p : M × N} (hp : p ∈ c.source) (u : TangentSpace 𝓘(ℝ,E × F) p) :
    mfderiv 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) c p (tangentJ p u) =
      modelJ (E × F) (mfderiv 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) c p u) := by
  letI : IsManifold 𝓘(ℂ,E × F) ω (M × N) := nativeComplexProductManifold
  exact tangentJ_actual_chart hc hp u

end Product

#print axioms complexAtlasTransition_contDiff
#print axioms complexAtlasTransition_analyticAt
#print axioms nativeRealManifoldOfComplex
#print axioms tangentJ_sq
#print axioms nativeRealChartDerivative_as_transition
#print axioms nativeRealChartDerivative_complex
#print axioms tangentJ_actual_chart
#print axioms nativeComplexProductManifold
#print axioms nativeRealProductManifold
#print axioms nativeProductChartAt
#print axioms nativeProductChartTransition
#print axioms nativeProductChartTransition_analytic
#print axioms nativeProductJ_split
#print axioms nativeProductJ_actual_chart

end CannasHarness.Ch17ActualKahlerProduct
