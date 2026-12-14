import CannasHarness.HW23FiniteManifoldOneExterior
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Smoothness of the input one-form in actual native charts.
The hypothesis tests smoothness of its literal fibre evaluation on
the tangent bundle, exactly as in the germ algebra of HW23 1(a). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
open Set Topology Filter Bundle
open scoped BigOperators Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def constantModelVector (v : E) (q : E) : TangentBundle IM E :=
  ⟨q,v⟩

theorem constantModelVector_smooth (v : E) :
    ContMDiff IM (IM).tangent ∞ (constantModelVector v) := by
  refine contMDiff_iff.2 ⟨?_,?_⟩
  · exact (tangentBundleModelSpaceHomeomorph (I := IM)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  · intro x y
    have hs : ContDiff ℝ ∞ (fun q : E => (q,v)) := contDiff_id.prodMk contDiff_const
    refine hs.contDiffOn.congr fun q _ => ?_
    simp [mfld_simps,constantModelVector]

variable (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem standardExtChartTarget_open (x : M) : IsOpen (extChartAt IM x).target := by
  rw [extChartAt_target]
  simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,range_id] using (chartAt E x).open_target

theorem chartCovector_eval_smoothOn
    (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ)
    (hw : ContMDiff (IM).tangent IR ∞ (fun p : TangentBundle IM M => w p.1 p.2))
    (x : M) (v : E) :
    ContDiffOn ℝ ∞ (fun q : E => chartCovector M x w q v) (extChartAt IM x).target := by
  let c := (extChartAt IM x).symm
  let U := (extChartAt IM x).target
  have hc : ContMDiffOn IM IM ∞ c U := contMDiffOn_extChartAt_symm x
  have hd := hc.contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) ((uniqueDiffOn_extChartAt_target x).uniqueMDiffOn)
  have hh : ContMDiffOn IM (IM).tangent ∞
      (tangentMapWithin IM IM c U ∘ constantModelVector v) U :=
    hd.comp (constantModelVector_smooth v).contMDiffOn (fun _ hq => hq)
  refine (hw.comp_contMDiffOn hh).contDiffOn.congr fun q hq => ?_
  change (w (c q)).comp (mfderiv IM IM c q) v =
    w (c q) (mfderivWithin IM IM c U q v)
  rw [mfderivWithin_of_mem_nhds ((standardExtChartTarget_open M x).mem_nhds hq)]
  rfl

variable [FiniteDimensional ℝ E]

theorem chartCovector_smoothOn
    (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ)
    (hw : ContMDiff (IM).tangent IR ∞ (fun p : TangentBundle IM M => w p.1 p.2))
    (x : M) :
    ContDiffOn ℝ ∞ (chartCovector M x w) (extChartAt IM x).target := by
  let I := Fin (Module.finrank ℝ E)
  let e : I → E := modelFrame
  let ε : I → E →L[ℝ] ℝ := modelCoframe
  have hs (i : I) : ContDiffOn ℝ ∞ (fun q => chartCovector M x w q (e i) • ε i) (extChartAt IM x).target :=
    (chartCovector_eval_smoothOn M w hw x (e i)).smul_const (ε i)
  refine (ContDiffOn.sum (s := Finset.univ) (fun i _ => hs i)).congr (fun q _ => ?_)
  let L := chartCovector M x w q
  change L = ∑ i, L (e i) • ε i
  ext u
  simp only [sum_apply, smul_apply,smul_eq_mul]
  conv_rhs =>
    enter [2,i]
    rw [mul_comm,← smul_eq_mul,← map_smul]
  rw [← map_sum,modelCoframe_resolution u]

theorem chartCovector_differentiableAt
    (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ)
    (hw : ContMDiff (IM).tangent IR ∞ (fun p : TangentBundle IM M => w p.1 p.2))
    (x : M) {q : E} (hq : q ∈ (extChartAt IM x).target) :
    DifferentiableAt ℝ (chartCovector M x w) q :=
  ((chartCovector_smoothOn M w hw x).contDiffAt
     ((standardExtChartTarget_open M x).mem_nhds hq)).differentiableAt (by simp)

#print axioms constantModelVector_smooth
#print axioms standardExtChartTarget_open
#print axioms chartCovector_eval_smoothOn
#print axioms chartCovector_smoothOn
#print axioms chartCovector_differentiableAt

end CannasHarness.HW23
