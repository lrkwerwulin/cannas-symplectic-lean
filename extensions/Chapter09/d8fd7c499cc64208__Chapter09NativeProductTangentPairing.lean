import CannasHarness.Chapter03GraphLagrangianComplete
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeProductTangentPairing
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,E×E)
local notation "TM" => TangentBundle IE M
local notation "TP" => TangentBundle IP (M×M)
local instance productCharts : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance
local instance productManifold : IsManifold IP ∞ (M×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod M M

/-- The ACTUAL native product tangent vector, allowing unrelated base points. -/
def pairTangent (z : TM×TM) : TP := ⟨(z.1.proj,z.2.proj),(z.1.snd,z.2.snd)⟩

/-- Exact actual tangent trivialization coefficients for product pairing,
derived from the genuine product chart derivative. -/
theorem pair_coordinates (a b : M) (z : TM×TM)
    (ha : z.1.proj ∈ (chartAt E a).source) (hb : z.2.proj ∈ (chartAt E b).source) :
    ((trivializationAt (E×E) (TangentSpace IP) (a,b)) (pairTangent z)).2 =
      (((trivializationAt E (TangentSpace IE) a) z.1).2,
       ((trivializationAt E (TangentSpace IE) b) z.2).2) := by
  let ca := chartAt E a
  let cb := chartAt E b
  let ua := chartAt E z.1.proj
  let ub := chartAt E z.2.proj
  let ga : E→E := ca ∘ ua.symm
  let gb : E→E := cb ∘ ub.symm
  have haInv : ContMDiffAt IE IE ∞ ua.symm (ua z.1.proj) :=
    (contMDiffOn_chart_symm (I := IE) (n := ∞) (x := z.1.proj)).contMDiffAt
      (ua.open_target.mem_nhds (mem_chart_target E z.1.proj))
  have hbInv : ContMDiffAt IE IE ∞ ub.symm (ub z.2.proj) :=
    (contMDiffOn_chart_symm (I := IE) (n := ∞) (x := z.2.proj)).contMDiffAt
      (ub.open_target.mem_nhds (mem_chart_target E z.2.proj))
  have haChart : ContMDiffAt IE IE ∞ ca z.1.proj :=
    (contMDiffOn_chart (I := IE) (n := ∞) (x := a)).contMDiffAt (ca.open_source.mem_nhds ha)
  have hbChart : ContMDiffAt IE IE ∞ cb z.2.proj :=
    (contMDiffOn_chart (I := IE) (n := ∞) (x := b)).contMDiffAt (cb.open_source.mem_nhds hb)
  have hga : DifferentiableAt ℝ ga (ua z.1.proj) :=
    (contMDiffAt_iff_contDiffAt.mp
      (haChart.comp_of_eq haInv (ua.left_inv (mem_chart_source E z.1.proj)))).differentiableAt (by simp)
  have hgb : DifferentiableAt ℝ gb (ub z.2.proj) :=
    (contMDiffAt_iff_contDiffAt.mp
      (hbChart.comp_of_eq hbInv (ub.left_inv (mem_chart_source E z.2.proj)))).differentiableAt (by simp)
  simp only [TangentBundle.trivializationAt_apply,pairTangent,
    OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,range_id,
    Function.id_comp,Function.comp_id]
  change (fderivWithin ℝ (Prod.map ga gb) univ (ua z.1.proj,ub z.2.proj))
      ((show E from z.1.snd),(show E from z.2.snd)) =
    ((fderivWithin ℝ ga univ (ua z.1.proj)) (show E from z.1.snd),
     (fderivWithin ℝ gb univ (ub z.2.proj)) (show E from z.2.snd))
  rw [fderivWithin_univ,fderivWithin_univ,fderivWithin_univ,(HasFDerivAt.prodMap (ua z.1.proj,ub z.2.proj) hga.hasFDerivAt hgb.hasFDerivAt).fderiv]
  rfl

/-- Genuine continuity into the ORIGINAL native product tangent topology;
no product-tangent homeomorphism or coefficient identity is assumed. -/
theorem pairTangent_continuous : Continuous (pairTangent (E := E) (M := M)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply (FiberBundle.continuousAt_totalSpace (E×E) (pairTangent (E := E) (M := M))).mpr
  have hBaseA : Continuous (fun w : TM×TM => w.1.proj) :=
    (FiberBundle.continuous_proj E (TangentSpace IE)).comp continuous_fst
  have hBaseB : Continuous (fun w : TM×TM => w.2.proj) :=
    (FiberBundle.continuous_proj E (TangentSpace IE)).comp continuous_snd
  refine ⟨(hBaseA.prodMk hBaseB).continuousAt,?_⟩
  let a := z.1.proj
  let b := z.2.proj
  let ea := trivializationAt E (TangentSpace IE) a
  let eb := trivializationAt E (TangentSpace IE) b
  have ha : ContinuousAt (fun w : TM×TM => (ea w.1).2) z :=
    (ea.continuousAt (ea.mem_source.mpr (mem_chart_source E a))).snd.comp continuous_fst.continuousAt
  have hb : ContinuousAt (fun w : TM×TM => (eb w.2).2) z :=
    (eb.continuousAt (eb.mem_source.mpr (mem_chart_source E b))).snd.comp continuous_snd.continuousAt
  have hNear : ∀ᶠ w : TM×TM in 𝓝 z,
      w.1.proj ∈ (chartAt E a).source ∧ w.2.proj ∈ (chartAt E b).source :=
    inter_mem (hBaseA.continuousAt ((chartAt E a).open_source.mem_nhds (mem_chart_source E a)))
      (hBaseB.continuousAt ((chartAt E b).open_source.mem_nhds (mem_chart_source E b)))
  exact (ha.prodMk hb).congr_of_eventuallyEq
    (hNear.mono (fun w hw => pair_coordinates a b w hw.1 hw.2))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The ACTUAL tangent map of graph(f) is the genuine pairing of the
original tangent vector and native tangentMap f. -/
theorem tangent_graph (f : M→M) (hf : ContMDiff IE IE ∞ f) (q : TM) :
    tangentMap IE IP (Ch03GraphLagrangianComplete.graph f) q =
      pairTangent (q,tangentMap IE IE f q) := by
  rcases q with ⟨p,v⟩
  change (⟨(p,f p),(show E→L[ℝ](E×E) from mfderiv IE IP (Ch03GraphLagrangianComplete.graph f) p) v⟩ : TP) =
    ⟨(p,f p),(v,(show E→L[ℝ]E from mfderiv IE IE f p) v)⟩
  rw [Ch03GraphLagrangianComplete.graph_derivative f hf p]
  rfl

#print axioms pair_coordinates
#print axioms pairTangent_continuous
#print axioms tangent_graph
end CannasHarness.Smooth.Ch09NativeProductTangentPairing
