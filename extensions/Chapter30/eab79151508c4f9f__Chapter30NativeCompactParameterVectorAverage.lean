import CannasHarness.Chapter28CompactSmoothParameterAverage
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Native compact parameter charts for an actual smooth family over
one Euclidean base chart. Reuse the previously checked compact
smooth integral; supply its local coordinate hypotheses from the
true manifold chart of every parameter point. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14500000

noncomputable section
open Set Function Topology ChartedSpace Manifold MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Chapter28CompactSmoothParameterAverage
open CannasHarness.NativeMultiChartHaarDerivative

variable {E P G V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace G] [ChartedSpace P G] [IsManifold 𝓘(ℝ,P) ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The exact local parameter chart field of the verified compact
average follows from a true native jointly smooth family. -/
theorem native_joint_family_smoothParameterChart
    (F : E×G → V) (U : Set E) (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ,E).prod 𝓘(ℝ,P)) 𝓘(ℝ,V) ∞ F (U ×ˢ (univ : Set G)))
    (q : E×G) (hq : q.1∈U) :
    Nonempty (SmoothParameterChart (P:=P) F q) := by
  let e := extChartAt 𝓘(ℝ,P) q.2
  let O : Set (E×P) := U ×ˢ e.target
  let J : E×P → E×G := fun a => (a.1,e.symm a.2)
  let H : E×P → V := F ∘ J
  have hO : IsOpen O := hU.prod (isOpen_extChartAt_target q.2)
  have hJ : ContMDiffOn (𝓘(ℝ,E).prod 𝓘(ℝ,P)) (𝓘(ℝ,E).prod 𝓘(ℝ,P)) ∞ J O :=
    contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm q.2).comp
      contMDiffOn_snd (fun _ ha => ha.2))
  have hs : ContMDiffOn (𝓘(ℝ,E).prod 𝓘(ℝ,P)) 𝓘(ℝ,V) ∞ H O :=
    hF.comp hJ (fun a ha => ⟨ha.1,mem_univ (e.symm a.2)⟩)
  have hSmooth : ContDiffOn ℝ ∞ H O := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hs
    exact hs.contDiffOn
  refine ⟨⟨{
    U := U
    Vg := e.source
    O := O
    hU := hU
    hVg := isOpen_extChartAt_source q.2
    hO := hO
    hx := hq
    hg := mem_extChartAt_source q.2
    coordinate := e
    hcoord := continuousOn_extChartAt q.2
    F := H
    hF := hSmooth.of_le (by simp)
    hsub := fun x hx g hg => ⟨hx,e.map_source hg⟩
    agrees := ?_
    },hSmooth⟩⟩
  intro x _hx g hg
  change F (x,g)=F (x,e.symm (e g))
  rw [e.left_inv hg]

/-- Average the actual smooth manifold-valued parameter continuously
in a Euclidean base, with all chart smoothness hypotheses produced
from the original family. No externally supplied derivative family. -/
theorem native_joint_family_compact_average_contDiffOn [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [CompleteSpace V]
    (ν : Measure G) [IsFiniteMeasure ν] (hν : ν univ=1)
    (F : E×G → V) (U : Set E) (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ,E).prod 𝓘(ℝ,P)) 𝓘(ℝ,V) ∞ F (U ×ˢ (univ : Set G))) :
    ContDiffOn ℝ ∞ (fun y ↦ ∫ g, F (y,g) ∂ν) U :=
  contDiffOn_smoothParameterAverage (P:=P) ν hν hU F
    (fun q hq => native_joint_family_smoothParameterChart F U hU hF q hq.1)

#print axioms native_joint_family_smoothParameterChart
#print axioms native_joint_family_compact_average_contDiffOn
end CannasHarness.Smooth.Ch30ActualCircleCoupling
