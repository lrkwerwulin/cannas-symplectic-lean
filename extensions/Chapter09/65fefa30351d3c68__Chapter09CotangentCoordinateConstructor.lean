import CannasHarness.Chapter09NormalLiftCharts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09CotangentCoordinateConstructor
open Ch09NormalLiftCharts Ch09NormalChartMetric
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)

/-- Reinsert an actual covector from the fixed native chart, using
the genuine derivative of that chart, not an arbitrary bundle chart. -/
def ofChart (q₀ q : N) (ξ : StrongDual ℝ F) : CotangentBundle F N :=
  ⟨q,ξ.comp (mfderiv IF IF (chartAt F q₀) q)⟩

theorem covectorChart_ofChart (q₀ q : N) (hq : q∈(chartAt F q₀).source)
    (ξ : StrongDual ℝ F) : covectorChart q₀ (ofChart q₀ q ξ)=ξ := by
  ext u
  change (Bundle.Trivial.trivialization N ℝ).continuousLinearMapAt ℝ q
    (ξ ((mfderiv IF IF (chartAt F q₀) q)
      ((trivializationAt F (TangentSpace IF) q₀).symmL ℝ q u)))=ξ u
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  have h1 := congrArg (fun L : F →L[ℝ] F =>
    (show F →L[ℝ] F from mfderiv IF IF (chartAt F q₀) q) (L u)) (chartFrame_symmL q₀ q hq)
  exact congrArg ξ (h1.trans ((chartFrame q₀ q hq).symm_apply_apply u))

variable {D H P : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace H] {I : ModelWithCorners ℝ D H}
  [TopologicalSpace P] [ChartedSpace H P]

/-- A genuinely smooth coordinate covector profile gives an actual
smooth map into the native cotangent total space. -/
theorem ofChart_contMDiffAt {q : P → N} {ξ : P → StrongDual ℝ F} {p : P}
    (hq : ContMDiffAt I IF ∞ q p) (hξ : ContMDiffAt I 𝓘(ℝ,StrongDual ℝ F) ∞ ξ p) :
    ContMDiffAt I IC ∞ (fun x => ofChart (q p) (q x) (ξ x)) p := by
  rw [modelWithCornersSelf_prod]
  apply (contMDiffAt_hom_bundle (IB := IF) (IM := I) (n := ∞)
    (fun x => ofChart (q p) (q x) (ξ x))).mpr
  refine ⟨hq,?_⟩
  apply hξ.congr_of_eventuallyEq
  have hn : ∀ᶠ x in 𝓝 p, q x∈(chartAt F (q p)).source :=
    hq.continuousAt ((chartAt F (q p)).open_source.mem_nhds (mem_chart_source F (q p)))
  filter_upwards [hn] with x hx
  exact covectorChart_ofChart (q p) (q x) hx (ξ x)

#print axioms covectorChart_ofChart
#print axioms ofChart_contMDiffAt
end CannasHarness.Smooth.Ch09CotangentCoordinateConstructor
