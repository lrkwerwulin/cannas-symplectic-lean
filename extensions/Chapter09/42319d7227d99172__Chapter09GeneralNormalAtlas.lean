import CannasHarness.Chapter09GeneralNormalTrivialization
import CannasHarness.Chapter09NativeLocalTubular
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09GeneralNormalAtlas
open Ch09NativeNormalFiber Ch09NormalChartMetric Ch09NormalChartData Ch09GeneralNormalChartData
open Ch09NormalComplementResolver Ch09GeneralNormalFrames Ch09GeneralNormalTrivialization
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IZ" => ModelWithCorners.prod IF (ModelWithCorners.tangent IE)

def productChart (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p : N) :
    PartialDiffeomorph ((IF).prod 𝓘(ℝ,fixedNormal S g p)) IE (N×fixedNormal S g p) E ∞ :=
  (Ch09NativeLocalTubular.productChart (F := F) (fixedNormal S g p) p).trans
    (fixedSplit S g p).toDiffeomorph.toPartialDiffeomorph

def chart (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p : N) :
    OpenPartialHomeomorph (OrthogonalNormalBundle S g) E :=
  (localTriv S g p (data S g p)).trans (productChart S g p).toOpenPartialHomeomorph

theorem chart_source (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (n : OrthogonalNormalBundle S g) :
    n∈(chart S g p).source ↔ n.1.1∈(data S g p).domain := by
  constructor
  · exact fun h=>h.1
  · intro h
    refine ⟨h,?_⟩
    change forward S g p n∈(productChart S g p).source
    change (n.1.1∈(chartAt F p).source ∧
      (forward S g p n).2∈(univ : Set (fixedNormal S g p))) ∧
      ((chartAt F p) n.1.1,(forward S g p n).2)∈(univ : Set (F×fixedNormal S g p))
    exact ⟨⟨((data S g p).domain_patch h).1,mem_univ _⟩,mem_univ _⟩

def extension (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (z : N×TangentBundle IE M) : E :=
  productChart S g p (z.1,Ch09GeneralNormalTrivialization.extension S g p z)

theorem chart_extension (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (n : OrthogonalNormalBundle S g) :
    chart S g p n=extension S g p n.1 := rfl

theorem extension_smoothAt (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (n : OrthogonalNormalBundle S g) (hn : n∈(chart S g p).source) :
    ContMDiffAt IZ IE ∞ (extension S g p) n.1 := by
  have hq := (chart_source S g p n).mp hn
  have hb : n.1.2.proj∈(trivializationAt E (TangentSpace IE) (S.inclusion p)).baseSet := by
    rw [n.2.1]
    simpa [TangentBundle.trivializationAt_baseSet] using ((data S g p).domain_patch hq).2
  have hExt := Ch09GeneralNormalTrivialization.extension_smoothAt S g p (data S g p) n.1 hq hb
  have hp : (n.1.1,Ch09GeneralNormalTrivialization.extension S g p n.1)∈
      (productChart S g p).source := hn.2
  exact ((productChart S g p).contMDiffOn_toFun.contMDiffAt
    ((productChart S g p).open_source.mem_nhds hp)).comp n.1 (contMDiffAt_fst.prodMk hExt)

theorem inverse_ambient_smoothAt (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (y : E) (hy : y∈(chart S g p).target) :
    ContMDiffAt IE IZ ∞ (fun v : E=>((chart S g p).symm v).1) y := by
  let j := productChart S g p
  have hyj : y∈j.target := hy.1
  have hyp : (j.symm y).1∈(data S g p).domain := hy.2.1
  have hj := j.contMDiffOn_invFun.contMDiffAt (j.open_target.mem_nhds hyj)
  have ha := ambientLift_smoothAt S g p (data S g p) (j.symm y) hyp
  apply (ha.comp y hj).congr_of_eventuallyEq
  have hn : ∀ᶠ v : E in 𝓝 y,v∈(chart S g p).target := (chart S g p).open_target.mem_nhds hy
  exact hn.mono (fun v hv=>inverse_ambient S g p (data S g p) (j.symm v) hv.2.1)

@[implicit_reducible]
def nativeAtlas (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    ChartedSpace E (OrthogonalNormalBundle S g) where
  atlas := range (chart S g)
  chartAt n := chart S g n.1.1
  mem_chart_source n := (chart_source S g n.1.1 n).mpr (data S g n.1.1).center
  chart_mem_atlas n := mem_range_self n.1.1

/-- Actual smooth atlas for the original metric-normal subspace
topology in arbitrary codimension. No Lagrangian or symplectic input. -/
theorem native_manifold (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    IsManifold IE ∞ (OrthogonalNormalBundle S g) := by
  letI := nativeAtlas S g
  apply isManifold_of_contDiffOn IE ∞ (OrthogonalNormalBundle S g)
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,preimage_id,range_id,inter_univ]
  intro y hy
  have hInv := inverse_ambient_smoothAt S g p y hy.1
  have hExt := extension_smoothAt S g q ((chart S g p).symm y) hy.2
  have h := hExt.comp y hInv
  exact h.contDiffAt.contDiffWithinAt

#print axioms chart_source
#print axioms chart_extension
#print axioms extension_smoothAt
#print axioms inverse_ambient_smoothAt
#print axioms native_manifold
end CannasHarness.Smooth.Ch09GeneralNormalAtlas
