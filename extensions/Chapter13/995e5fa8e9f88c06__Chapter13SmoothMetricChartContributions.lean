import CannasHarness.Chapter13MetricChartCutoff
import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-! New scoped reproof/adaptation of BookSmoothMetricChartContributions with independently reconstructed chart cutoff; not a recovered old provider. -/
/-! # Compactly supported positive-semidefinite chart metrics
A finite-coordinate Euclidean metric on the actual tangent bundle over a
chart, multiplied by the square of a real cutoff and extended by zero.
Its diagonal along every global smooth vector field is genuinely smooth.
This is local input for the original Corollary 12.7, not global metric
existence by itself. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace CannasHarness.Smooth.Ch13SmoothMetricChartContributions

open Ch13MetricChartCutoff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A chart supported scalar test function, with all closed support in
a prescribed open region of the manifold. -/
structure ChartWeight (U : Set M) where
  center : M
  scalar : E → ℝ
  smooth : ContDiff ℝ ∞ scalar
  compact : HasCompactSupport scalar
  chart_support : tsupport scalar ⊆ (chartAt E center).target
  region_support : (chartAt E center).symm '' tsupport scalar ⊆ U

variable {U : Set M}

def ChartWeight.carrier (A : ChartWeight (E := E) U) : Set M :=
  (chartAt E A.center).symm '' tsupport A.scalar

def ChartWeight.weight (A : ChartWeight (E := E) U) (q : M) : ℝ := by
  classical
  exact if q ∈ (chartAt E A.center).source then (A.scalar (chartAt E A.center q)) ^ 2 else 0

theorem ChartWeight.weight_outside (A : ChartWeight (E := E) U) (q : M)
    (hq : q ∉ A.carrier) : A.weight q = 0 := by
  classical
  by_cases hs : q ∈ (chartAt E A.center).source
  · have hz : A.scalar (chartAt E A.center q) = 0 := by
      by_contra hn
      exact hq ⟨chartAt E A.center q,subset_closure hn,(chartAt E A.center).left_inv hs⟩
    simp [ChartWeight.weight,hs,hz]
  · simp [ChartWeight.weight,hs]

theorem ChartWeight.weight_nonneg (A : ChartWeight (E := E) U) (q : M) : 0 ≤ A.weight q := by
  classical
  unfold ChartWeight.weight
  split
  · exact sq_nonneg _
  · exact le_rfl

variable [FiniteDimensional ℝ E]

/-- Genuine chart-local squared cutoffs with weight one on a neighborhood
of every point of an open region. The weight may vanish elsewhere. -/
theorem exists_chartWeight (hU : IsOpen U) {q : M} (hq : q ∈ U) :
    ∃ A : ChartWeight (E := E) U, ∃ V : Set M, IsOpen V ∧ q ∈ V ∧
      ∀ z ∈ V, z ∈ (chartAt E A.center).source ∧ A.weight z = 1 := by
  classical
  let e := chartAt E q
  have hqS : q ∈ e.source := mem_chart_source E q
  let Q := e.target ∩ e.symm ⁻¹' U
  have hQ : IsOpen Q := e.isOpen_inter_preimage_symm hU
  have hqQ : e q ∈ Q := ⟨e.map_source hqS, by simpa only [mem_preimage,e.left_inv hqS] using hq⟩
  obtain ⟨f,hf,hc,hsub,h1⟩ := exists_contDiff_cutoff hQ hqQ
  let A : ChartWeight (E := E) U :=
    ⟨q,f,hf,hc,hsub.trans inter_subset_left,by
      rintro _ ⟨y,hy,rfl⟩
      exact (hsub hy).2⟩
  have hS : e.source ∈ 𝓝 q := e.open_source.mem_nhds hqS
  have cont : ContinuousAt e q := e.continuousOn.continuousAt hS
  have hV : {z : M | z ∈ e.source ∧ f (e z) = 1} ∈ 𝓝 q :=
    (show ∀ᶠ z in 𝓝 q, z ∈ e.source from hS).and (cont.tendsto.eventually h1)
  obtain ⟨V,hVs,hVo,hqV⟩ := mem_nhds_iff.mp hV
  refine ⟨A,V,hVo,hqV,?_⟩
  intro z hz
  have h := hVs hz
  refine ⟨h.1,?_⟩
  simp [ChartWeight.weight,A,h.1,h.2,e]

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual tangent coordinates from the native smooth tangent-bundle
trivialization, with its linear map defined on each fiber. -/
def ChartWeight.coords (A : ChartWeight (E := E) U) (q : M) :
    TangentSpace IE q →L[ℝ] E :=
  (trivializationAt E (TangentSpace IE) A.center).continuousLinearMapAt ℝ q

private def chartCoordinate (A : ChartWeight (E := E) U) (q : M)
    (i : Fin (Module.finrank ℝ E)) : TangentSpace IE q →ₗ[ℝ] ℝ :=
  ((Module.finBasis ℝ E).coord i).comp (A.coords q).toLinearMap

/-- The weighted sum-of-squares bilinear form on each actual tangent fiber. -/
def ChartWeight.bilin (A : ChartWeight (E := E) U) (q : M) :
    LinearMap.BilinForm ℝ (TangentSpace IE q) :=
  A.weight q • ∑ i : Fin (Module.finrank ℝ E),
    (chartCoordinate A q i).smulRight (chartCoordinate A q i)

theorem ChartWeight.bilin_apply (A : ChartWeight (E := E) U) (q : M)
    (u v : TangentSpace IE q) :
    A.bilin q u v = A.weight q *
      ∑ i : Fin (Module.finrank ℝ E),
        (Module.finBasis ℝ E).coord i (A.coords q u) *
          (Module.finBasis ℝ E).coord i (A.coords q v) := by
  simp only [ChartWeight.bilin, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, smul_eq_mul, chartCoordinate, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]

theorem ChartWeight.bilin_symm (A : ChartWeight (E := E) U) (q : M)
    (u v : TangentSpace IE q) : A.bilin q u v = A.bilin q v u := by
  rw [A.bilin_apply,A.bilin_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem ChartWeight.bilin_diag_nonneg (A : ChartWeight (E := E) U) (q : M)
    (u : TangentSpace IE q) : 0 ≤ A.bilin q u u := by
  rw [A.bilin_apply]
  exact mul_nonneg (A.weight_nonneg q) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem ChartWeight.bilin_outside (A : ChartWeight (E := E) U) (q : M) (hq : q ∉ U) :
    A.bilin q = 0 := by
  have hc : q ∉ A.carrier := fun h => hq (A.region_support h)
  simp only [ChartWeight.bilin,A.weight_outside q hc,zero_smul]

theorem ChartWeight.bilin_diag_pos (A : ChartWeight (E := E) U) (q : M)
    (hs : q ∈ (chartAt E A.center).source) (hw : 0 < A.weight q)
    (u : TangentSpace IE q) (hu : u ≠ 0) : 0 < A.bilin q u u := by
  let τ := trivializationAt E (TangentSpace IE) A.center
  have hbase : q ∈ τ.baseSet := hs
  have hd : Function.Injective (A.coords q) := by
    change Function.Injective (τ.continuousLinearMapAt ℝ q)
    rw [← τ.coe_continuousLinearEquivAt_eq hbase]
    exact (τ.continuousLinearEquivAt ℝ q hbase).injective
  have hz : A.coords q u ≠ 0 := fun he => hu (hd (he.trans (map_zero (A.coords q)).symm))
  let b := Module.finBasis ℝ E
  have hn : ∃ i, b.coord i (A.coords q u) ≠ 0 := by
    by_contra! he
    apply hz
    apply b.ext_elem
    intro i
    simpa only [Module.Basis.coord_apply, map_zero, Finsupp.zero_apply] using he i
  obtain ⟨i,hi⟩ := hn
  rw [A.bilin_apply]
  apply mul_pos hw
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩

variable [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem ChartWeight.carrier_closed (A : ChartWeight (E := E) U) : IsClosed A.carrier :=
  (A.compact.image_of_continuousOn
    ((chartAt E A.center).continuousOn_symm.mono A.chart_support)).isClosed

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem ChartWeight.carrier_in_chart (A : ChartWeight (E := E) U) :
    A.carrier ⊆ (chartAt E A.center).source := by
  rintro _ ⟨y,hy,rfl⟩
  exact (chartAt E A.center).map_target (A.chart_support hy)

/-- The exact diagonal evaluation along any smooth tangent field is
globally smooth, including across the chart's boundary. -/
theorem ChartWeight.diagonal_smooth (A : ChartWeight (E := E) U)
    (X : SmoothVectorField E M) :
    ContMDiff IE IR ∞ (fun q : M => A.bilin q (X.atPoint q) (X.atPoint q)) := by
  classical
  let e := chartAt E A.center
  let τ := trivializationAt E (TangentSpace IE) A.center
  let s (q : M) : TangentBundle IE M := ⟨q,X.atPoint q⟩
  have hMaps : MapsTo s e.source τ.source := by
    intro q hq
    rw [TangentBundle.trivializationAt_source]
    exact hq
  have hτ : ContMDiffOn IE IE ∞ (fun q => (τ (s q)).2) e.source :=
    ((Bundle.Trivialization.contMDiffOn_iff (e := τ) hMaps).mp X.smooth.contMDiffOn).2
  have hD : ContMDiffOn IE IE ∞ (fun q => A.coords q (X.atPoint q)) e.source := by
    refine hτ.congr ?_
    intro q hq
    change τ.continuousLinearMapAt ℝ q (X.atPoint q) = (τ (⟨q,X.atPoint q⟩ : TangentBundle IE M)).2
    exact τ.continuousLinearMapAt_apply_of_mem (R := ℝ) hq (X.atPoint q)
  let b := Module.finBasis ℝ E
  let Li (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    (b.coord i).toContinuousLinearMap
  have hC (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn IE IR ∞ (fun q => Li i (A.coords q (X.atPoint q))) e.source :=
    (Li i).contMDiff.comp_contMDiffOn hD
  have hF : ContMDiffOn IE IR ∞ (fun q => A.scalar (e q)) e.source :=
    A.smooth.contMDiff.comp_contMDiffOn contMDiffOn_chart
  have hMul {f g : M → ℝ} (hf : ContMDiffOn IE IR ∞ f e.source)
      (hg : ContMDiffOn IE IR ∞ g e.source) :
      ContMDiffOn IE IR ∞ (fun q => f q * g q) e.source :=
    hf.smul hg
  have hSum : ContMDiffOn IE IR ∞
      (fun q => ∑ i : Fin (Module.finrank ℝ E),
        Li i (A.coords q (X.atPoint q)) * Li i (A.coords q (X.atPoint q))) e.source :=
    contMDiffOn_finsetSum (fun i _ => hMul (hC i) (hC i))
  have hin : ContMDiffOn IE IR ∞ (fun q : M => A.bilin q (X.atPoint q) (X.atPoint q)) e.source := by
    refine (hMul (hMul hF hF) hSum).congr ?_
    intro q hq
    rw [A.bilin_apply, ChartWeight.weight, if_pos hq, pow_two]
    simp only [Li,b,e,LinearMap.coe_toContinuousLinearMap']
  have hout : ContMDiffOn IE IR ∞ (fun q : M => A.bilin q (X.atPoint q) (X.atPoint q))
      A.carrierᶜ := by
    refine (contMDiffOn_const (c := (0 : ℝ))).congr ?_
    intro q hq
    rw [A.bilin_apply, A.weight_outside q hq, zero_mul]
  have hcover : e.source ∪ A.carrierᶜ = Set.univ := by
    apply eq_univ_of_forall
    intro q
    by_cases hq : q ∈ A.carrier
    · exact Or.inl (A.carrier_in_chart hq)
    · exact Or.inr hq
  exact contMDiff_of_contMDiffOn_union_of_isOpen hin hout hcover e.open_source A.carrier_closed.isOpen_compl

end CannasHarness.Smooth.Ch13SmoothMetricChartContributions
