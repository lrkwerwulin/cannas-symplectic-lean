import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Smooth finite products of the actual circle and ambient-valued monomials. -/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant
open Set Topology ChartedSpace
open scoped ContDiff Manifold BigOperators

/-- The finite product model is the ordinary finite product of normed spaces,
using the Mathlib product atlas. -/
def ch29FiniteProductCharts {ι V M : Type*} [Finite ι] [TopologicalSpace V]
    [TopologicalSpace M] [ChartedSpace V M] : ChartedSpace (ι → V) (ι → M) := by
  change ChartedSpace (ModelPi (fun _ : ι ↦ V)) (ι → M)
  infer_instance

/-- A finite product of real manifolds without boundary is a real manifold
in its actual product charts. -/
theorem ch29FiniteProductManifold {ι V M : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M] :
    letI := ch29FiniteProductCharts (ι := ι) (V := V) (M := M)
    IsManifold 𝓘(ℝ, ι → V) ∞ (ι → M) := by
  letI := ch29FiniteProductCharts (ι := ι) (V := V) (M := M)
  apply isManifold_of_contDiffOn
  intro e f he hf
  change ∃ a : ι → OpenPartialHomeomorph M V, a ∈ _ ∧ OpenPartialHomeomorph.pi a = e at he
  change ∃ b : ι → OpenPartialHomeomorph M V, b ∈ _ ∧ OpenPartialHomeomorph.pi b = f at hf
  obtain ⟨a, ha, rfl⟩ := he
  obtain ⟨b, hb, rfl⟩ := hf
  have h : ContDiffOn ℝ ∞ ((OpenPartialHomeomorph.pi a).symm.trans (OpenPartialHomeomorph.pi b))
      (((OpenPartialHomeomorph.pi a).symm.trans (OpenPartialHomeomorph.pi b)).source) := by
    apply contDiffOn_pi.mpr
    intro i z hz
    have haz : z i ∈ (a i).target := hz.1 i (mem_univ i)
    have hbz : (a i).symm (z i) ∈ (b i).source := hz.2 i (mem_univ i)
    have hA : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (a i).symm (z i) :=
      contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,V)) (ha i (mem_univ i))) haz
    have hB : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (b i) ((a i).symm (z i)) :=
      contMDiffAt_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,V)) (hb i (mem_univ i))) hbz
    have hab : ContDiffAt ℝ ∞ ((b i) ∘ (a i).symm) (z i) :=
      (hB.comp _ hA).contDiffAt
    exact (hab.comp z ((ContinuousLinearMap.proj (R := ℝ) i : (ι → V) →L[ℝ] V).contDiff.contDiffAt)).contDiffWithinAt
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    Function.comp_id, Function.id_comp, preimage_id, inter_univ] using h

abbrev ch29TorusModel (n : ℕ) := Fin n → EuclideanSpace ℝ (Fin 1)

def ch29TorusChartedSpace (n : ℕ) : ChartedSpace (ch29TorusModel n) (Fin n → Circle) :=
  ch29FiniteProductCharts

theorem ch29TorusIsManifold (n : ℕ) :
    letI := ch29TorusChartedSpace n
    IsManifold 𝓘(ℝ, ch29TorusModel n) ∞ (Fin n → Circle) := by
  letI := ch29TorusChartedSpace n
  exact ch29FiniteProductManifold

/-- Coordinate projection of the actual finite product atlas is smooth. -/
theorem ch29FiniteProduct_contMDiff_eval {ι V M : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M] (i : ι) :
    letI := ch29FiniteProductCharts (ι := ι) (V := V) (M := M)
    ContMDiff 𝓘(ℝ,ι → V) 𝓘(ℝ,V) ∞ (fun q : ι → M ↦ q i) := by
  letI := ch29FiniteProductCharts (ι := ι) (V := V) (M := M)
  letI := ch29FiniteProductManifold (ι := ι) (V := V) (M := M)
  intro p
  let C := chartAt (ι → V) p
  let c := chartAt V (p i)
  let pr : (ι → V) →L[ℝ] V := ContinuousLinearMap.proj i
  have hp : p ∈ C.source := mem_chart_source _ _
  have hpi : p i ∈ c.source := mem_chart_source _ _
  have hT : pr (C p) ∈ c.target := c.map_source hpi
  have hC : ContMDiffAt 𝓘(ℝ,ι → V) 𝓘(ℝ,ι → V) ∞ C p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hp
  have hc : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c.symm (pr (C p)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (p i)) hT
  have hctx := hc.comp p (pr.contDiff.contDiffAt.contMDiffAt.comp p hC)
  apply hctx.congr_of_eventuallyEq
  filter_upwards [C.open_source.mem_nhds hp] with q hq
  change q i = c.symm (c (q i))
  exact (c.left_inv (hq i (mem_univ i))).symm

/-- The actual circle-to-complex inclusion is smooth in the real
stereographic circle model. -/
theorem ch29Circle_contMDiff_coe :
    ContMDiff (M := Circle) 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ,ℂ) ∞
      (fun z : Circle ↦ (z : ℂ)) := by
  letI := finrank_real_complex_fact'
  exact contMDiff_coe_sphere

/-- Every integer monomial in the actual torus coordinates is smooth
as a map to the actual circle, including negative exponents. -/
theorem ch29TorusMonomial_contMDiff {n : ℕ} (m : Fin n → ℤ) :
    letI := ch29TorusChartedSpace n
    ContMDiff 𝓘(ℝ,ch29TorusModel n) 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) ∞
      (fun t : Fin n → Circle ↦ ∏ i : Fin n, t i ^ m i) := by
  letI := ch29TorusChartedSpace n
  intro t
  apply contMDiffAt_finset_prod
  intro i _
  have h : ContMDiffAt 𝓘(ℝ,ch29TorusModel n) 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) ∞
      (fun q : Fin n → Circle ↦ q i) t :=
    ch29FiniteProduct_contMDiff_eval i t
  cases hmi : m i with
  | ofNat k =>
    change ContMDiffAt _ _ _ (fun q : Fin n → Circle ↦ q i ^ (k : ℤ)) t
    simp only [zpow_natCast]
    exact h.pow k
  | negSucc k =>
    have he : (fun q : Fin n → Circle ↦ q i ^ Int.negSucc k) =
        fun q ↦ ((q i) ^ (k + 1 : ℕ))⁻¹ := by
      funext q
      rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [he]
    exact (h.pow (k + 1)).inv

#print axioms ch29FiniteProductManifold
#print axioms ch29TorusIsManifold
#print axioms ch29FiniteProduct_contMDiff_eval
#print axioms ch29TorusMonomial_contMDiff
end CannasHarness.Delzant
