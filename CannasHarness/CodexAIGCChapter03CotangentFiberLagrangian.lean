import CannasHarness.CodexAIGCChapter03CotangentFiber
import CannasHarness.CodexAIGCUnnumbered04CotangentChartOverlap

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch03Cotangent

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "D₀" => (E →L[ℝ] ℝ)
local notation "V₀" => CotangentModel E
local notation "T₀" => CotangentBundle E M
local notation "I₀" => 𝓘(ℝ, CotangentModel E)
local notation "I₁" => 𝓘(ℝ, E →L[ℝ] ℝ)

private theorem fiberInclusion_chart (p : M) (ξ η : D₀) :
    let a := fiberInclusion (E := E) p ξ
    let C := chartAt V₀ a
    fiberInclusion p η ∈ C.source ∧ C (fiberInclusion p η) = (chartAt E p p, η) := by
  let e := trivializationAt D₀ (CotangentFiber E M) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ p
  have hxy : e (fiberInclusion p η) = (p, η) := by
    change e ⟨p, (e.continuousLinearEquivAt ℝ p hp).symm η⟩ = _
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ p hp,
      ContinuousLinearEquiv.apply_symm_apply]
  change fiberInclusion p η ∈ (chartAt (ModelProd E D₀) (fiberInclusion p ξ)).source ∧ _
  rw [FiberBundle.chartedSpace_chartAt]
  change fiberInclusion p η ∈ (e.toOpenPartialHomeomorph ≫ₕ
    (chartAt E p).prod (OpenPartialHomeomorph.refl D₀)).source ∧
    (e.toOpenPartialHomeomorph ≫ₕ (chartAt E p).prod (OpenPartialHomeomorph.refl D₀))
      (fiberInclusion p η) = (chartAt E p p, η)
  constructor
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨e.mem_source.mpr hp, ?_⟩
    change e (fiberInclusion p η) ∈ (chartAt E p).source ×ˢ Set.univ
    rw [hxy]
    exact ⟨mem_chart_source E p, Set.mem_univ η⟩
  · change (chartAt E p).prod (OpenPartialHomeomorph.refl D₀) (e (fiberInclusion p η)) = _
    rw [hxy]
    rfl

/-- The actual canonical two-form restricts to zero on a cotangent fibre:
the chart sends this inclusion to a fixed base coordinate and a free covector. -/
theorem fiberInclusion_pullback_canonical (p : M) :
    (Form.pullback (fiberInclusion (E := E) p)
      (canonicalCotangentForm (E := E) (M := M)) : Form D₀ D₀ 2) = 0 := by
  letI : IsManifold I₀ ∞ T₀ := by
    rw [modelWithCornersSelf_prod]
    exact Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ,E)) (F := D₀) (E := CotangentFiber E M)
  let f := fiberInclusion (E := E) p
  funext ξ
  let a := f ξ
  let C := chartAt V₀ a
  let k := C ∘ f
  let z := k ξ
  have hC (η : D₀) : f η ∈ C.source ∧ k η = (chartAt E p p, η) :=
    fiberInclusion_chart p ξ η
  have ht : z ∈ C.target := C.map_source (hC ξ).1
  have hk : k = fun η ↦ (chartAt E p p, η) := funext fun η ↦ (hC η).2
  have hd : HasFDerivAt k (ContinuousLinearMap.inr ℝ E D₀) ξ := by
    rw [hk]
    exact (hasFDerivAt_const (𝕜 := ℝ) (x := ξ) (c := chartAt E p p)).prodMk (hasFDerivAt_id ξ)
  have hs : MDifferentiableAt I₀ I₀ C.symm z :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := I₀) a) ht :
      ContMDiffAt I₀ I₀ ∞ C.symm z).mdifferentiableAt (by simp)
  have heq : C.symm ∘ k = f := funext fun η ↦ C.left_inv (hC η).1
  have hc := mfderiv_comp (f := k) (g := C.symm) ξ hs hd.differentiableAt.mdifferentiableAt
  rw [heq, mfderiv_eq_fderiv, hd.fderiv] at hc
  have hω := canonicalCotangentForm_inCotangentChart (E := E) a ht
  apply ContinuousAlternatingMap.ext
  intro v
  change canonicalCotangentForm a (fun i ↦ mfderiv I₁ I₀ f ξ (v i)) = 0
  rw [hc]
  change canonicalCotangentForm a
    (fun i ↦ mfderiv I₀ I₀ C.symm z (ContinuousLinearMap.inr ℝ E D₀ (v i))) = 0
  have hinv : C.symm z = a := C.left_inv (hC ξ).1
  rw [← hinv]
  change Form.inChart (canonicalCotangentForm (E := E) (M := M)) a z
    (fun i ↦ ContinuousLinearMap.inr ℝ E D₀ (v i)) = 0
  rw [hω]
  have hv : (fun i ↦ ContinuousLinearMap.inr ℝ E D₀ (v i)) =
      ![ContinuousLinearMap.inr ℝ E D₀ (v 0), ContinuousLinearMap.inr ℝ E D₀ (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, generatingCoordinateOmega_eval]
  change (show D₀ from v 1) 0 - (show D₀ from v 0) 0 = 0
  simp

/-- §§3.2–3.3: on a finite-dimensional smooth real manifold with closed points,
each literal fibre of the cotangent projection is a Lagrangian submanifold. -/
theorem fiberLagrangian [FiniteDimensional ℝ E] [T1Space M] (p : M) :
    fiberLagrangianStatement (E := E) p :=
  ⟨fiberInclusion_closedSmoothEmbedding p, fiberInclusion_pullback_canonical p, fiberInclusion_half_dimension⟩

end CannasHarness.Smooth.Ch03Cotangent
