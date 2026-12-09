import CannasHarness.CodexAIGCUnnumbered30RealCoordinateDensity
import CannasHarness.CodexAIGCUnnumbered29GlobalForm

/-! Reindexed Delzant atlas and symplectic form in the textbook real model. -/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Set Filter Topology ChartedSpace MeasureTheory CannasHarness.Smooth
open scoped ContDiff Manifold

variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local notation "E₀" => (Fin n → ℂ)
local notation "R₀" => RealCoordinates (2 * n)
local notation "Q₀" => ch29KernelOrbitQuotient v bounds

/-- The same chart, postcomposed with the exact textbook coordinate map. -/
def ch30RealVertexChart (c : Ch29VertexChartData v bounds) :
    OpenPartialHomeomorph Q₀ R₀ :=
  (ch29VertexPartialHomeomorph c).trans (ch30RealCoordinateEquiv n).toHomeomorph.toOpenPartialHomeomorph

theorem ch30RealVertexChart_source (c : Ch29VertexChartData v bounds) :
    (ch30RealVertexChart c).source = (ch29VertexPartialHomeomorph c).source := by
  simp [ch30RealVertexChart, OpenPartialHomeomorph.trans_source]

theorem ch30RealVertexChart_target (c : Ch29VertexChartData v bounds) :
    (ch30RealVertexChart c).target =
      (ch30RealCoordinateEquiv n).symm ⁻¹' (ch29VertexPartialHomeomorph c).target := by
  simp [ch30RealVertexChart, OpenPartialHomeomorph.trans_target]

theorem ch30RealVertexChart_apply (c : Ch29VertexChartData v bounds) (p : Q₀) :
    ch30RealVertexChart c p = ch30RealCoordinateEquiv n (ch29VertexPartialHomeomorph c p) := rfl

theorem ch30RealVertexChart_symm_apply (c : Ch29VertexChartData v bounds) (y : R₀) :
    (ch30RealVertexChart c).symm y =
      (ch29VertexPartialHomeomorph c).symm ((ch30RealCoordinateEquiv n).symm y) := rfl

/-- The real-coordinate atlas has the same actual chart sources. -/
def ch30RealVertexChartedSpace
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    ChartedSpace R₀ Q₀ := by
  letI := ch29VertexChartedSpace hD hF
  have H (p : Q₀) : ∃ c : Ch29VertexChartData v bounds, p ∈ (ch29VertexPartialHomeomorph c).source := by
    obtain ⟨c,hc⟩ := chart_mem_atlas E₀ p
    exact ⟨c, by rw [hc]; exact mem_chart_source E₀ p⟩
  exact
    { atlas := range ch30RealVertexChart
      chartAt := fun p ↦ ch30RealVertexChart (H p).choose
      mem_chart_source := fun p ↦ by
        rw [ch30RealVertexChart_source]
        exact (H p).choose_spec
      chart_mem_atlas := fun p ↦ ⟨(H p).choose,rfl⟩ }

private theorem realTransition_source (a b : Ch29VertexChartData v bounds) :
    ((ch30RealVertexChart a).symm.trans (ch30RealVertexChart b)).source =
      (ch30RealCoordinateEquiv n).symm ⁻¹'
        (((ch29VertexPartialHomeomorph a).symm.trans (ch29VertexPartialHomeomorph b)).source) := by
  ext y
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    ch30RealVertexChart_target, ch30RealVertexChart_source, mem_inter_iff, mem_preimage,
    ch30RealVertexChart_symm_apply]

private theorem realTransition_eq (a b : Ch29VertexChartData v bounds) :
    ((((ch30RealVertexChart a).symm.trans (ch30RealVertexChart b)) : R₀ → R₀)) =
      (ch30RealCoordinateEquiv n) ∘
        ((ch29VertexPartialHomeomorph a).symm.trans (ch29VertexPartialHomeomorph b)) ∘
        (ch30RealCoordinateEquiv n).symm := rfl

/-- Reindexing by a continuous linear equivalence keeps every actual
vertex transition smooth on its source. -/
theorem ch30RealVertexTransitions_smooth (a b : Ch29VertexChartData v bounds) :
    ContDiffOn ℝ ∞ ((ch30RealVertexChart a).symm.trans (ch30RealVertexChart b))
      ((ch30RealVertexChart a).symm.trans (ch30RealVertexChart b)).source := by
  rw [realTransition_eq, realTransition_source]
  let e := ch30RealCoordinateEquiv n
  exact e.toContinuousLinearMap.contDiff.comp_contDiffOn
    ((ch29VertexPartialTransitions_smooth a b).comp e.symm.toContinuousLinearMap.contDiff.contDiffOn
      (fun _ hh ↦ hh))

theorem ch30RealVertexIsManifold
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch30RealVertexChartedSpace hD hF
    IsManifold 𝓘(ℝ,R₀) ∞ Q₀ := by
  letI := ch30RealVertexChartedSpace hD hF
  apply isManifold_of_contDiffOn
  intro a b ha hb
  obtain ⟨c,rfl⟩ := ha
  obtain ⟨e,rfl⟩ := hb
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    Function.comp_id, Function.id_comp, preimage_id, inter_univ] using ch30RealVertexTransitions_smooth c e

/-- The actual conjugated reindexed transitions preserve the transported
standard tensor, by the chain rule and the original Ω transition theorem. -/
theorem ch30RealVertexTransitions_preserve (a b : Ch29VertexChartData v bounds)
    (y : R₀) (hy : y ∈ ((ch30RealVertexChart a).symm.trans (ch30RealVertexChart b)).source) :
    (ch30RealStandardTensor n).compContinuousLinearMap
      (fderiv ℝ ((ch30RealVertexChart a).symm.trans (ch30RealVertexChart b)) y) =
        ch30RealStandardTensor n := by
  let e := ch30RealCoordinateEquiv n
  let t := (ch29VertexPartialHomeomorph a).symm.trans (ch29VertexPartialHomeomorph b)
  let w := e.symm y
  have hw : w ∈ t.source := by rw [realTransition_source] at hy; exact hy
  have hd : DifferentiableAt ℝ t w :=
    (((ch29VertexPartialTransitions_smooth a b) w hw).contDiffAt (t.open_source.mem_nhds hw)).differentiableAt (by simp)
  have h₁ := fderiv_comp y hd e.symm.toContinuousLinearMap.differentiableAt
  have h₂ := fderiv_comp y e.toContinuousLinearMap.differentiableAt
    (hd.comp y e.symm.toContinuousLinearMap.differentiableAt)
  have he₁ : fderiv ℝ (fun x ↦ e.symm x) y = e.symm.toContinuousLinearMap := e.symm.toContinuousLinearMap.fderiv
  have he₂ : fderiv ℝ (fun x ↦ e x) (t w) = e.toContinuousLinearMap := e.toContinuousLinearMap.fderiv
  have hc : fderiv ℝ (e ∘ t ∘ e.symm) y =
      e.toContinuousLinearMap.comp ((fderiv ℝ t w).comp e.symm.toContinuousLinearMap) := by
    rw [show (e : E₀ → R₀) ∘ t ∘ e.symm = e ∘ (t ∘ e.symm) from rfl]
    change fderiv ℝ (e ∘ (t ∘ e.symm)) y = _
    have h₂' : fderiv ℝ (e ∘ (t ∘ e.symm)) y =
        (fderiv ℝ (fun x ↦ e x) (t w)).comp (fderiv ℝ (t ∘ e.symm) y) := h₂
    have h₁' : fderiv ℝ (t ∘ e.symm) y =
        (fderiv ℝ t w).comp (fderiv ℝ (fun x ↦ e.symm x) y) := h₁
    rw [h₂', h₁', he₁, he₂]
  rw [realTransition_eq, show (ch30RealCoordinateEquiv n) ∘
      ((ch29VertexPartialHomeomorph a).symm.trans (ch29VertexPartialHomeomorph b)) ∘
      (ch30RealCoordinateEquiv n).symm = e ∘ t ∘ e.symm from rfl, hc]
  have ht := ch29VertexPartialTransition_preserves_stdForm a b w hw
  calc
    _ = ((delzantCoordinateStdForm (Fin n)).compContinuousLinearMap
        (fderiv ℝ t w)).compContinuousLinearMap e.symm.toContinuousLinearMap := by
      ext u
      change delzantCoordinateStdForm (Fin n)
        (fun i ↦ e.symm (e (fderiv ℝ t w (e.symm (u i))))) =
        delzantCoordinateStdForm (Fin n) (fun i ↦ fderiv ℝ t w (e.symm (u i)))
      simp only [ContinuousLinearEquiv.symm_apply_apply]
    _ = _ := by rw [ht]; rfl

/-- The global tensor constructed using the very same quotient and the
transported coordinate basis. -/
def ch30RealGlobalForm (hD : IsDelzant (halfspacePolytope v bounds))
    (hF : IsFacetPresentation v bounds) :
    letI := ch30RealVertexChartedSpace hD hF
    Form R₀ Q₀ 2 :=
  letI := ch30RealVertexChartedSpace hD hF
  ch29FormOfConstantCoordinateTensor (ch30RealStandardTensor n)

theorem ch30RealGlobalForm_inAtlas
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (c : Ch29VertexChartData v bounds) (y : R₀) (hy : y ∈ (ch30RealVertexChart c).target) :
    letI := ch30RealVertexChartedSpace hD hF
    Form.pullback (E := R₀) (F := R₀) (ch30RealVertexChart c).symm
      (ch30RealGlobalForm hD hF) y = ch30RealStandardTensor n := by
  letI := ch30RealVertexChartedSpace hD hF
  let _ := ch30RealVertexIsManifold hD hF
  apply ch29FormOfConstantCoordinateTensor_inAtlas _ _ _ _ y hy
  · intro e f he hf z hz
    obtain ⟨a,rfl⟩ := he
    obtain ⟨b,rfl⟩ := hf
    exact ch30RealVertexTransitions_preserve a b z hz
  · exact ⟨c,rfl⟩

theorem ch30RealGlobalForm_isSymplectic
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch30RealVertexChartedSpace hD hF
    Form.IsSymplectic (ch30RealGlobalForm hD hF) := by
  letI := ch30RealVertexChartedSpace hD hF
  let _ := ch30RealVertexIsManifold hD hF
  let I := 𝓘(ℝ,R₀)
  let eta := ch30RealStandardTensor n
  have hChart (p : Q₀) (z : R₀) (hz : z ∈ (chartAt R₀ p).target) :
      Form.inChart (ch30RealGlobalForm hD hF) p z = eta := by
    have hm : chartAt R₀ p ∈ atlas R₀ Q₀ := chart_mem_atlas R₀ p
    obtain ⟨c,hc⟩ := hm
    change Form.pullback (E := R₀) (F := R₀) (chartAt R₀ p).symm
      (ch30RealGlobalForm hD hF) z = eta
    rw [← hc]
    exact ch30RealGlobalForm_inAtlas hD hF c z (hc.symm ▸ hz)
  refine ⟨?_,?_,?_⟩
  · intro p
    exact contDiffOn_const.congr (hChart p)
  · intro p z hz
    rw [extDerivWithin_congr' (hChart p) hz]
    simp only [extDerivWithin, fderivWithin_const]
    ext w
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · intro p u hu
    have hDchart : (mfderiv I I (chartAt R₀ p) p : R₀ →L[ℝ] R₀) =
        ContinuousLinearMap.id ℝ R₀ := by
      have hh := mfderiv_extChartAt_self (I := I) (x := p)
      rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] at hh
      exact hh
    let e := ch30RealCoordinateEquiv n
    have hZero : e.symm u = 0 := by
      apply delzantCoordinateStdForm_nondegenerate
      intro w
      have h := hu (e w)
      unfold Form.eval₂ ch30RealGlobalForm ch29FormOfConstantCoordinateTensor at h
      rw [hDchart] at h
      have ht : (fun i ↦ e.symm (![u, e w] i)) = ![e.symm u,w] := by
        funext i
        fin_cases i
        · rfl
        · exact e.symm_apply_apply w
      change delzantCoordinateStdForm (Fin n) (fun i ↦ e.symm (![u,e w] i)) = 0 at h
      rwa [ht] at h
    exact e.symm.injective (hZero.trans e.symm.map_zero.symm)

def ch30RealVertexSymplecticForm
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch30RealVertexChartedSpace hD hF
    letI := ch30RealVertexIsManifold hD hF
    SymplecticForm R₀ Q₀ :=
  letI := ch30RealVertexChartedSpace hD hF
  letI := ch30RealVertexIsManifold hD hF
  ⟨ch30RealGlobalForm hD hF, ch30RealGlobalForm_isSymplectic hD hF⟩

#print axioms ch30RealVertexIsManifold
#print axioms ch30RealVertexTransitions_preserve
#print axioms ch30RealGlobalForm_inAtlas
#print axioms ch30RealVertexSymplecticForm

end CannasHarness.Delzant
