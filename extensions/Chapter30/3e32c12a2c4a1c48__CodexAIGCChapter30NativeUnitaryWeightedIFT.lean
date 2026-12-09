import CannasHarness.CodexAIGCChapter30NativeOrientedWeightedLinearModel

/-! Combining the true Haar IFT with an oriented linear model,
without any original-model orthogonality hypothesis. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000

noncomputable section
open scoped ContDiff Manifold Topology InnerProductSpace BigOperators
open Module Set Filter Metric MeasureTheory
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision
open NativePositiveWeightedIFTChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] {a : NativeCircleAction E M} {p : M} {n : ℕ}

/-- Use an arbitrary genuine oriented linear conjugacy to assemble the
true nonlinear Haar IFT chart on the original manifold model. -/
def nativeWeightedIFTChart_of_linearModel (hp : p ∈ a.fixedLocus)
    (b₀ : Basis (Fin n × Fin 2) ℝ E) (B : NativeOrientedWeightedLinearModel a p b₀) :
    NativePositiveWeightedIFTChart a p b₀ := by
  let J := 𝓘(ℝ,E)
  let K := 𝓘(ℝ,Model n)
  let e := chartAt E p
  let c := nativeFixedPointEquivariantChart a hp
  let L := B.coordinate
  let Q := c.chart.trans L.toHomeomorph.toOpenPartialHomeomorph
  let T := B.coordinate.trans (nativeWeightedReference b₀)
  let F := nativeWeightedChartTransition b₀ p Q
  have hQsource : Q.source = c.chart.source := by
    rw [OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph_source]
    exact inter_univ _
  let S : Set E := e.target ∩ e.symm ⁻¹' c.chart.source
  have hS : IsOpen S := e.continuousOn_symm.isOpen_inter_preimage e.open_target c.chart.open_source
  have h0 : e p ∈ S := by
    refine ⟨e.map_source (mem_chart_source E p),?_⟩
    change e.symm (e p) ∈ c.chart.source
    rw [e.left_inv (mem_chart_source E p)]
    exact c.center_mem
  have hs : ContDiffOn ℝ ∞ F S := by
    apply contMDiffOn_iff_contDiffOn.mp
    change ContMDiffOn J J ∞ (T ∘ c.chart ∘ e.symm) S
    exact T.contDiff.contMDiff.comp_contMDiffOn
      (c.smooth.comp ((contMDiffOn_chart_symm (I := J) (x := p)).mono inter_subset_left)
        inter_subset_right)
  have hf0 : HasFDerivAt F (T : E →L[ℝ] E) (e p) := by
    have H := (T : E →L[ℝ] E).hasFDerivAt.comp (e p) c.writtenAtCenter_hasFDerivAt
    change HasFDerivAt F ((T : E →L[ℝ] E).comp (ContinuousLinearMap.id ℝ E)) (e p) at H
    rwa [ContinuousLinearMap.comp_id] at H
  let D : Set E := S ∩ (fun y => (fderiv ℝ F y).det) ⁻¹' Ioi (0 : ℝ)
  have hd : IsOpen D := by
    have h1 : ContinuousOn (fderiv ℝ F) S := (hs.fderiv_of_isOpen hS (m := 0) (by simp)).continuousOn
    have h2 : ContinuousOn (fun y => (fderiv ℝ F y).det) S :=
      (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E)).comp_continuousOn h1
    exact h2.isOpen_inter_preimage hS isOpen_Ioi
  have hD0 : e p ∈ D := by
    refine ⟨h0,?_⟩
    change 0 < (fderiv ℝ F (e p)).det
    rw [hf0.fderiv]
    exact B.det_pos
  let W : TopologicalSpace.Opens M :=
    ⟨e.source ∩ e ⁻¹' D,e.continuousOn.isOpen_inter_preimage e.open_source hd⟩
  have hW : p ∈ W := ⟨mem_chart_source E p,hD0⟩
  let U := circleInvariantCore a W
  let C := Q.restrOpen (U : Set M) U.isOpen
  have hCW {x : M} (hx : x ∈ U) : x ∈ e.source ∧ e x ∈ D :=
    circleInvariantCore_subset a W hx
  have hCU {x : M} (hx : x ∈ U) : x ∈ c.chart.source := by
    have H := (hCW hx).2.1.2
    change e.symm (e x) ∈ c.chart.source at H
    rwa [e.left_inv (hCW hx).1] at H
  have hsource (x : M) : x ∈ C.source ↔ x ∈ U := by
    change x ∈ Q.source ∩ (U : Set M) ↔ _
    rw [hQsource]
    exact ⟨fun h => h.2,fun h => ⟨hCU h,h⟩⟩
  have hcenter : p ∈ C.source := (hsource p).2 (circleInvariantCore_contains_fixed a W hp hW)
  have hzero : C p = 0 := by
    change L (c.chart p) = 0
    rw [c.center_zero,map_zero]
  have hstable (g : Circle) (x : M) (hx : x ∈ C.source) : a.act g x ∈ C.source :=
    (hsource _).2 (circleInvariantCore_stable a W g x ((hsource x).1 hx))
  have heq (g : Circle) (x : M) (hx : x ∈ C.source) :
      C (a.act g x) = blockRotate B.weight g (C x) := by
    change L (c.chart (a.act g x)) = blockRotate B.weight g (L (c.chart x))
    rw [c.equivariant g x (hCU ((hsource x).1 hx))]
    exact B.equivariant g _
  have hforward : ContMDiffOn J K ∞ C C.source := by
    change ContMDiffOn J K ∞ (L ∘ c.chart) C.source
    exact L.contDiff.contMDiff.comp_contMDiffOn (c.smooth.mono (fun y hy => hCU ((hsource y).1 hy)))
  have hback : ContMDiffOn K J ∞ C.symm C.target := by
    change ContMDiffOn K J ∞ (c.chart.symm ∘ L.symm) C.target
    apply c.smooth_inv.comp L.symm.contDiff.contMDiff.contMDiffOn
    intro y hy
    let x := C.symm y
    have hx : x ∈ C.source := C.map_target hy
    have hxy : L (c.chart x) = y := C.right_inv hy
    change L.symm y ∈ c.chart.target
    rw [← hxy,L.symm_apply_apply]
    exact c.chart.map_source (hCU ((hsource x).1 hx))
  refine ⟨C,B.weight,B.weight_nonzero,hcenter,hzero,
    fun x hx => (hCW ((hsource x).1 hx)).1,hstable,heq,hforward,hback,?_⟩
  intro x hx
  exact (hCW ((hsource x).1 hx)).2.2


theorem exists_nativeWeightedIFTChart_unitarized (hp : p ∈ a.fixedLocus)
    (hi : ∀ᶠ x in 𝓝 p, x ∈ a.fixedLocus → x = p)
    (j : Fin n) (b₀ : Basis (Fin n × Fin 2) ℝ E) :
    Nonempty (NativePositiveWeightedIFTChart a p b₀) := by
  obtain ⟨B⟩ := exists_nativeOrientedWeightedLinearModel b₀ hp hi j
  exact ⟨nativeWeightedIFTChart_of_linearModel hp b₀ B⟩

end CannasHarness.Smooth.NativeCartanExcision
