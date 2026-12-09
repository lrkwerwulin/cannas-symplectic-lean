import CannasHarness.CodexAIGCChapter26WeightedCylinder

/-! §26.2 PDF173:b007 prerequisite: genuine all-order spatial smoothness
of compact manifold-parameter Bochner integrals and the actual averaged primitive. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch26InvariantExtension

universe u
section Kernel
variable {P E B : Type u} {T : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace T] [ChartedSpace P T]

def compactChartSpatialDerivative (F : T × E → B) (tx : T × E) : E →L[ℝ] B :=
  fderiv ℝ (fun y => F (tx.1,y)) tx.2

theorem compactChartKernel_regular {s : Set E} (hs : IsOpen s) (F : T × E → B)
    (hF : ∀ g : T, ContDiffOn ℝ ∞ (fun z : P × E => F ((chartAt P g).symm z.1,z.2))
      ((chartAt P g).target ×ˢ s)) :
    ContinuousOn F (univ ×ˢ s) ∧
      ∀ (g : T) (y : E), y ∈ s →
        HasFDerivAt (fun z => F (g,z)) (compactChartSpatialDerivative F (g,y)) y := by
  have H (g : T) (y : E) (hy : y ∈ s) :
      ContinuousAt (F) (g,y) ∧
      HasFDerivAt (fun z => F (g,z)) (compactChartSpatialDerivative F (g,y)) y := by
    let c := chartAt P g
    let S := c.target ×ˢ s
    let K (z : P × E) := F (c.symm z.1,z.2)
    let V (z : T × E) := (c z.1,z.2)
    let J := ContinuousLinearMap.inr ℝ P E
    let Q (z : P × E) := (fderiv ℝ K z).comp J
    have hS : IsOpen S := c.open_target.prod hs
    have hK : ContDiffOn ℝ ∞ K S := hF g
    have hg : g ∈ c.source := mem_chart_source P g
    have hV : ContinuousAt V (g,y) :=
      ((c.continuousAt hg).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    have hz : V (g,y) ∈ S := ⟨c.map_source hg,hy⟩
    have hnear : ∀ᶠ z : T × E in 𝓝 (g,y), z.1 ∈ c.source ∧ z.2 ∈ s :=
      (c.open_source.prod hs).mem_nhds (show (g,y) ∈ c.source ×ˢ s from ⟨hg,hy⟩)
    have hD (q : T) (w : E) (hq : q ∈ c.source) (hw : w ∈ s) :
        HasFDerivAt (fun z => F (q,z)) (Q (c q,w)) w := by
      let j : E → P × E := fun z => (c q,z)
      have hj : HasFDerivAt j J w := (hasFDerivAt_const (c q) w).prodMk (hasFDerivAt_id w)
      have hqp : (c q,w) ∈ S := ⟨c.map_source hq,hw⟩
      have hk := ((hK (c q,w) hqp).contDiffAt (hS.mem_nhds hqp)).differentiableAt (by simp)
      have hh := hk.hasFDerivAt.comp w hj
      have heq : K ∘ j = fun z => F (q,z) := by
        funext z
        change F (c.symm (c q),z) = _
        rw [c.left_inv hq]
      rwa [heq] at hh
    refine ⟨?_,?_⟩
    · have hC : ContinuousAt (K ∘ V) (g,y) :=
        ((hK _ hz).contDiffAt (hS.mem_nhds hz)).continuousAt.comp hV
      apply hC.congr
      filter_upwards [hnear] with z hz
      change F (c.symm (c z.1),z.2) = _
      rw [c.left_inv hz.1]
    · have hd := hD g y hg hy
      change HasFDerivAt _ (fderiv ℝ (fun z => F (g,z)) y) y
      rw [hd.fderiv]
      exact hd
  exact ⟨fun z hz => (H z.1 z.2 hz.2).1.continuousWithinAt,
    fun g y hy => (H g y hy).2⟩

/-- Spatial differentiation preserves joint smoothness in each genuine
parameter chart, with the parameter held fixed. -/
theorem compactChartSpatialDerivative_joint {s : Set E} (hs : IsOpen s)
    (F : T × E → B)
    (hF : ∀ g : T, ContDiffOn ℝ ∞ (fun z : P × E => F ((chartAt P g).symm z.1,z.2))
      ((chartAt P g).target ×ˢ s)) :
    ∀ g : T, ContDiffOn ℝ ∞
      (fun z : P × E => compactChartSpatialDerivative F ((chartAt P g).symm z.1,z.2))
      ((chartAt P g).target ×ˢ s) := by
  intro g
  let c := chartAt P g
  let S := c.target ×ˢ s
  let K (z : P × E) := F (c.symm z.1,z.2)
  let J := ContinuousLinearMap.inr ℝ P E
  let Q (z : P × E) := (fderiv ℝ K z).comp J
  have hS : IsOpen S := c.open_target.prod hs
  have hK : ContDiffOn ℝ ∞ K S := hF g
  have hQ : ContDiffOn ℝ ∞ Q S :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hS).mp hK).2.clm_comp contDiffOn_const
  apply hQ.congr
  rintro ⟨x,y⟩ hz
  let j : E → P × E := fun w => (x,w)
  have hj : HasFDerivAt j J y := (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hk := ((hK (x,y) hz).contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
  exact (hk.hasFDerivAt.comp y hj).fderiv

variable [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  {μ : Measure T} [IsFiniteMeasure μ] [FiniteDimensional ℝ E]

/-- A finite-measure Bochner integral over a compact parameter manifold is
C∞ in the spatial variables if the kernel is jointly C∞ in every parameter
chart. Uniform domination at each induction step is derived, not assumed. -/
theorem compactChartKernel_contDiffOn [CompleteSpace B] {s : Set E} (hs : IsOpen s)
    (F : T × E → B)
    (hF : ∀ g : T, ContDiffOn ℝ ∞ (fun z : P × E => F ((chartAt P g).symm z.1,z.2))
      ((chartAt P g).target ×ˢ s)) :
    ContDiffOn ℝ ∞ (fun y => ∫ g, F (g,y) ∂μ) s := by
  have deriv {B' : Type u} [NormedAddCommGroup B'] [NormedSpace ℝ B']
      (F : T × E → B')
      (hF : ∀ g : T, ContDiffOn ℝ ∞ (fun z : P × E => F ((chartAt P g).symm z.1,z.2))
        ((chartAt P g).target ×ˢ s)) (y : E) (hy : y ∈ s) :
      HasFDerivAt (fun z => ∫ g, F (g,z) ∂μ)
        (∫ g, compactChartSpatialDerivative F (g,y) ∂μ) y := by
    have h := compactChartKernel_regular hs F hF
    have h' := compactChartKernel_regular hs _ (compactChartSpatialDerivative_joint hs F hF)
    exact compactKernel_hasFDerivAt hs F _ h.1 h'.1 h.2 hy
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing B with
  | zero =>
      apply contDiffOn_zero.mpr
      intro x hx
      exact (deriv F hF x hx).continuousAt.continuousWithinAt
  | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
      refine ⟨fun x hx => (deriv F hF x hx).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      apply (ih (compactChartSpatialDerivative F) (compactChartSpatialDerivative_joint hs F hF)).congr
      intro x hx
      exact (deriv F hF x hx).fderiv
end Kernel

section Weighted
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IH" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,D)))
local notation "μH" => (Ch26CEH1.whiteheadCompactHaar (G := G))

/-- The actual normalized Haar weighted primitive is a genuine smooth
native differential form, not merely differentiable in its spatial chart. -/
theorem averageWeightedCylinderPrimitive_smooth {U : Set G} (hU : IsOpen U)
    {k : ℕ} (H : ℝ × (G × G) → G)
    (hH : ContMDiffOn IH ID ∞ H (univ ×ˢ (U ×ˢ univ)))
    (α : Form D G (k+1)) (hα : α.IsSmooth)
    (φ : G → ℝ) (hφ : ContMDiff ID 𝓘(ℝ,ℝ) ∞ φ) (hsp : tsupport φ ⊆ U) :
    (averageWeightedCylinderPrimitive φ H α).IsSmooth := by
  intro p
  letI : IsFiniteMeasure μH := ⟨by rw [Ch26CEH1.whiteheadCompactHaar_univ]; simp⟩
  have hC := compactChartKernel_contDiffOn (μ := μH) (chartAt D p).open_target
    (weightedCylinderChartCoeff φ H α p)
    (fun g => weightedCylinderPrimitive_chart_joint_smoothOn hU H hH α hα φ hφ hsp g p)
  exact hC.congr fun y hy => averageWeightedCylinderPrimitive_inChart hU H hH α hα φ hφ hsp p hy
end Weighted

#print axioms compactChartKernel_regular
#print axioms compactChartSpatialDerivative_joint
#print axioms compactChartKernel_contDiffOn
#print axioms averageWeightedCylinderPrimitive_smooth
end CannasHarness.Smooth.Ch26InvariantExtension
