import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! True native finite Circle-product manifold from the STOCK Circle
stereographic charts. Only the harmless ModelPi tag is flattened to
its existing real normed product; actual charts and inherited product
topology remain unchanged. Smooth group operations are genuinely joint. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29StandardCircleProductManifold
abbrev CircleProductModel (C : Type*) := C→EuclideanSpace ℝ (Fin 1)
variable (C : Type*) [Fintype C]

/-- EXACT stock finite product atlas; no new Circle chart is invented. -/
@[reducible]
def standardCircleProductChartedSpace : ChartedSpace (CircleProductModel C) (C→Circle) :=
  piChartedSpace (fun _ : C↦EuclideanSpace ℝ (Fin 1)) (fun _ : C↦Circle)

theorem standardCircleProductChartAt (z : C→Circle) :
    letI := standardCircleProductChartedSpace C
    chartAt (CircleProductModel C) z=OpenPartialHomeomorph.pi (fun c↦chartAt (EuclideanSpace ℝ (Fin 1)) (z c)) := rfl

/-- Full native smooth chart compatibility for this exact atlas. -/
theorem standardCircleProductIsManifold :
    letI := standardCircleProductChartedSpace C
    IsManifold 𝓘(ℝ,CircleProductModel C) ∞ (C→Circle) := by
  letI := standardCircleProductChartedSpace C
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨es,hes,rfl⟩ ⟨fs,hfs,rfl⟩
  simp only [mfld_simps]
  intro y hy
  apply contDiffWithinAt_pi.mpr
  intro c
  have hec := hes c (mem_univ c)
  have hfc := hfs c (mem_univ c)
  have hc := IsManifold.compatible_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓡 1) (n := ∞) hec)
    (IsManifold.subset_maximalAtlas (I := 𝓡 1) (n := ∞) hfc)
  have hd : ContDiffOn ℝ ∞ ((es c).symm.trans (fs c)) ((es c).symm.trans (fs c)).source := by
    simpa only [contDiffPregroupoid,mfld_simps] using hc.1
  change ContDiffWithinAt ℝ ∞ (((es c).symm.trans (fs c)) ∘ (fun z : CircleProductModel C↦z c)) _ y
  exact ContDiffWithinAt.comp (f := fun z : CircleProductModel C↦z c) y
    (hd (y c) ⟨hy.1 c (mem_univ c),hy.2 c (mem_univ c)⟩)
    (contDiff_apply ℝ (EuclideanSpace ℝ (Fin 1)) c).contDiffAt.contDiffWithinAt
    (fun z hz↦⟨hz.1 c (mem_univ c),hz.2 c (mem_univ c)⟩)

/-- Each genuine coordinate projection into the STOCK native Circle
is smooth in the SAME finite product atlas, by its actual chart jet. -/
theorem standardCircleProduct_eval_contMDiff (c : C) :
    letI := standardCircleProductChartedSpace C
    ContMDiff 𝓘(ℝ,CircleProductModel C) (𝓡 1) ∞ (fun z : C→Circle↦z c) := by
  letI := standardCircleProductChartedSpace C
  intro z
  rw [contMDiffAt_iff]
  refine ⟨(continuous_apply c).continuousAt,?_⟩
  have hEq : writtenInExtChartAt 𝓘(ℝ,CircleProductModel C) (𝓡 1) z (fun w : C→Circle↦w c)=ᶠ[𝓝 (extChartAt 𝓘(ℝ,CircleProductModel C) z z)]
      (fun y : CircleProductModel C↦y c) := by
    filter_upwards [chart_target_mem_nhds (CircleProductModel C) z] with y hy
    change (chartAt (EuclideanSpace ℝ (Fin 1)) (z c)) (((chartAt (CircleProductModel C) z).symm y) c)=y c
    exact congrFun ((chartAt (CircleProductModel C) z).right_inv hy) c
  have h := ((contDiff_apply ℝ (EuclideanSpace ℝ (Fin 1)) (n := ∞) c).contDiffAt).congr_of_eventuallyEq hEq
  simpa only [writtenInExtChartAt,modelWithCornersSelf_coe,Set.range_id] using h.contDiffWithinAt (s := univ)

section IntoProduct
variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] [TopologicalSpace X] [ChartedSpace HX X]
  (IX : ModelWithCorners ℝ EX HX) (g : X→C→Circle)

/-- True joint native smoothness INTO the finite product, proved from
all actual Circle coordinate maps, never assumed as an interface. -/
theorem standardCircleProduct_contMDiff_of_coords
    (hg : ∀c,ContMDiff IX (𝓡 1) ∞ (fun x↦g x c)) :
    letI := standardCircleProductChartedSpace C
    ContMDiff IX 𝓘(ℝ,CircleProductModel C) ∞ g := by
  letI := standardCircleProductChartedSpace C
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨(continuous_pi (fun c↦(hg c).continuous)).continuousAt,?_⟩
  apply contMDiffAt_pi_space.mpr
  intro c
  change ContMDiffAt IX 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) ∞
    (fun y↦extChartAt (𝓡 1) (g x c) (g y c)) x
  exact ((contMDiffAt_iff_target).mp (hg c x)).2
end IntoProduct

/-- Actual finite product is a genuine native Lie group: multiplication
is jointly smooth in BOTH group inputs; inversion is smooth. -/
theorem standardCircleProductLieGroup :
    letI := standardCircleProductChartedSpace C
    LieGroup 𝓘(ℝ,CircleProductModel C) ∞ (C→Circle) := by
  letI := standardCircleProductChartedSpace C
  exact { (standardCircleProductIsManifold C) with
    contMDiff_mul := standardCircleProduct_contMDiff_of_coords C _ _ (fun c↦
      ((standardCircleProduct_eval_contMDiff C c).comp contMDiff_fst).mul
        ((standardCircleProduct_eval_contMDiff C c).comp contMDiff_snd))
    contMDiff_inv := standardCircleProduct_contMDiff_of_coords C _ _ (fun c↦
      (standardCircleProduct_eval_contMDiff C c).inv) }

/-- Native smooth inclusion of the actual finite coordinate torus in
its literal complex coordinate product. -/
theorem standardCircleProduct_complex_coe_contMDiff :
    letI := standardCircleProductChartedSpace C
    ContMDiff 𝓘(ℝ,CircleProductModel C) 𝓘(ℝ,C→ℂ) ∞ (fun z : C→Circle↦fun c↦(z c : ℂ)) := by
  letI := standardCircleProductChartedSpace C
  letI := finrank_real_complex_fact'
  apply contMDiff_pi_space.mpr
  intro c
  exact (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (standardCircleProduct_eval_contMDiff C c)

end CannasHarness.Chapter29StandardCircleProductManifold
