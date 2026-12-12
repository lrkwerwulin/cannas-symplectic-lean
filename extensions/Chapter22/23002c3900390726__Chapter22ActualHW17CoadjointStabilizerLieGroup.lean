import CannasHarness.Chapter22ActualHW17CoadjointStabilizerAtlas

/-! Smooth lifts into the actual embedded stabilizer, its true native
Lie group structure, and the injectivity of its actual inclusion tangent
map on every stabilizer point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter ChartedSpace IsManifold
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "St[" η "]" => (actualCoadjointStabilizer (G := G) I η : Type _)
local notation "K[" η "]" => stabilizerHorzKernelAtOne (G := G) I η
local notation "J[" η "]" => 𝓘(ℝ,K[η])

scoped instance nativeStabilizerChartsInst (ξ : D) : ChartedSpace K[ξ] St[ξ] :=
  nativeStabilizerChartedSpace (G := G) I ξ

open scoped CannasHarness.Smooth.Ch22HW17.NativeGroup

scoped instance nativeStabilizerSmoothInst (ξ : D) : IsManifold J[ξ] ∞ St[ξ] :=
  nativeStabilizerIsManifold (G := G) I ξ

private theorem stabilizerChart_inMaximalAtlas (ξ : D) (a : St[ξ]) :
    nativeTranslatedStabilizerChart I ξ a ∈ maximalAtlas J[ξ] ∞ St[ξ] :=
  subset_maximalAtlas ⟨a,rfl⟩

private theorem stabilizerChart_nativeDifferentiable (ξ : D) (a : St[ξ]) :
    (nativeTranslatedStabilizerChart I ξ a).MDifferentiable J[ξ] J[ξ] :=
  mdifferentiable_of_mem_atlas ⟨a,rfl⟩

def actualNativeStabilizerInclusion (ξ : D) : St[ξ] → G := Subtype.val

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem actualNativeStabilizerInclusion_embedding (ξ : D) :
    Topology.IsEmbedding (actualNativeStabilizerInclusion (G := G) I ξ) :=
  Topology.IsEmbedding.subtypeVal

theorem actualNativeStabilizerInclusion_smooth (ξ : D) :
    ContMDiff J[ξ] I ∞ (actualNativeStabilizerInclusion (G := G) I ξ) := by
  intro a
  let P := actualBaseStabilizerChart (G := G) I ξ
  let e := nativeTranslatedStabilizerChart I ξ a
  let i := actualNativeStabilizerInclusion (G := G) I ξ
  have ha : a ∈ e.source := nativeTranslatedStabilizerChart_base I ξ a
  have he : ContMDiffAt J[ξ] J[ξ] ∞ e a :=
    contMDiffAt_of_mem_maximalAtlas (stabilizerChart_inMaximalAtlas I ξ a) ha
  have hr : e a ∈ P.chart.target := e.map_source ha
  have hP : ContMDiffAt J[ξ] I ∞ (fun k => (P.chart.symm k).val) (e a) :=
    (P.smoothInverse _ hr).contMDiffAt (P.chart.open_target.mem_nhds hr)
  have hm : ContMDiff I I ∞ (fun g : G => a.val*g) := contMDiff_mul_left (I := I) (n := ∞)
  have h : ContMDiffAt J[ξ] I ∞ (i ∘ e.symm) (e a) := hm.contMDiffAt.comp _ hP
  apply (h.comp a he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds ha] with b hb
  change i b = i (e.symm (e b))
  rw [e.left_inv hb]

theorem actualNativeStabilizer_ambientChart_smoothAt (ξ : D) (a : St[ξ]) :
    ContMDiffAt I J[ξ] ∞
      (fun g : G => (actualBaseStabilizerChart (G := G) I ξ).ambientForward (a.val⁻¹*g)) a.val := by
  let P := actualBaseStabilizerChart (G := G) I ξ
  have ha : a.val⁻¹*a.val ∈ P.ambientSource :=
    (nativeTranslatedStabilizerChart_exactSource I ξ a a).mp (nativeTranslatedStabilizerChart_base I ξ a)
  have hm : ContMDiff I I ∞ (fun g : G => a.val⁻¹*g) := contMDiff_mul_left (I := I) (n := ∞)
  exact ((P.smoothForward _ ha).contMDiffAt (P.ambientOpen.mem_nhds ha)).comp _ hm.contMDiffAt

/-- For the induced topology, actual smoothness into the ambient group
implies actual smoothness into this stabilizer, with no assumed lifting
atlas. -/
theorem actualNativeStabilizer_smooth_of_ambient
    {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H' M] (I' : ModelWithCorners ℝ E' H')
    (ξ : D) {f : M → St[ξ]}
    (hf : ContMDiff I' I ∞ (actualNativeStabilizerInclusion (G := G) I ξ ∘ f)) :
    ContMDiff I' J[ξ] ∞ f := by
  intro x
  let a := f x
  let e := nativeTranslatedStabilizerChart I ξ a
  let P := actualBaseStabilizerChart (G := G) I ξ
  let C : G → K[ξ] := fun g => P.ambientForward (a.val⁻¹*g)
  have hx : a ∈ e.source := nativeTranslatedStabilizerChart_base I ξ a
  have hψ := contMDiffAt_symm_of_mem_maximalAtlas
    (stabilizerChart_inMaximalAtlas I ξ a) (e.map_source hx)
  have hC : ContMDiffAt I' J[ξ] ∞ (C ∘ actualNativeStabilizerInclusion I ξ ∘ f) x :=
    (actualNativeStabilizer_ambientChart_smoothAt I ξ a).comp x hf.contMDiffAt
  have hfc : Continuous f := Topology.IsInducing.subtypeVal.continuous_iff.mpr hf.continuous
  have hN := hfc.continuousAt (e.open_source.mem_nhds hx)
  have h : ContMDiffAt I' J[ξ] ∞ (e ∘ f) x := by
    apply hC.congr_of_eventuallyEq
    filter_upwards [hN] with y hy
    exact nativeTranslatedStabilizerChart_apply I ξ a (f y) hy
  apply (hψ.comp x h).congr_of_eventuallyEq
  filter_upwards [hN] with y hy
  exact (e.left_inv hy).symm

/-- The actual subgroup with induced topology and actual smooth charts
has its own native LieGroup instance. -/
theorem actualNativeStabilizerLieGroup (ξ : D) : LieGroup J[ξ] ∞ St[ξ] := by
  let i := actualNativeStabilizerInclusion (G := G) I ξ
  have hs := actualNativeStabilizerInclusion_smooth (G := G) I ξ
  refine {contMDiff_mul := ?_, contMDiff_inv := ?_}
  · apply actualNativeStabilizer_smooth_of_ambient I (J[ξ].prod J[ξ]) ξ
    change ContMDiff (J[ξ].prod J[ξ]) I ∞ (fun p : St[ξ] × St[ξ] => i p.1 * i p.2)
    exact (hs.comp contMDiff_fst).mul (hs.comp contMDiff_snd)
  · apply actualNativeStabilizer_smooth_of_ambient I J[ξ] ξ
    change ContMDiff J[ξ] I ∞ (fun a : St[ξ] => (i a)⁻¹)
    exact hs.inv

theorem actualNativeStabilizerInclusion_derivative_injective (ξ : D) (a : St[ξ]) :
    Function.Injective (show K[ξ] →L[ℝ] E from
      mfderiv J[ξ] I (actualNativeStabilizerInclusion (G := G) I ξ) a) := by
  let P := actualBaseStabilizerChart (G := G) I ξ
  let e := nativeTranslatedStabilizerChart I ξ a
  let i := actualNativeStabilizerInclusion (G := G) I ξ
  let C : G → K[ξ] := fun g => P.ambientForward (a.val⁻¹*g)
  have ha : a ∈ e.source := nativeTranslatedStabilizerChart_base I ξ a
  have hC : MDifferentiableAt I J[ξ] C (i a) :=
    (actualNativeStabilizer_ambientChart_smoothAt I ξ a).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt J[ξ] I i a :=
    (actualNativeStabilizerInclusion_smooth I ξ).contMDiffAt.mdifferentiableAt (by simp)
  have heq : (C ∘ i) =ᶠ[𝓝 a] (e : St[ξ] → K[ξ]) := by
    filter_upwards [e.open_source.mem_nhds ha] with b hb
    exact (nativeTranslatedStabilizerChart_apply I ξ a b hb).symm
  have hd := mfderiv_comp a hC hi
  rw [heq.mfderiv_eq] at hd
  have hE := (stabilizerChart_nativeDifferentiable I ξ a).mfderiv_injective ha
  let dC : E →L[ℝ] K[ξ] := mfderiv I J[ξ] C (i a)
  let di : K[ξ] →L[ℝ] E := mfderiv J[ξ] I i a
  let de : K[ξ] →L[ℝ] K[ξ] := mfderiv J[ξ] J[ξ] e a
  change de = dC.comp di at hd
  change Function.Injective di
  intro u v huv
  apply hE
  change de u = de v
  rw [hd]
  exact congrArg dC huv

#print axioms actualNativeStabilizerInclusion_embedding
#print axioms actualNativeStabilizerInclusion_smooth
#print axioms actualNativeStabilizer_smooth_of_ambient
#print axioms actualNativeStabilizerLieGroup
#print axioms actualNativeStabilizerInclusion_derivative_injective
end CannasHarness.Smooth.Ch22HW17.NativeGroup
