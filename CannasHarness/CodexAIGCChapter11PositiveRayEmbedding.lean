import CannasHarness.CodexAIGCChapter11ContactAnnihilatorSmooth

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Bundle Set Filter Topology

namespace CannasHarness.Smooth.Ch11ContactAnnihilator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The exponential coordinate identifies the product with the positive locus in
the punctured annihilator, with its actual cotangent subspace topology. -/
def positiveExponentialHomeomorph (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) :
    M × ℝ ≃ₜ {z : Punctured H // positiveRay α z.val} :=
  ((Homeomorph.refl M).prodCongr Real.expOrderIso.toHomeomorph).trans
    (positiveRayHomeomorph H α hα)

theorem positiveExponential_isEmbedding (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) : IsEmbedding (positiveExponential α) := by
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp
    (positiveExponentialHomeomorph H α hα).isEmbedding)

theorem positiveExponential_range (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) :
    Set.range (positiveExponential α) = {z | z ∈ puncturedSet H ∧ positiveRay α z} := by
  let h := positiveExponentialHomeomorph H α hα
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(h x).val.property, (h x).property⟩
  · rintro ⟨hz, hp⟩
    let u : {z : Punctured H // positiveRay α z.val} := ⟨⟨z, hz⟩, hp⟩
    exact ⟨h.symm u, congrArg (fun z ↦ z.val.val) (h.apply_symm_apply u)⟩

#print axioms positiveExponentialHomeomorph
#print axioms positiveExponential_isEmbedding
#print axioms positiveExponential_range


local notation "IMdl" => 𝓘(ℝ,E)
local notation "PMdl" => 𝓘(ℝ,E × ℝ)
local notation "CT" => CotangentBundle E M
local notation "JMdl" => 𝓘(ℝ,CotangentModel E)

local instance embeddingProductCharts : ChartedSpace (E × ℝ) (M × ℝ) := by
  change ChartedSpace (ModelProd E ℝ) (M × ℝ)
  infer_instance

private theorem coordinateCovector_smoothAt (z : CT) :
    ContMDiffAt JMdl 𝓘(ℝ,E →L[ℝ] ℝ) ∞ (coordinateCovector z.proj) z := by
  have hi : ContMDiffAt JMdl (𝓘(ℝ,E).prod 𝓘(ℝ,E →L[ℝ] ℝ)) ∞ (fun q : CT ↦ q) z := by
    rw [← modelWithCornersSelf_prod]
    exact contMDiffAt_id
  exact ((contMDiffAt_hom_bundle (fun q : CT ↦ q)).mp hi).2

private theorem coordinateCovector_ne (α : Form E M 1) (p : M) (ha : α p ≠ 0) :
    coordinateCovector p (cotangentSection α p) ≠ 0 := by
  have ht : p ∈ (trivializationAt E (TangentSpace IMdl) p).baseSet := mem_baseSet_trivializationAt _ _ _
  have htr : p ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := mem_baseSet_trivializationAt _ _ _
  intro h
  apply covector_ne_zero α p ha
  change ContinuousLinearMap.inCoordinates E (TangentSpace IMdl) ℝ
      (Bundle.Trivial M ℝ) p p p p (covector α p) = 0 at h
  rw [ContinuousLinearMap.inCoordinates_eq ht htr] at h
  let e := (trivializationAt E (TangentSpace IMdl) p).continuousLinearEquivAt ℝ p ht
  let e' := (trivializationAt ℝ (Bundle.Trivial M ℝ) p).continuousLinearEquivAt ℝ p htr
  ext u
  have he := DFunLike.congr_fun h (e u)
  change e' (covector α p (e.symm (e u))) = 0 at he
  rw [e.symm_apply_apply, ← e'.map_zero] at he
  exact e'.injective he

/-- In the ambient bundle, near each point of the positive ray, a smooth left
inverse is supplied by one nonvanishing coordinate of the cotangent section. -/
theorem positiveExponential_local_smooth_leftInverse (H : ContactStructure E M)
    (α : Form E M 1) (hα : IsGlobalDefiningForm H α) (x : M × ℝ) :
    ∃ g : CT → M × ℝ,
      ContMDiffAt JMdl PMdl ∞ g (positiveExponential α x) ∧
      g ∘ positiveExponential α =ᶠ[𝓝 x] id := by
  let z := positiveExponential α x
  let a := x.1
  have hαs : α.IsSmooth := by
    intro p
    simpa using hα.1 p
  have hn := coordinateCovector_ne α a ((hα.2 a (mem_univ _)).1)
  obtain ⟨u, hu⟩ : ∃ u : E, coordinateCovector a (cotangentSection α a) u ≠ 0 := by
    by_contra! hn'
    exact hn (ContinuousLinearMap.ext hn')
  let d (p : M) := coordinateCovector a (cotangentSection α p) u
  let c (w : CT) := coordinateCovector a w u
  have hja : ContMDiff JMdl IMdl ∞ (fun w : CT ↦ w.proj) := by
    rw [modelWithCornersSelf_prod]
    exact Bundle.contMDiff_proj (CotangentFiber E M)
  have hds : ContMDiffAt IMdl 𝓘(ℝ,ℝ) ∞ d a :=
    ((coordinateCovector_smoothAt (cotangentSection α a)).comp a
      (cotangentSection_contMDiff α hαs a)).clm_apply contMDiffAt_const
  have hcs : ContMDiffAt JMdl 𝓘(ℝ,ℝ) ∞ c z :=
    (coordinateCovector_smoothAt z).clm_apply contMDiffAt_const
  have hden : ContMDiffAt JMdl 𝓘(ℝ,ℝ) ∞ (fun w : CT ↦ d w.proj) z :=
    hds.comp z (hja z)
  have hscale (y : M × ℝ) : c (positiveExponential α y) = Real.exp y.2 * d y.1 := by
    exact DFunLike.congr_fun (coordinateCovector_smul a y.1 (Real.exp y.2) (covector α y.1)) u
  have hratio : c z / d z.proj = Real.exp x.2 := by
    change c (positiveExponential α x) / d x.1 = _
    rw [hscale, mul_div_cancel_right₀ _ hu]
  let g (w : CT) := (w.proj, Real.log (c w / d w.proj))
  refine ⟨g, ?_, ?_⟩
  · have hs := hcs.div₀ hden (show d z.proj ≠ 0 from hu)
    have hl : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ Real.log (c z / d z.proj) :=
      (Real.contDiffAt_log.mpr (by rw [hratio]; exact Real.exp_ne_zero x.2)).contMDiffAt
    rw [modelWithCornersSelf_prod]
    exact (hja z).prodMk (hl.comp z hs)
  · filter_upwards [continuous_fst.continuousAt.eventually (hds.continuousAt.eventually_ne hu)] with y hy
    change (y.1, Real.log (c (positiveExponential α y) / d y.1)) = y
    rw [hscale, mul_div_cancel_right₀ _ hy, Real.log_exp]

#print axioms positiveExponential_local_smooth_leftInverse


/-- The ambient derivative is split injective, witnessed by the derivative of
the locally defined coordinate recovery map. -/
theorem positiveExponential_mfderiv_split (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) (x : M × ℝ) :
    ∃ L : CotangentModel E →L[ℝ] (E × ℝ),
      L.comp (mfderiv PMdl JMdl (positiveExponential α) x) = ContinuousLinearMap.id ℝ _ := by
  letI : IsManifold PMdl ∞ (M × ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (n := ∞) (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) M ℝ
  letI := Ch02Cotangent.cotangent_manifold (E := E) (M := M)
  have hαs : α.IsSmooth := by
    intro p
    simpa using hα.1 p
  obtain ⟨g, hg, heq⟩ := positiveExponential_local_smooth_leftInverse H α hα x
  refine ⟨mfderiv JMdl PMdl g (positiveExponential α x), ?_⟩
  have hd := heq.mfderiv_eq (I := PMdl) (I' := PMdl)
  rw [mfderiv_comp x (hg.mdifferentiableAt (by simp))
    ((positiveExponential_contMDiff α hαs).mdifferentiableAt (by simp)), mfderiv_id] at hd
  exact hd

#print axioms positiveExponential_mfderiv_split

end CannasHarness.Smooth.Ch11ContactAnnihilator
