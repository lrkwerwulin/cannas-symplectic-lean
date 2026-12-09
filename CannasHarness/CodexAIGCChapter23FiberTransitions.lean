import CannasHarness.CodexAIGCChapter23SmoothFiberChart

/-! Cannas da Silva §23.2 PDF150:b005: actual sliced product-chart
transitions on regular fibers, including compatibility after change of
linear model. This does not install a global ChartedSpace or IsManifold. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch23MomentImage

section Transition

variable {E F K K' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup K'] [NormedSpace ℝ K']
  [TopologicalSpace M] [ChartedSpace E M]
  (y : F) (e : OpenPartialHomeomorph M (F × K))
  (d : OpenPartialHomeomorph M (F × K'))

/-- Exact overlap domain: the represented fiber point must be in both
ambient-chart sources, and the first product coordinate is fixed to y. -/
def fiberOverlap : Set K :=
  {k | (y,k) ∈ e.target ∧ e.symm (y,k) ∈ d.source}

/-- Actual second-coordinate change on the fiber. -/
def fiberTransition (k : K) : K' := (d (e.symm (y,k))).2

omit [NormedSpace ℝ F] [NormedSpace ℝ K] [NormedSpace ℝ K'] in
theorem fiberOverlap_open : IsOpen (fiberOverlap y e d) := by
  let A : Set K := (fun k : K ↦ (y,k)) ⁻¹' e.target
  have ha : IsOpen A := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hc : ContinuousOn (fun k : K ↦ e.symm (y,k)) A :=
    e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h ↦ h)
  exact hc.isOpen_inter_preimage ha d.open_source

theorem fiberTransition_contDiffOn
    (he : ContMDiffOn 𝓘(ℝ,F × K) 𝓘(ℝ,E) ∞ e.symm e.target)
    (hd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × K') ∞ d d.source) :
    ContDiffOn ℝ ∞ (fiberTransition y e d) (fiberOverlap y e d) := by
  have hins : ContDiff ℝ ∞ (fun k : K ↦ (y,k)) := contDiff_const.prodMk contDiff_id
  have hh : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (fun k : K ↦ e.symm (y,k))
      (fiberOverlap y e d) :=
    he.comp hins.contMDiff.contMDiffOn (fun _ h ↦ h.1)
  have ht : ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,F × K') ∞ (fun k : K ↦ d (e.symm (y,k)))
      (fiberOverlap y e d) :=
    hd.comp hh (fun _ h ↦ h.2)
  exact (contDiff_snd.comp_contDiffOn ht.contDiffOn : ContDiffOn ℝ ∞ _ _)

omit [NormedSpace ℝ F] [NormedSpace ℝ K] [NormedSpace ℝ K'] in
/-- In authentic level product charts the second-coordinate formula
maps onto the exact reverse overlap (not a surrogate open condition). -/
theorem fiberTransition_mem_reverse
    (f : M → F) (he : ∀ q ∈ e.source, (e q).1 = f q)
    (hd : ∀ q ∈ d.source, (d q).1 = f q) {k : K} (hk : k ∈ fiberOverlap y e d) :
    fiberTransition y e d k ∈ fiberOverlap y d e := by
  let q := e.symm (y,k)
  have heq : q ∈ e.source := e.map_target hk.1
  have hdq : q ∈ d.source := hk.2
  have hq : f q = y := (he q heq).symm.trans (congrArg Prod.fst (e.right_inv hk.1))
  have hh : d q = (y,fiberTransition y e d k) := Prod.ext ((hd q hdq).trans hq) rfl
  constructor
  · exact hh ▸ d.map_source hdq
  · rw [← hh, d.left_inv hdq]
    exact heq

omit [NormedSpace ℝ F] [NormedSpace ℝ K] [NormedSpace ℝ K'] in
theorem fiberTransition_inverse
    (f : M → F) (he : ∀ q ∈ e.source, (e q).1 = f q)
    (hd : ∀ q ∈ d.source, (d q).1 = f q) {k : K} (hk : k ∈ fiberOverlap y e d) :
    fiberTransition y d e (fiberTransition y e d k) = k := by
  let q := e.symm (y,k)
  have heq : q ∈ e.source := e.map_target hk.1
  have hdq : q ∈ d.source := hk.2
  have hq : f q = y := (he q heq).symm.trans (congrArg Prod.fst (e.right_inv hk.1))
  have hh : d q = (y,fiberTransition y e d k) := Prod.ext ((hd q hdq).trans hq) rfl
  change (e (d.symm (y,fiberTransition y e d k))).2 = k
  rw [← hh, d.left_inv hdq]
  exact congrArg Prod.snd (e.right_inv hk.1)

/-- The same overlap map after both kernels are identified with one
common normed-linear model. -/
theorem fiberTransition_fixed_model {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (A : L ≃L[ℝ] K) (B : L ≃L[ℝ] K')
    (he : ContMDiffOn 𝓘(ℝ,F × K) 𝓘(ℝ,E) ∞ e.symm e.target)
    (hd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × K') ∞ d d.source) :
    ContDiffOn ℝ ∞ (fun l ↦ B.symm (fiberTransition y e d (A l)))
      (A ⁻¹' fiberOverlap y e d) :=
  B.symm.contDiff.comp_contDiffOn
    ((fiberTransition_contDiffOn y e d he hd).comp A.contDiff.contDiffOn (fun _ h ↦ h))

end Transition

section KernelModels

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Rank-nullity assigns every regular chart the same Euclidean model,
with the correct codimension, even though the literal kernel types vary. -/
def regularChartKernelModel (f : M → F)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (p : M)
    (hr : Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p)) :
    let c := chartAt E p
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ F)) ≃L[ℝ]
      (fderiv ℝ (f ∘ c.symm) (c p)).ker := by
  dsimp only
  let A : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p
  have hdim := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective A.toLinearMap from hr), finrank_top] at hdim
  have hker : Module.finrank ℝ A.ker = Module.finrank ℝ E - Module.finrank ℝ F := by
    omega
  let B : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ F)) ≃L[ℝ] A.ker :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin,hker])
  exact B.trans (chartKernelEquiv f hf p)

#print axioms regularChartKernelModel

end KernelModels
#print axioms fiberOverlap_open
#print axioms fiberTransition_contDiffOn
#print axioms fiberTransition_mem_reverse
#print axioms fiberTransition_inverse
#print axioms fiberTransition_fixed_model
end CannasHarness.Smooth.Ch23MomentImage
