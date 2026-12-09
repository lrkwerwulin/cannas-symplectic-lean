import CannasHarness.CodexAIGCChapter23FiberAtlas

/-! Cannas da Silva §23.2 PDF150:b005: the actual regular-fiber
inclusion has injective tangent map with range the actual moment kernel.
No bundled embedding theorem is asserted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter ChartedSpace

namespace CannasHarness.Smooth.Ch23MomentImage
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (f : M → F) (y : F)
local notation "Z" => {x : M // f x = y}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ F))

/-- The tangent inclusion of the actual regular fiber is injective, by
differentiating the ambient product read map, whose restriction is exactly
the installed fiber chart. -/
theorem regularFiberInclusion_mfderiv_injective
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val))
    (p : Z) :
    letI := regularFiberChartedSpace (E := E) f y hf hr
    Function.Injective (mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) (Subtype.val : Z → M) p) := by
  letI := regularFiberChartedSpace (E := E) f y hf hr
  letI := regularFiberIsManifold (E := E) f y hf hr
  let K := (fderiv ℝ (f ∘ (chartAt E p.val).symm) (chartAt E p.val p.val)).ker
  let e : OpenPartialHomeomorph M (F × K) :=
    (regular_smooth_local_product (E := E) f hf p.val (hr p)).choose
  let A : Q ≃L[ℝ] K := regularChartKernelModel (E := E) f hf p.val (hr p)
  let r : M → Q := fun x ↦ A.symm (e x).2
  let i : Z → M := Subtype.val
  let c := chartAt Q p
  have hrc : r ∘ i = (c : Z → Q) := rfl
  have he := (regular_smooth_local_product (E := E) f hf p.val (hr p)).choose_spec
  have hp : p.val ∈ e.source := he.1
  have hes : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × K) ∞ e e.source := he.2.2.2.1
  have hrest : ContDiff ℝ ∞ (fun z : F × K ↦ A.symm z.2) := A.symm.contDiff.comp contDiff_snd
  have hread : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Q) ∞ r p.val :=
    hrest.contMDiff.contMDiffAt.comp p.val ((hes p.val hp).contMDiffAt (e.open_source.mem_nhds hp))
  have hi : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,E) ∞ i := regularFiberInclusion_contMDiff (E := E) f y hf hr
  have hd := mfderiv_comp p (hread.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  rw [hrc] at hd
  have hcp : p ∈ c.source := mem_chart_source Q p
  have hcD : c.MDifferentiable 𝓘(ℝ,Q) 𝓘(ℝ,Q) := mdifferentiable_chart p
  have hcInj : Function.Injective (mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,Q) c p) :=
    (hcD.mfderiv hcp).injective
  intro u v huv
  apply hcInj
  exact (congrArg (fun L : Q →L[ℝ] Q ↦ L u) hd).trans <|
    (congrArg (fun w : E ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Q) r p.val w) huv).trans
      (congrArg (fun L : Q →L[ℝ] Q ↦ L v) hd).symm

/-- The actual tangent range is exactly the kernel of the ambient
manifold derivative, not merely an abstract isomorphic subspace. -/
theorem regularFiberInclusion_mfderiv_range
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val))
    (p : Z) :
    letI := regularFiberChartedSpace (E := E) f y hf hr
    (mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) (Subtype.val : Z → M) p).range =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val).ker := by
  letI := regularFiberChartedSpace (E := E) f y hf hr
  letI := regularFiberIsManifold (E := E) f y hf hr
  let i : Z → M := Subtype.val
  let L : Q →L[ℝ] E := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) i p
  let A : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val
  have hi : ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,E) ∞ i := regularFiberInclusion_contMDiff (E := E) f y hf hr
  have hc : f ∘ i = fun _ : Z ↦ y := funext fun z ↦ z.property
  have hd := mfderiv_comp p (hf.mdifferentiableAt (x := i p) (by simp))
    (hi.mdifferentiableAt (by simp))
  rw [hc, mfderiv_const] at hd
  have hkernel : L.range ≤ A.ker := by
    rintro _ ⟨u,rfl⟩
    exact (congrArg (fun B : Q →L[ℝ] F ↦ B u) hd).symm
  have hL := regularFiberInclusion_mfderiv_injective f y hf hr p
  have hDimR : Module.finrank ℝ L.range = Module.finrank ℝ Q :=
    (LinearEquiv.ofInjective L.toLinearMap hL).finrank_eq.symm
  have hDimK := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective A.toLinearMap from hr p),
    finrank_top] at hDimK
  apply Submodule.eq_of_le_of_finrank_le hkernel
  rw [hDimR, finrank_euclideanSpace_fin]
  omega

/-- Continuous linear identification induced by the tangent inclusion
itself, between the installed tangent space and the literal kernel. -/
def regularFiberTangentEquivKernel
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val))
    (p : Z) :
    letI := regularFiberChartedSpace (E := E) f y hf hr
    TangentSpace 𝓘(ℝ,Q) p ≃L[ℝ] (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val).ker := by
  letI := regularFiberChartedSpace (E := E) f y hf hr
  let L : Q →L[ℝ] E := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) (Subtype.val : Z → M) p
  let A : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val
  let hL : Function.Injective L := regularFiberInclusion_mfderiv_injective f y hf hr p
  let heu : L.range = A.ker := regularFiberInclusion_mfderiv_range f y hf hr p
  exact ((LinearEquiv.ofInjective L.toLinearMap hL).trans
    (LinearEquiv.ofEq L.range A.ker heu)).toContinuousLinearEquiv

theorem regularFiberTangentEquivKernel_apply
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val))
    (p : Z) :
    letI := regularFiberChartedSpace (E := E) f y hf hr
    ∀ v : TangentSpace 𝓘(ℝ,Q) p,
    (regularFiberTangentEquivKernel f y hf hr p v).val =
      mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) (Subtype.val : Z → M) p v := fun _ ↦ rfl

#print axioms regularFiberTangentEquivKernel_apply
#print axioms regularFiberInclusion_mfderiv_injective
#print axioms regularFiberInclusion_mfderiv_range
#print axioms regularFiberTangentEquivKernel
end CannasHarness.Smooth.Ch23MomentImage
