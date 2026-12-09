import CannasHarness.CodexAIGCCotangent
import CannasHarness.CodexAIGCSelectedStatements

/-!
# Actual cotangent fibres

Cannas da Silva, §§3.2–3.3, printed pp. 17–18, frozen PDF pp. 25–26,
`cannas-lsg-2006:p000025:b008` and `cannas-lsg-2006:p000026:b005`.
The image here is literally the fibre of the projection of the cotangent total space.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch03Cotangent

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev fiberTriv (p : M) := trivializationAt (E →L[ℝ] ℝ) (CotangentFiber E M) p

private theorem fiber_base_mem (p : M) : p ∈ (fiberTriv (E := E) p).baseSet :=
  FiberBundle.mem_baseSet_trivializationAt _ _ p

/-- Parametrisation of the actual fixed-base fibre by its model dual; the chosen
bundle trivialisation identifies the model covector with the actual one. -/
def fiberInclusion (p : M) (ξ : E →L[ℝ] ℝ) : CotangentBundle E M :=
  ⟨p, ((fiberTriv (E := E) p).continuousLinearEquivAt ℝ p (fiber_base_mem p)).symm ξ⟩

@[simp] theorem fiberInclusion_proj (p : M) (ξ : E →L[ℝ] ℝ) :
    (fiberInclusion p ξ).proj = p := rfl

private theorem fiberTriv_fiberInclusion (p : M) (ξ : E →L[ℝ] ℝ) :
    fiberTriv (E := E) p (fiberInclusion p ξ) = (p, ξ) := by
  unfold fiberInclusion
  rw [(fiberTriv (E := E) p).apply_eq_prod_continuousLinearEquivAt ℝ p (fiber_base_mem p),
    ContinuousLinearEquiv.apply_symm_apply]

theorem range_fiberInclusion (p : M) :
    Set.range (fiberInclusion (E := E) p) =
      (fun z : CotangentBundle E M ↦ z.proj) ⁻¹' {p} := by
  let e := (fiberTriv (E := E) p).continuousLinearEquivAt ℝ p (fiber_base_mem p)
  rw [← Bundle.TotalSpace.range_mk (F := E →L[ℝ] ℝ) (E := CotangentFiber E M) p]
  exact e.symm.surjective.range_comp (Bundle.TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber E M) p)

theorem fiberInclusion_isClosedEmbedding [T1Space M] (p : M) :
    Topology.IsClosedEmbedding (fiberInclusion (E := E) p) := by
  let e := (fiberTriv (E := E) p).continuousLinearEquivAt ℝ p (fiber_base_mem p)
  exact (FiberBundle.totalSpaceMk_isClosedEmbedding (E →L[ℝ] ℝ) (CotangentFiber E M) p).comp
    e.symm.toHomeomorph.isClosedEmbedding

theorem fiberInclusion_contMDiff (p : M) :
    ContMDiff 𝓘(ℝ, E →L[ℝ] ℝ) 𝓘(ℝ, CotangentModel E) ∞
      (fiberInclusion (E := E) p) := by
  let e := fiberTriv (E := E) p
  change ContMDiff 𝓘(ℝ, E →L[ℝ] ℝ) 𝓘(ℝ, E × (E →L[ℝ] ℝ)) ∞ _
  rw [modelWithCornersSelf_prod]
  apply (e.contMDiff_iff (fun _ ↦ e.mem_source.mpr (fiber_base_mem p))).2
  exact ⟨contMDiff_const, contMDiff_id.congr (fun ξ ↦ congrArg Prod.snd (fiberTriv_fiberInclusion p ξ))⟩

/-- The smooth fibre parametrisation has injective derivative, using the
local left inverse obtained by the second coordinate of the trivialisation. -/
theorem fiberInclusion_mfderiv_injective (p : M) (ξ : E →L[ℝ] ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, E →L[ℝ] ℝ) 𝓘(ℝ, CotangentModel E)
      (fiberInclusion (E := E) p) ξ) := by
  let e := fiberTriv (E := E) p
  let f := fiberInclusion (E := E) p
  let m := f ξ
  let g := fun z : CotangentBundle E M ↦ (e z).2
  have hs : m ∈ e.source := e.mem_source.mpr (fiber_base_mem p)
  have he : ContMDiffAt 𝓘(ℝ, CotangentModel E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ e m := by
    change ContMDiffAt 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ _ _
    rw [modelWithCornersSelf_prod]
    exact e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hs)
  have hg : ContMDiffAt 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ g m :=
    contMDiff_snd.contMDiffAt.comp m he
  have hf := fiberInclusion_contMDiff (E := E) p |>.contMDiffAt (x := ξ)
  have hgf : g ∘ f = id := funext fun v ↦ congrArg Prod.snd (fiberTriv_fiberInclusion p v)
  have h := mfderiv_comp (f := f) (g := g) ξ
    (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [hgf, mfderiv_id] at h
  intro v w hvw
  have ev := congrArg (fun L : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) ↦ L v) h
  have ew := congrArg (fun L : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) ↦ L w) h
  let df := mfderiv 𝓘(ℝ, E →L[ℝ] ℝ) 𝓘(ℝ, CotangentModel E) f ξ
  let dg := mfderiv 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E →L[ℝ] ℝ) g m
  change df v = df w at hvw
  change v = dg (df v) at ev
  change w = dg (df w) at ew
  rw [hvw] at ev
  exact ev.trans ew.symm

theorem fiberInclusion_closedSmoothEmbedding [T1Space M] (p : M) :
    IsClosedSmoothEmbedding (E := CotangentModel E) (F := E →L[ℝ] ℝ)
      (fiberInclusion (E := E) p) := by
  have h := fiberInclusion_isClosedEmbedding (E := E) p
  exact ⟨⟨fiberInclusion_contMDiff p, fiberInclusion_mfderiv_injective p⟩, h.injective,
    fun _ hK ↦ h.isCompact_preimage hK⟩

variable [FiniteDimensional ℝ E]

theorem fiberInclusion_half_dimension :
    2 * Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ (CotangentModel E) := by
  have h : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
      (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq
  change 2 * Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ (E × (E →L[ℝ] ℝ))
  rw [Module.finrank_prod, h, two_mul]

/-- The precise source property on the actual canonical two-form and fibre. -/
def fiberLagrangianStatement (p : M) : Prop :=
  IsClosedSmoothEmbedding (E := CotangentModel E) (F := E →L[ℝ] ℝ)
    (fiberInclusion (E := E) p) ∧
  (Form.pullback (fiberInclusion (E := E) p)
    (canonicalCotangentForm (E := E) (M := M)) : Form (E →L[ℝ] ℝ) (E →L[ℝ] ℝ) 2) = 0 ∧
  2 * Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ (CotangentModel E)

end CannasHarness.Smooth.Ch03Cotangent
