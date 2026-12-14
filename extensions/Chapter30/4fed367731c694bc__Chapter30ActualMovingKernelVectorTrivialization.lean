import CannasHarness.Chapter30ActualMovingKernelBundleTopology
import CannasHarness.Chapter30ActualMovingKernelChangeOperator

/-!
# Stock local trivializations on the actual kernel total space

The domain is the same actual unit window as the earlier chart. The formulas
are that chart and its inverse, followed by a fixed linear identification of
the reference kernel with the common model fibre.
-/

namespace Cannas.ActualMovingKernel

open Set Topology Bundle
open scoped Ring ContDiff Cannas.ActualMovingKernel

variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (P : X → E →L[ℝ] E) (U : Set X) (a : U)

def kernelBundleWindow : Set U :=
  Subtype.val ⁻¹' kernelWindow P U a.1

/-- The actual old fibre equivalence on its unchanged true unit window. -/
noncomputable def kernelBundleEquivOn
    (idem : ∀ x ∈ U, P x * P x = P x) {b : U} (hb : b ∈ kernelBundleWindow P U a) :
    kernelBundleFiber P U a ≃L[ℝ] kernelBundleFiber P U b :=
  projectionTransport_kernelEquiv (P b.1) (P a.1)
    (idem b.1 b.2) (idem a.1 a.2) (show IsUnit (kernelTransport P a.1 b.1) from hb.2)

noncomputable def kernelBundleOut (idem : ∀ x ∈ U, P x * P x = P x)
    (m : kernelBundleFiber P U a ≃L[ℝ] F) (q : kernelBundleTotal P U F) : U × F :=
  (q.proj, m (kernelCodomainProjection (P a.1) (idem a.1 a.2)
    ((kernelTransport P a.1 q.proj.1)⁻¹ʳ q.2.1)))

def kernelBundleIn (idem : ∀ x ∈ U, P x * P x = P x)
    (m : kernelBundleFiber P U a ≃L[ℝ] F) (w : U × F) : kernelBundleTotal P U F :=
  ⟨w.1, kernelCodomainProjection (P w.1.1) (idem w.1.1 w.1.2)
    (kernelTransport P a.1 w.1.1 (m.symm w.2).1)⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem kernelBundleOut_mk (idem : ∀ x ∈ U, P x * P x = P x)
    (m : kernelBundleFiber P U a ≃L[ℝ] F) {b : U} (hb : b ∈ kernelBundleWindow P U a)
    (v : kernelBundleFiber P U b) :
    kernelBundleOut P U a idem m ⟨b,v⟩ =
      (b, m ((kernelBundleEquivOn P U a idem hb).symm v)) := by
  refine Prod.ext rfl ?_
  apply congrArg (fun z : kernelBundleFiber P U a => m z)
  apply Subtype.ext
  have hv := projectionTransport_inverse_maps_kernel (P b.1) (P a.1)
    (idem b.1 b.2) (idem a.1 a.2) (show IsUnit (kernelTransport P a.1 b.1) from hb.2) v v.2
  exact kernelCodomainProjection_eq_of_mem (P a.1) (idem a.1 a.2) _ hv

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem kernelBundleIn_mk (idem : ∀ x ∈ U, P x * P x = P x)
    (m : kernelBundleFiber P U a ≃L[ℝ] F) {b : U} (hb : b ∈ kernelBundleWindow P U a) (v : F) :
    kernelBundleIn P U a idem m (b,v) =
      ⟨b, kernelBundleEquivOn P U a idem hb (m.symm v)⟩ := by
  apply congrArg (fun z : kernelBundleFiber P U b => (⟨b,z⟩ : kernelBundleTotal P U F))
  apply Subtype.ext
  have hv := projectionTransport_maps_kernel (P b.1) (P a.1)
    (idem b.1 b.2) (idem a.1 a.2) (m.symm v) (m.symm v).2
  exact kernelCodomainProjection_eq_of_mem (P b.1) (idem b.1 b.2) _ hv

variable [CompleteSpace E]
  (hU : IsOpen U) (hP : ContinuousOn P U)
  (idem : ∀ x ∈ U, P x * P x = P x)
  (m : kernelBundleFiber P U a ≃L[ℝ] F)

include hU hP in
theorem kernelBundleWindow_isOpen : IsOpen (kernelBundleWindow P U a) :=
  ((kernelWindow_isOpen P U a.1 hU
    (kernelTransport_contDiffOn P U a.1 (contDiffOn_zero.mpr hP)).continuousOn).preimage continuous_subtype_val)

omit [CompleteSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X] in
include idem in
theorem kernelBundleWindow_mem : a ∈ kernelBundleWindow P U a :=
  kernelWindow_center P U a.1 a.2 (idem a.1 a.2)

include hP in
theorem kernelBundleOut_continuousOn :
    ContinuousOn (kernelBundleOut P U a idem m)
      ((fun q : kernelBundleTotal P U F => q.proj) ⁻¹' kernelBundleWindow P U a) := by
  let e : kernelBundleTotal P U F → X × E := fun q => (q.proj.1,q.2.1)
  have he : Continuous e :=
    (continuous_subtype_val.comp (kernelBundleProj_continuous P U F)).prodMk
      (kernelBundlePoint_continuous P U F).snd
  have cv : ContinuousOn
      (fun q : kernelBundleTotal P U F => ((kernelTransport P a.1 q.proj.1)⁻¹ʳ) q.2.1)
      ((fun q : kernelBundleTotal P U F => q.proj) ⁻¹' kernelBundleWindow P U a) :=
    ((kernelAmbientInverse_contDiffOn P U a.1 (contDiffOn_zero.mpr hP)).continuousOn.comp he.continuousOn
      (fun _ h => h)).snd
  exact (kernelBundleProj_continuous P U F).continuousOn.prodMk
    (m.continuous.comp_continuousOn
      ((kernelCodomainProjection (P a.1) (idem a.1 a.2)).continuous.comp_continuousOn cv))

omit [CompleteSpace E] in
include hP in
theorem kernelBundleIn_continuousOn :
    ContinuousOn (kernelBundleIn P U a idem m) (kernelBundleWindow P U a ×ˢ (univ : Set F)) := by
  apply (kernelBundlePoint_isInducing P U F).continuousOn_iff.mpr
  let e : U × F → X × E := fun w => (w.1.1, (m.symm w.2).1)
  have he : Continuous e :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (m.symm.continuous.comp continuous_snd))
  have cv : ContinuousOn
      (fun w : U × F => kernelTransport P a.1 w.1.1 (m.symm w.2).1)
      (kernelBundleWindow P U a ×ˢ (univ : Set F)) :=
    ((kernelAmbientForward_contDiffOn P U a.1 (contDiffOn_zero.mpr hP)).continuousOn.comp he.continuousOn
      (fun _ h => h.1)).snd
  apply (continuous_fst.continuousOn.prodMk cv).congr
  rintro ⟨b,v⟩ hb
  change kernelBundlePoint P U F (kernelBundleIn P U a idem m (b,v)) =
    (b, kernelTransport P a.1 b.1 (m.symm v).1)
  rw [kernelBundleIn_mk P U a idem m hb.1 v]
  rfl

/-- A real stock trivialization on the same inferred topology, not on a core
whose total topology was chosen by local coordinates. -/
noncomputable def kernelBundleTrivialization :
    Trivialization F (@Bundle.TotalSpace.proj U F (kernelBundleFiber P U)) where
  toFun := kernelBundleOut P U a idem m
  invFun := kernelBundleIn P U a idem m
  source := (fun q : kernelBundleTotal P U F => q.proj) ⁻¹' kernelBundleWindow P U a
  target := kernelBundleWindow P U a ×ˢ univ
  map_source' _ h := ⟨h, mem_univ _⟩
  map_target' _ h := h.1
  left_inv' := by
    rintro ⟨b,v⟩ hb
    change kernelBundleIn P U a idem m (kernelBundleOut P U a idem m ⟨b,v⟩) = _
    have h : b ∈ kernelBundleWindow P U a := hb
    rw [kernelBundleOut_mk P U a idem m h, kernelBundleIn_mk P U a idem m h]
    simp
  right_inv' := by
    rintro ⟨b,v⟩ hb
    change kernelBundleOut P U a idem m (kernelBundleIn P U a idem m (b,v)) = _
    have h : b ∈ kernelBundleWindow P U a := hb.1
    rw [kernelBundleIn_mk P U a idem m h, kernelBundleOut_mk P U a idem m h]
    simp
  open_source := (kernelBundleWindow_isOpen P U a hU hP).preimage
    (kernelBundleProj_continuous P U F)
  open_target := (kernelBundleWindow_isOpen P U a hU hP).prod isOpen_univ
  continuousOn_toFun := kernelBundleOut_continuousOn P U a hP idem m
  continuousOn_invFun := kernelBundleIn_continuousOn P U a hP idem m
  baseSet := kernelBundleWindow P U a
  open_baseSet := kernelBundleWindow_isOpen P U a hU hP
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

scoped instance kernelBundleTrivialization_isLinear :
    (kernelBundleTrivialization P U a hU hP idem m).IsLinear ℝ := by
  constructor
  intro b _
  exact (((m : kernelBundleFiber P U a →L[ℝ] F).comp
      (kernelCodomainProjection (P a.1) (idem a.1 a.2))).comp
      (((kernelTransport P a.1 b.1)⁻¹ʳ).comp (P b.1).ker.subtypeL)).toLinearMap.isLinear

end Cannas.ActualMovingKernel
