import CannasHarness.CodexAIGCChapter23RegularLevel

/-! Cannas da Silva §23.2 PDF150:b005: actual local level-fiber
homeomorphisms from the smooth regular-point condition, using the
Mathlib implicit normal form. No compatibility of a global atlas claimed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch23MomentImage

section TopologicalSlice
variable {M F K : Type*} [TopologicalSpace M] [TopologicalSpace F] [TopologicalSpace K]
    (f : M → F) (y : F) (e : OpenPartialHomeomorph M (F × K))
    (he : ∀ q ∈ e.source, (e q).1 = f q)

private abbrev fiberSource : Set {q : M // f q = y} := Subtype.val ⁻¹' e.source
private abbrev fiberTarget : Set K := (fun k ↦ (y,k)) ⁻¹' e.target

include he in
private def sourceMap (q : fiberSource f y e) : fiberTarget y e :=
  ⟨(e q.val.val).2, by
    have hx := e.map_source q.property
    have hq := (he q.val.val q.property).trans q.val.property
    change (y, (e q.val.val).2) ∈ e.target
    have hh : (e q.val.val) = (y, (e q.val.val).2) := Prod.ext hq rfl
    exact hh ▸ hx⟩

include he in
private def targetMap (k : fiberTarget y e) : fiberSource f y e :=
  let q := e.symm (y,k.val)
  have ht : (y,k.val) ∈ e.target := k.property
  have hq : q ∈ e.source := e.map_target ht
  ⟨⟨q, (he q hq).symm.trans (congrArg Prod.fst (e.right_inv ht))⟩, hq⟩

/-- Actual local product charts restrict to homeomorphisms of the literal
fiber patches, with forward map the second coordinate of the same chart. -/
def fiberPatchHomeomorph :
    fiberSource f y e ≃ₜ fiberTarget y e where
  toFun := sourceMap f y e he
  invFun := targetMap f y e he
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    change e.symm (y, (e q.val.val).2) = q.val.val
    have hq := (he q.val.val q.property).trans q.val.property
    have hh : (e q.val.val) = (y, (e q.val.val).2) := Prod.ext hq rfl
    exact (congrArg e.symm hh).symm.trans (e.left_inv q.property)
  right_inv k := by
    apply Subtype.ext
    exact congrArg Prod.snd (e.right_inv k.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h : Continuous (fun q : fiberSource f y e ↦ (⟨q.val.val, q.property⟩ : e.source)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact continuous_snd.comp (e.continuousOn.restrict.comp h)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have h : Continuous (fun k : fiberTarget y e ↦ (⟨(y,k.val),k.property⟩ : e.target)) :=
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    exact e.continuousOn_symm.restrict.comp h

end TopologicalSlice

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A finite-dimensional regular point has a genuine local product
homeomorphism with the first coordinate exactly the original smooth map.
The model is the kernel of the actual derivative read in the inverse chart. -/
theorem regular_local_product (f : M → F) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (p : M) (hr : Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p)) :
    let c := chartAt E p
    let K := (fderiv ℝ (f ∘ c.symm) (c p)).ker
    ∃ e : OpenPartialHomeomorph M (F × K),
      p ∈ e.source ∧ e p = (f p, 0) ∧ ∀ q ∈ e.source, (e q).1 = f q := by
  dsimp only
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let c := chartAt E p
  let x := c p
  let g := f ∘ c.symm
  have hp : p ∈ c.source := mem_chart_source E p
  have hx : x ∈ c.target := c.map_source hp
  have hp' : c.symm x = p := c.left_inv hp
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm x :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) p) hx
  have hg : ContDiffAt ℝ ∞ g x := (hf.contMDiffAt.comp x hs).contDiffAt
  let L : E →L[ℝ] F := fderiv ℝ g x
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p
  let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm x
  have hcD : c.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart p
  have hCB : C.comp B = ContinuousLinearMap.id ℝ E := hcD.symm_comp_deriv hp
  have hcb (v : E) : C (B v) = v := congrArg (fun T : E →L[ℝ] E ↦ T v) hCB
  have hd := mfderiv_comp x (hf.mdifferentiableAt (x := c.symm x) (by simp))
    (hs.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, hp'] at hd
  have hL (v : E) : L v = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p (C v) :=
    congrArg (fun T : E →L[ℝ] F ↦ T v) hd
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨v,hv⟩ := hr y
    refine ⟨B v,?_⟩
    rw [hL,hcb,hv]
  have hstrict : HasStrictFDerivAt g L x := hg.hasStrictFDerivAt (by simp)
  have htop : L.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  let d := hstrict.implicitToOpenPartialHomeomorph g L htop
  have hdsrc : x ∈ d.source := hstrict.mem_implicitToOpenPartialHomeomorph_source htop
  refine ⟨c.trans d, ⟨hp,hdsrc⟩, ?_, ?_⟩
  · change d x = _
    rw [HasStrictFDerivAt.implicitToOpenPartialHomeomorph_self]
    change (f (c.symm x), (0 : L.ker)) = _
    rw [hp']
  · intro q hq
    have hq' : q ∈ c.source := hq.1
    change (d (c q)).1 = f q
    rw [HasStrictFDerivAt.implicitToOpenPartialHomeomorph_fst]
    exact congrArg f (c.left_inv hq')

/-- The actual subspace fiber near any regular point is homeomorphic to an
open patch of the chart tangent kernel, with the center mapping to zero. -/
theorem regular_fiber_local_homeomorph (f : M → F)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (p : M)
    (hr : Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p)) :
    let c := chartAt E p
    let K := (fderiv ℝ (f ∘ c.symm) (c p)).ker
    ∃ (U : Set {q : M // f q = f p}) (T : Set K),
      IsOpen U ∧ IsOpen T ∧
      ∃ (hp : (⟨p,rfl⟩ : {q : M // f q = f p}) ∈ U) (h0 : (0 : K) ∈ T)
        (H : U ≃ₜ T), H ⟨⟨p,rfl⟩,hp⟩ = ⟨0,h0⟩ := by
  dsimp only
  obtain ⟨e,hp,he0,he⟩ := regular_local_product f hf p hr
  let U := fiberSource f (f p) e
  let T := fiberTarget (f p) e
  have hU : IsOpen U := e.open_source.preimage continuous_subtype_val
  have hT : IsOpen T := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have h0 : (0 : _) ∈ T := by
    change (f p,0) ∈ e.target
    rw [← he0]
    exact e.map_source hp
  refine ⟨U,T,hU,hT,hp,h0,fiberPatchHomeomorph f (f p) e he,?_⟩
  apply Subtype.ext
  change (e p).2 = 0
  exact congrArg Prod.snd he0

/-- The local topological model really is continuously linearly equivalent
to the kernel of the ambient manifold differential, via the actual chart. -/
def chartKernelEquiv (f : M → F) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (p : M) :
    let c := chartAt E p
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p).ker ≃L[ℝ]
      (fderiv ℝ (f ∘ c.symm) (c p)).ker := by
  dsimp only
  let c := chartAt E p
  let x := c p
  have hp : p ∈ c.source := mem_chart_source E p
  have hx : x ∈ c.target := c.map_source hp
  have hp' : c.symm x = p := c.left_inv hp
  have he : c.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart p
  let B : E ≃L[ℝ] E := he.mfderiv hp
  let A : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p
  let K : E →L[ℝ] F := fderiv ℝ (f ∘ c.symm) x
  have hc := mfderiv_comp x (hf.mdifferentiableAt (x := c.symm x) (by simp))
    (he.mdifferentiableAt_symm hx)
  rw [mfderiv_eq_fderiv, hp'] at hc
  have hK (v : E) : K v = A (B.symm v) := congrArg (fun L : E →L[ℝ] F ↦ L v) hc
  change A.ker ≃L[ℝ] K.ker
  have hforward (v : A.ker) : B v.val ∈ K.ker := by
    change K (B v.val) = 0
    rw [hK, B.symm_apply_apply]
    exact v.property
  have hback (v : K.ker) : B.symm v.val ∈ A.ker := by
    change A (B.symm v.val) = 0
    rw [← hK]
    exact v.property
  refine
    { toFun := fun v ↦ ⟨B v.val, hforward v⟩
      invFun := fun v ↦ ⟨B.symm v.val, hback v⟩
      left_inv := fun v ↦ Subtype.ext (B.symm_apply_apply v.val)
      right_inv := fun v ↦ Subtype.ext (B.apply_symm_apply v.val)
      map_add' := fun a b ↦ Subtype.ext (B.map_add a.val b.val)
      map_smul' := fun t a ↦ Subtype.ext (B.map_smul t a.val)
      continuous_toFun := (B.continuous.comp continuous_subtype_val).subtype_mk hforward
      continuous_invFun := (B.symm.continuous.comp continuous_subtype_val).subtype_mk hback }

#print axioms chartKernelEquiv
#print axioms fiberPatchHomeomorph
#print axioms regular_local_product
#print axioms regular_fiber_local_homeomorph
end CannasHarness.Smooth.Ch23MomentImage
