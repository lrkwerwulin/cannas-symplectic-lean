import CannasHarness.CodexAIGCChapter23MomentImage
import CannasHarness.CodexAIGCChapter23SmoothFiberChart

/-! Cannas da Silva §23.2 PDF151:b011–013 / PDF152:b001:
a transverse slice parametrization in an actual ambient chart and the
invertible differential of its genuine local orbit product. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped Manifold ContDiff
open Set Filter Topology ChartedSpace

namespace CannasHarness.Smooth.Ch23ProperSlice
open Ch23MomentImage

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Slice through p in its actual ambient chart: take the affine plane
parallel to the image of K by the differential of that chart. -/
def chartSlice (p : M) (K : Submodule ℝ E) (v : K) : M :=
  let c := chartAt E p
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p
  c.symm (c p + B v.val)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem chartSlice_zero (p : M) (K : Submodule ℝ E) : chartSlice p K 0 = p := by
  let c := chartAt E p
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p
  change c.symm (c p + B (0 : E)) = p
  rw [map_zero, add_zero, c.left_inv (mem_chart_source E p)]

omit [FiniteDimensional ℝ E] in
theorem chartSlice_smoothAt (p : M) (K : Submodule ℝ E) :
    ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (chartSlice p K) 0 := by
  let c := chartAt E p
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p
  let a : K → E := fun v ↦ c p + B v.val
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (B.contDiff.comp K.subtypeL.contDiff)
  have h0 : a 0 = c p := by simp [a]
  have hp := c.map_source (mem_chart_source E p)
  have hc := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := p) (n := ∞) _ hp).contMDiffAt
    (c.open_target.mem_nhds hp)
  rw [← h0] at hc
  exact hc.comp 0 ha.contMDiff.contMDiffAt

omit [FiniteDimensional ℝ E] in
theorem chartSlice_mfderiv (p : M) (K : Submodule ℝ E) :
    mfderiv 𝓘(ℝ,K) 𝓘(ℝ,E) (chartSlice p K) 0 = K.subtypeL := by
  let c := chartAt E p
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p
  let a : K → E := fun v ↦ c p + B v.val
  have h0 : a 0 = c p := by simp [a]
  have hp := mem_chart_source E p
  have hcd : c.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart p
  have ha : HasFDerivAt a (B.comp K.subtypeL) 0 := by
    simpa [a] using (B.comp K.subtypeL).hasFDerivAt.const_add (c p)
  have hd := mfderiv_comp (0 : K)
    (h0 ▸ hcd.mdifferentiableAt_symm (c.map_source hp))
    ha.differentiableAt.mdifferentiableAt
  change mfderiv 𝓘(ℝ,K) 𝓘(ℝ,E) (c.symm ∘ a) 0 =
    K.subtypeL
  rw [hd, h0, mfderiv_eq_fderiv, ha.fderiv]
  let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (c p)
  change C.comp (B.comp K.subtypeL) = K.subtypeL
  rw [← ContinuousLinearMap.comp_assoc]
  have hCB : C.comp B = ContinuousLinearMap.id ℝ E := hcd.symm_comp_deriv hp
  rw [hCB, ContinuousLinearMap.id_comp]

/-- The actual local orbit product with the transverse chart slice. -/
def chartSliceProduct (ψ : SmoothAction D G E M) (p : M) (K : Submodule ℝ E)
    (gv : G × K) : M :=
  ψ.action gv.1 (chartSlice p K gv.2)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,D) ∞ G] in
theorem chartSliceProduct_smoothAt (ψ : SmoothAction D G E M) (p : M) (K : Submodule ℝ E) :
    ContMDiffAt (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞ (chartSliceProduct ψ p K) (1,0) := by
  have hs0 := (chartSlice_smoothAt p K).comp (1,0)
    (contMDiffAt_snd : ContMDiffAt (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,K) ∞
      (Prod.snd : G × K → K) (1,0))
  have hs : ContMDiffAt (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞
      (fun x : G × K ↦ chartSlice p K x.2) (1,0) := hs0
  have hf : ContMDiffAt (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,D) ∞
      (Prod.fst : G × K → G) (1,0) := contMDiffAt_fst
  have ha := ψ.smooth.contMDiffAt (x := ((1 : G), chartSlice p K 0))
  have hh := ha.comp (1,0) (hf.prodMk hs)
  exact hh

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,D) ∞ G] in
theorem chartSliceProduct_mfderiv_apply (ψ : SmoothAction D G E M) (p : M)
    (K : Submodule ℝ E) (v : D × K) :
    mfderiv (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) (chartSliceProduct ψ p K) (1,0) v =
      orbitLinear ψ p v.1 + v.2.val := by
  have hl : (fun g : G ↦ chartSliceProduct ψ p K (g,0)) = (fun g ↦ ψ.action g p) := by
    funext g
    exact congrArg (ψ.action g) (chartSlice_zero p K)
  have hr : (fun w : K ↦ chartSliceProduct ψ p K (1,w)) = chartSlice p K :=
    funext fun w ↦ ψ.one (chartSlice p K w)
  have hd := mfderiv_prod_eq_add_apply (v := v)
    ((chartSliceProduct_smoothAt ψ p K).mdifferentiableAt (by simp))
  rwa [hl, hr, chartSlice_mfderiv] at hd

omit [IsManifold 𝓘(ℝ,D) ∞ G] in
/-- A complement to the injective actual orbit differential makes the
actual derivative of the slice product a continuous linear isomorphism. -/
theorem chartSliceProduct_mfderiv_equiv (ψ : SmoothAction D G E M) (p : M)
    (ho : Function.Injective (orbitLinear ψ p)) (K : Submodule ℝ E)
    (hK : IsCompl (orbitLinear ψ p).range K) :
    ∃ A : (D × K) ≃L[ℝ] E,
      A.toContinuousLinearMap =
        mfderiv (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) (chartSliceProduct ψ p K) (1,0) := by
  let e : D ≃ₗ[ℝ] (orbitLinear ψ p).range := LinearEquiv.ofInjective (orbitLinear ψ p) ho
  let A : (D × K) ≃ₗ[ℝ] E :=
    (e.prodCongr (LinearEquiv.refl ℝ K)).trans (Submodule.prodEquivOfIsCompl _ _ hK)
  refine ⟨A.toContinuousLinearEquiv,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  exact (chartSliceProduct_mfderiv_apply ψ p K v).symm

omit [FiniteDimensional ℝ E] in
/-- Finite-dimensional manifold inversion, implemented in the actual
source and target charts, returns an open partial homeomorphism that
agrees with the original manifold map on its source. -/
private theorem manifoldIFT {P H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace P] [ChartedSpace H P] [IsManifold 𝓘(ℝ,H) ∞ P]
    (f : P → M) (p : P) (hf : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ f p)
    (A : H ≃L[ℝ] E) (hA : A.toContinuousLinearMap = mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) f p) :
    ∃ d : OpenPartialHomeomorph P M, p ∈ d.source ∧ EqOn d f d.source := by
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  let c := chartAt H p
  let b := chartAt E (f p)
  let x := c p
  let g : H → E := b ∘ f ∘ c.symm
  have hc := mem_chart_source H p
  have hb := mem_chart_source E (f p)
  have hx : x ∈ c.target := c.map_source hc
  have hx' : c.symm x = p := c.left_inv hc
  have hcd : c.MDifferentiable 𝓘(ℝ,H) 𝓘(ℝ,H) := mdifferentiable_chart p
  have hbd : b.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart (f p)
  have hsc := (contMDiffOn_chart_symm (I := 𝓘(ℝ,H)) (x := p) (n := ∞) _ hx).contMDiffAt
    (c.open_target.mem_nhds hx)
  have hsb := (contMDiffOn_chart (I := 𝓘(ℝ,E)) (x := f p) (n := ∞) _ hb).contMDiffAt
    (b.open_source.mem_nhds hb)
  have hsc' : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ c.symm x := hsc
  have hf' : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ f (c.symm x) := hx'.symm ▸ hf
  have hsb' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ b ((f ∘ c.symm) x) := by
    simpa only [Function.comp_apply,hx'] using hsb
  have hg : ContDiffAt ℝ ∞ g x := (hsb'.comp x (hf'.comp x hsc')).contDiffAt
  let Ac : H ≃L[ℝ] H := (hcd.mfderiv hc).symm
  let Ab : E ≃L[ℝ] E := hbd.mfderiv hb
  let T := (Ac.trans A).trans Ab
  have hd₁ := mfderiv_comp x (hf'.mdifferentiableAt (by simp)) (hcd.mdifferentiableAt_symm hx)
  have hd₂ := mfderiv_comp x (hsb'.mdifferentiableAt (by simp))
    ((hf'.comp x hsc').mdifferentiableAt (by simp))
  have hT : fderiv ℝ g x = T.toContinuousLinearMap := by
    change fderiv ℝ (b ∘ (f ∘ c.symm)) x = _
    rw [← mfderiv_eq_fderiv, hd₂, hd₁]
    have hcb : f (c.symm x) = f p := congrArg f hx'
    change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) b (f (c.symm x))).comp
      ((mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) f (c.symm x)).comp
        (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,H) c.symm x)) = _
    rw [hx', ← hA]
    rfl
  have hstrict : HasStrictFDerivAt g T.toContinuousLinearMap x := by
    rw [← hT]
    exact hg.hasStrictFDerivAt (by simp)
  let e := hstrict.toOpenPartialHomeomorph g
  have he : (e : H → E) = g := hstrict.toOpenPartialHomeomorph_coe
  have hxe : x ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  let d := (c.trans e).trans b.symm
  let U := interior (f ⁻¹' b.source)
  have hpU : p ∈ U := mem_interior_iff_mem_nhds.mpr (hf.continuousAt (b.open_source.mem_nhds hb))
  have hxp : g x = b (f p) := congrArg (fun t ↦ b (f t)) hx'
  have hpd : p ∈ d.source := by
    refine ⟨⟨hc,hxe⟩,?_⟩
    change e x ∈ b.target
    rw [he,hxp]
    exact b.map_source hb
  refine ⟨d.restrOpen U isOpen_interior, ⟨hpd,hpU⟩,?_⟩
  intro q hq
  have hq' : q ∈ c.source := hq.1.1.1
  have hval : e (c q) = b (f q) := by rw [he]; exact congrArg (fun t ↦ b (f t)) (c.left_inv hq')
  have hfq : f q ∈ b.source := interior_subset (s := f ⁻¹' b.source) hq.2
  change b.symm (e (c q)) = f q
  rw [hval,b.left_inv hfq]

/-- At an injective orbit differential, the concrete transverse chart
parametrization has a genuine local product inverse by the Banach IFT. -/
theorem exists_chartSliceLocalProduct (ψ : SmoothAction D G E M) (p : M)
    (ho : Function.Injective (orbitLinear ψ p)) :
    ∃ K : Submodule ℝ E, IsCompl (orbitLinear ψ p).range K ∧
      ∃ e : OpenPartialHomeomorph (G × K) M, (1,0) ∈ e.source ∧
        EqOn e (chartSliceProduct ψ p K) e.source := by
  obtain ⟨K,hK⟩ := (orbitLinear ψ p).range.exists_isCompl
  obtain ⟨A,hA⟩ := chartSliceProduct_mfderiv_equiv ψ p ho K hK
  let I := 𝓘(ℝ,D).prod 𝓘(ℝ,K)
  letI : ChartedSpace (D × K) (G × K) :=
    (inferInstance : ChartedSpace (ModelProd D K) (G × K))
  have he : (𝓘(ℝ,D × K)) = I := modelWithCornersSelf_prod
  haveI : IsManifold 𝓘(ℝ,D × K) ∞ (G × K) := he ▸ (inferInstance : IsManifold I ∞ (G × K))
  refine ⟨K,hK,manifoldIFT (chartSliceProduct ψ p K) (1,0) ?_ A ?_⟩
  · rw [he]
    exact chartSliceProduct_smoothAt ψ p K
  · rw [he]
    exact hA

/-- The preceding local product applies in the ambient manifold at each
regular point of an actual moment map. This is not yet its restriction
to the regular level. -/
theorem exists_chartSliceLocalProduct_of_momentSurjective
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ η μ) (p : M)
    (hr : Function.Surjective (momentLinear (E := E) μ p)) :
    ∃ K : Submodule ℝ E, IsCompl (orbitLinear ψ p).range K ∧
      ∃ e : OpenPartialHomeomorph (G × K) M, (1,0) ∈ e.source ∧
        EqOn e (chartSliceProduct ψ p K) e.source :=
  exists_chartSliceLocalProduct ψ p ((moment_surjective_iff_orbit_injective ψ η μ h p).mp hr)

#print axioms exists_chartSliceLocalProduct_of_momentSurjective
#print axioms exists_chartSliceLocalProduct
#print axioms chartSlice_zero
#print axioms chartSlice_smoothAt
#print axioms chartSlice_mfderiv
#print axioms chartSliceProduct_smoothAt
#print axioms chartSliceProduct_mfderiv_apply
#print axioms chartSliceProduct_mfderiv_equiv

end CannasHarness.Smooth.Ch23ProperSlice
