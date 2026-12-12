import CannasHarness.Chapter22ActualHW17ConstantRankStraighten
import CannasHarness.Chapter22ActualHW17ConstantRankLinearSplit

/-! An actual finite-dimensional constant-rank local graph, without supplied
linear splitting, inverse map, product chart, or graph. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Topology
open Set Function
namespace CannasHarness.Smooth.Ch22HW17.ConstantRank

variable {E F P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem linearRangeRank_of_actual_coordinate_equivs (s : P ≃L[ℝ] E)
    (t : F ≃L[ℝ] Q) (A : E →L[ℝ] F) :
    Module.finrank ℝ (LinearMap.range
      (t.toContinuousLinearMap.comp (A.comp s.toContinuousLinearMap)).toLinearMap) =
      Module.finrank ℝ (LinearMap.range A.toLinearMap) := by
  let B := (t.toContinuousLinearMap.comp (A.comp s.toContinuousLinearMap)).toLinearMap
  let C : LinearMap.range A.toLinearMap →ₗ[ℝ] LinearMap.range B :=
    { toFun v := ⟨t v.val, by
        obtain ⟨x,hx⟩ := v.property
        refine ⟨s.symm x,?_⟩
        change t (A (s (s.symm x))) = t v.val
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact congrArg t hx⟩
      map_add' u v := Subtype.ext (t.map_add _ _)
      map_smul' a v := Subtype.ext (t.map_smul _ _) }
  have hC : Function.Bijective C := by
    refine ⟨?_,?_⟩
    · intro u v huv
      exact Subtype.ext (t.injective (congrArg Subtype.val huv))
    · intro w
      obtain ⟨p,hp⟩ := w.property
      let a : LinearMap.range A.toLinearMap := ⟨A (s p),⟨s p,rfl⟩⟩
      exact ⟨a,Subtype.ext hp⟩
  exact (LinearEquiv.ofBijective C hC).symm.finrank_eq

theorem fderiv_after_actual_linear_coordinate_equivs (s : P ≃L[ℝ] E)
    (t : F ≃L[ℝ] Q) {f : E → F} {p : P} (hf : DifferentiableAt ℝ f (s p)) :
    fderiv ℝ ((t : F → Q) ∘ f ∘ s) p =
      t.toContinuousLinearMap.comp ((fderiv ℝ f (s p)).comp s.toContinuousLinearMap) := by
  have hS : HasFDerivAt (s : P → E) s.toContinuousLinearMap p := s.toContinuousLinearMap.hasFDerivAt
  have hT : HasFDerivAt (t : F → Q) t.toContinuousLinearMap (f (s p)) :=
    t.toContinuousLinearMap.hasFDerivAt
  exact (hT.comp p (hf.hasFDerivAt.comp p hS)).fderiv

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

abbrev kernelAt (f : E → F) (x : E) := LinearMap.ker (fderiv ℝ f x).toLinearMap
abbrev rangeAt (f : E → F) (x : E) := LinearMap.range (fderiv ℝ f x).toLinearMap

/-- Retain the real product chart, the full smooth graph over its horizontal
factor, and the exact original fiber identity. -/
structure LocalRankGraph (f : E → F) (O : Set E) (x : E) where
  complement : Submodule ℝ F
  sourceLinear : (kernelAt f x × rangeAt f x) ≃L[ℝ] E
  targetLinear : F ≃L[ℝ] (rangeAt f x × complement)
  chart : OpenPartialHomeomorph (kernelAt f x × rangeAt f x) (kernelAt f x × rangeAt f x)
  baseInSource : sourceLinear.symm x ∈ chart.source
  chartFormula : ∀ z, chart z = (z.1,(targetLinear (f (sourceLinear z))).1)
  U : Set (kernelAt f x)
  V : Set (rangeAt f x)
  openU : IsOpen U
  openV : IsOpen V
  baseVert : (sourceLinear.symm x).1 ∈ U
  baseHorz : (targetLinear (f x)).1 ∈ V
  targetContains : U ×ˢ V ⊆ chart.target
  originalDomain : MapsTo (sourceLinear ∘ chart.symm) (U ×ˢ V) O
  inverseSmooth : ContDiffOn ℝ ∞ chart.symm (U ×ˢ V)
  graph : rangeAt f x → complement
  graphSmooth : ContDiffOn ℝ ∞ graph V
  exactGraph : ∀ w ∈ U ×ˢ V,
    targetLinear (f (sourceLinear (chart.symm w))) = (w.2,graph w.2)

theorem actualFiniteDimensionalConstantRankGraph
    {f : E → F} {O : Set E} {x : E} (hO : IsOpen O) (hx : x ∈ O)
    (hf : ContDiffOn ℝ ∞ f O)
    (hr : ∀ y ∈ O, Module.finrank ℝ (rangeAt f y) = Module.finrank ℝ (rangeAt f x)) :
    Nonempty (LocalRankGraph f O x) := by
  obtain ⟨C,_,s,t,hd⟩ := actualLinearDerivativeSplitting (fderiv ℝ f x)
  let p₀ := s.symm x
  let V₀ := s ⁻¹' O
  let F₀ := (t : F → rangeAt f x × C) ∘ f ∘ s
  have h0 : s p₀ = x := s.apply_symm_apply x
  have hp : p₀ ∈ V₀ := show s p₀ ∈ O from h0.symm ▸ hx
  have hv : IsOpen V₀ := hO.preimage s.continuous
  have hs (p : kernelAt f x × rangeAt f x) (hpv : p ∈ V₀) :
      ContDiffAt ℝ ∞ f (s p) := (hf _ hpv).contDiffAt (hO.mem_nhds hpv)
  have hF₀ : ContDiffOn ℝ ∞ F₀ V₀ := by
    intro p hpm
    exact (t.toContinuousLinearMap.contDiff.contDiffAt.comp p
      ((hs p hpm).comp p s.toContinuousLinearMap.contDiff.contDiffAt)).contDiffWithinAt
  have hcalc (p : kernelAt f x × rangeAt f x) (hpm : p ∈ V₀) :
      fderiv ℝ F₀ p = t.toContinuousLinearMap.comp
        ((fderiv ℝ f (s p)).comp s.toContinuousLinearMap) :=
    fderiv_after_actual_linear_coordinate_equivs s t ((hs p hpm).differentiableAt (by simp))
  have hproj : (ContinuousLinearMap.fst ℝ (rangeAt f x) C).comp (fderiv ℝ F₀ p₀) =
      ContinuousLinearMap.snd ℝ (kernelAt f x) (rangeAt f x) := by
    rw [hcalc p₀ hp,h0]
    apply ContinuousLinearMap.ext
    intro p
    exact congrArg Prod.fst (hd p)
  have hrank (p : kernelAt f x × rangeAt f x) (hpm : p ∈ V₀) :
      Module.finrank ℝ (LinearMap.range (fderiv ℝ F₀ p).toLinearMap) =
        Module.finrank ℝ (rangeAt f x) := by
    rw [hcalc p hpm]
    exact (linearRangeRank_of_actual_coordinate_equivs s t (fderiv ℝ f (s p))).trans (hr _ hpm)
  obtain ⟨e,hef,hes,_,U,V,hU,hV,hu,hv',hTarget,hMaps,hInv,γ,hγ,hGraph⟩ :=
    splitConstantRank_actualLocalGraph hv hp hF₀ hproj hrank
  refine ⟨⟨C,s,t,e,hes,?_,U,V,hU,hV,hu,?_,hTarget,hMaps,hInv,γ,hγ,hGraph⟩⟩
  · intro z
    exact congrFun hef z
  · change (t (f x)).1 ∈ V
    change (t (f (s p₀))).1 ∈ V at hv'
    rwa [h0] at hv'

#print axioms linearRangeRank_of_actual_coordinate_equivs
#print axioms actualFiniteDimensionalConstantRankGraph
end CannasHarness.Smooth.Ch22HW17.ConstantRank
