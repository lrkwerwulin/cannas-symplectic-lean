import CannasHarness.CodexAIGCChapter23MomentImage
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Cannas da Silva §23.2 PDF150:b005 and PDF151:b008–009:
the ambient native orbit map has constant differential rank by actual
translation and action diffeomorphisms. This is a prerequisite to the
freeness-to-regularity implication. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23MomentImage

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The genuine fixed-element action, with inverse from the group action
by the inverse element; no freeness or moment regularity is assumed. -/
def orbitActionDiffeomorph (ψ : SmoothAction D G E M) (g : G) :
    M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M where
  toFun := ψ.action g
  invFun := ψ.action g⁻¹
  left_inv p := by rw [← ψ.mul, inv_mul_cancel, ψ.one]
  right_inv p := by rw [← ψ.mul, mul_inv_cancel, ψ.one]
  contMDiff_toFun := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

/-- Left translation in the actual Lie group is a genuine diffeomorphism. -/
def orbitLeftTranslation (g : G) : G ≃ₘ⟮𝓘(ℝ,D),𝓘(ℝ,D)⟯ G where
  toEquiv := Equiv.mulLeft g
  contMDiff_toFun := contMDiff_const.mul contMDiff_id
  contMDiff_invFun := contMDiff_const.mul contMDiff_id

/-- Rank invariance is witnessed by the actual tangent equivalences of
left translation and fixed action in the orbit identity. -/
theorem nativeOrbitDifferential_translation (ψ : SmoothAction D G E M) (p : M) (g : G) :
    ∃ (L : D ≃L[ℝ] D) (A : E ≃L[ℝ] E),
      L.toContinuousLinearMap =
        mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (orbitLeftTranslation (D := D) g) 1 ∧
      A.toContinuousLinearMap =
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (orbitActionDiffeomorph ψ g) p ∧
      (∀ v : D, mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun h ↦ ψ.action h p) g (L v) =
        A (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun h ↦ ψ.action h p) 1 v)) := by
  let l := orbitLeftTranslation (D := D) g
  let a := orbitActionDiffeomorph ψ g
  let f : G → M := fun h ↦ ψ.action h p
  have hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  let L : D ≃L[ℝ] D := l.mfderivToContinuousLinearEquiv (by simp) (1 : G)
  let A : E ≃L[ℝ] E := a.mfderivToContinuousLinearEquiv (by simp) p
  have hcomp : f ∘ l = a ∘ f := funext fun x ↦ ψ.mul g x p
  have hl : l (1 : G) = g := mul_one g
  have hb : f (1 : G) = p := ψ.one p
  have hleft := mfderiv_comp (1 : G) (hf.mdifferentiableAt (x := l 1) (by simp))
    (l.contMDiff_toFun.mdifferentiableAt (by simp))
  have hright := mfderiv_comp (1 : G) (a.contMDiff_toFun.mdifferentiableAt (x := f 1) (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [hcomp] at hleft
  have hder := hleft.symm.trans hright
  rw [hl,hb] at hder
  exact ⟨L,A,rfl,rfl,fun v ↦ congrArg (fun T : D →L[ℝ] E ↦ T v) hder⟩

/-- The actual native ambient orbit differential has constant rank.
This includes nonfree actions and uses no level-set structure. -/
theorem nativeOrbitDifferential_constantRank (ψ : SmoothAction D G E M) (p : M) (g : G) :
    Module.finrank ℝ (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun h ↦ ψ.action h p) g).range =
    Module.finrank ℝ (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun h ↦ ψ.action h p) 1).range := by
  obtain ⟨L,A,_,_,he⟩ := nativeOrbitDifferential_translation ψ p g
  let F₁ : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun h ↦ ψ.action h p) 1
  let Fg : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun h ↦ ψ.action h p) g
  have hm : Fg.range = F₁.range.map A.toLinearEquiv.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨F₁ (L.symm x),⟨L.symm x,rfl⟩,?_⟩
      have h := he (L.symm x)
      rw [L.apply_symm_apply] at h
      exact h.symm
    · rintro ⟨z,⟨x,rfl⟩,rfl⟩
      exact ⟨L x,he x⟩
  change Module.finrank ℝ Fg.range = Module.finrank ℝ F₁.range
  rw [hm,LinearEquiv.finrank_map_eq]

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Freeness at the actual point makes its orbit map injective as a
function, without yet asserting injectivity of its differential. -/
theorem nativeOrbitMap_injective_of_free (ψ : SmoothAction D G E M) (p : M)
    (hf : ∀ g : G, ψ.action g p = p → g = 1) :
    Function.Injective (fun g ↦ ψ.action g p) := by
  intro g k hk
  have h := congrArg (ψ.action k⁻¹) hk
  rw [← ψ.mul, ← ψ.mul, inv_mul_cancel, ψ.one] at h
  exact (inv_mul_eq_one.mp (hf (k⁻¹ * g) h)).symm

section InChart
open ChartedSpace
variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Constant rank persists after writing the ambient orbit map in the
actual chart of the free point, wherever the orbit meets its source.
This prepares the projected-rank local product without assuming immersion. -/
theorem nativeOrbitInChart_constantRank (ψ : SmoothAction D G E M) (p : M) (g : G)
    (hg : ψ.action g p ∈ (chartAt E p).source) :
    let f : G → E := (chartAt E p) ∘ (fun h ↦ ψ.action h p)
    Module.finrank ℝ (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f g).range =
      Module.finrank ℝ (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f 1).range := by
  let c := chartAt E p
  let f : G → M := fun h ↦ ψ.action h p
  have hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hc : c.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart p
  have hl (h : G) (hh : f h ∈ c.source) :
      Module.finrank ℝ (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (c ∘ f) h).range =
        Module.finrank ℝ (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f h).range := by
    let A : E ≃L[ℝ] E := hc.mfderiv hh
    let T : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f h
    have hcomp : (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (c ∘ f) h) =
        A.toContinuousLinearMap.comp T :=
      mfderiv_comp h (hc.mdifferentiableAt hh) (hf.mdifferentiableAt (by simp))
    change Module.finrank ℝ (show D →L[ℝ] E from
      mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (c ∘ f) h).range = Module.finrank ℝ T.range
    rw [hcomp]
    change Module.finrank ℝ (A.toLinearEquiv.toLinearMap.comp T.toLinearMap).range =
      Module.finrank ℝ T.range
    rw [LinearMap.range_comp,LinearEquiv.finrank_map_eq]
  have h1 : f (1 : G) ∈ c.source := by
    change ψ.action 1 p ∈ c.source
    rw [ψ.one]
    exact mem_chart_source E p
  exact (hl g hg).trans ((nativeOrbitDifferential_constantRank ψ p g).trans (hl 1 h1).symm)

#print axioms nativeOrbitInChart_constantRank
end InChart

section Projection
variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]

/-- Project onto the range of the derivative at a selected point.
For a second derivative of the same rank, whenever the projection
remains surjective the two kernels coincide. -/
theorem exists_rangeProjection_preserves_kernel (T : D →L[ℝ] E) :
    ∃ P : E →L[ℝ] T.range,
      (∀ y : T.range, P y.val = y) ∧ Function.Surjective (P.comp T) ∧
      ∀ S : D →L[ℝ] E, Module.finrank ℝ S.range = Module.finrank ℝ T.range →
        Function.Surjective (P.comp S) →
        (P.comp S).toLinearMap.ker = S.toLinearMap.ker := by
  obtain ⟨K,hK⟩ := T.range.exists_isCompl
  let P : E →L[ℝ] T.range := (T.range.projectionOnto K hK).toContinuousLinearMap
  have hP (y : T.range) : P y.val = y := Submodule.projectionOnto_apply_left hK y
  refine ⟨P,hP,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := y.property
    refine ⟨x,?_⟩
    change P (T x) = y
    exact (congrArg P (show T x = y.val from hx)).trans (hP y)
  · intro S hr hs
    symm
    have hle : S.toLinearMap.ker ≤ (P.comp S).toLinearMap.ker := by
      intro x hx
      change S x = 0 at hx
      change P (S x) = 0
      rw [hx,map_zero]
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hd₁ := LinearMap.finrank_range_add_finrank_ker S.toLinearMap
    have hd₂ := LinearMap.finrank_range_add_finrank_ker (P.comp S).toLinearMap
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective (P.comp S).toLinearMap from hs),
      finrank_top] at hd₂
    change Module.finrank ℝ S.range + _ = _ at hd₁
    omega

variable [IsManifold 𝓘(ℝ,E) ∞ M]

open ChartedSpace in
/-- The actual charted orbit map projects onto its derivative range at
the identity. Wherever this native projected derivative is onto in the
chart source, it has the exact kernel of the unprojected derivative. -/
theorem nativeOrbitProjectedDifferential (ψ : SmoothAction D G E M) (p : M) :
    let c := chartAt E p
    let f : G → E := c ∘ (fun h ↦ ψ.action h p)
    let T : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f 1
    let R := T.range
    ∃ P : E →L[ℝ] R,
      Function.Surjective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) (P ∘ f) 1) ∧
      ∀ h : G, ψ.action h p ∈ c.source →
        Function.Surjective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) (P ∘ f) h) →
        (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) (P ∘ f) h).ker =
          (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f h).ker := by
  dsimp only
  let c := chartAt E p
  let o : G → M := fun h ↦ ψ.action h p
  let f : G → E := c ∘ o
  let L (h : G) : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f h
  let R := (L 1).range
  obtain ⟨P,_,hP,hker⟩ := exists_rangeProjection_preserves_kernel (L 1)
  have ho : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ o :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hcd : c.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) := mdifferentiable_chart p
  let L' (h : G) : D →L[ℝ] R := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,R) (P ∘ f) h
  have he (h : G) (hh : o h ∈ c.source) : L' h = P.comp (L h) := by
    have hf := (hcd.mdifferentiableAt hh).comp h (ho.mdifferentiableAt (by simp))
    have hP' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,R) P (f h) :=
      P.differentiableAt.mdifferentiableAt
    have hd := mfderiv_comp h hP' hf
    have hdP : (show E →L[ℝ] R from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,R) P (f h)) = P := by
      rw [mfderiv_eq_fderiv,P.fderiv]
    change L' h =
      (show E →L[ℝ] R from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,R) P (f h)).comp (L h) at hd
    exact hd.trans (congrArg (fun A : E →L[ℝ] R ↦ A.comp (L h)) hdP)
  have h1 : o (1 : G) ∈ c.source := by
    change ψ.action 1 p ∈ c.source
    rw [ψ.one]
    exact mem_chart_source E p
  refine ⟨P,?_,?_⟩
  · change Function.Surjective (L' 1)
    rw [he 1 h1]
    exact hP
  · intro h hh hsur
    change Function.Surjective (L' h) at hsur
    change (L' h).ker = (L h).ker
    rw [he h hh] at hsur ⊢
    exact hker (L h) (nativeOrbitInChart_constantRank ψ p h hh) hsur

#print axioms nativeOrbitProjectedDifferential
end Projection

#print axioms nativeOrbitMap_injective_of_free
#print axioms exists_rangeProjection_preserves_kernel
#print axioms orbitActionDiffeomorph
#print axioms orbitLeftTranslation
#print axioms nativeOrbitDifferential_translation
#print axioms nativeOrbitDifferential_constantRank
end CannasHarness.Smooth.Ch23MomentImage
