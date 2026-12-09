import CannasHarness.CodexAIGCChapter24NativeCommutativeLevelStabilizer

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace D G] [TopologicalSpace M] [ChartedSpace E M]

section
variable [Group G]

theorem fixedElement_contMDiff (ψ : SmoothAction D G E M) (g : G) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (ψ.action g) :=
  ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

/-- The genuine derivative at the fixed point of the fixed-element
action. Its source and target tangent spaces both identify with E. -/
def stabilizerTangent (ψ : SmoothAction D G E M) (p : M) (g : ψ.stabilizer p) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g.val) p

theorem stabilizerTangent_one (ψ : SmoothAction D G E M) (p : M) (v : E) :
    stabilizerTangent ψ p 1 v = v := by
  have hId : ψ.action (1 : G) = id := funext (ψ.one)
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action (1 : G)) p) v = v
  rw [hId,mfderiv_id]
  rfl

theorem stabilizerTangent_mul (ψ : SmoothAction D G E M) (p : M)
    (g h : ψ.stabilizer p) (v : E) :
    stabilizerTangent ψ p (g*h) v = stabilizerTangent ψ p g (stabilizerTangent ψ p h v) := by
  have hfix : ψ.action h.val p = p := h.property
  have hh := mfderiv_comp_apply p
    ((fixedElement_contMDiff ψ g.val).mdifferentiableAt (by simp) (x := ψ.action h.val p))
    ((fixedElement_contMDiff ψ h.val).mdifferentiableAt (by simp) (x := p)) v
  have hcomp : ψ.action g.val ∘ ψ.action h.val = ψ.action (g*h).val := by
    funext x
    exact (ψ.mul g.val h.val x).symm
  rw [hcomp,hfix] at hh
  exact hh

end

section
variable [CommGroup G]

/-- For an abelian group, the genuine stabilizer fixes the entire orbit;
differentiation gives its pointwise identity action on orbit directions. -/
theorem stabilizerTangent_fix_orbit (ψ : SmoothAction D G E M) (p : M)
    (g : ψ.stabilizer p) (x : D) :
    stabilizerTangent ψ p g (orbitLinear ψ p x) = orbitLinear ψ p x := by
  let o := fun h : G ↦ ψ.action h p
  have h₀ : o 1 = p := ψ.one p
  have hc : ψ.action g.val ∘ o = o := by
    funext h
    change ψ.action g.val (ψ.action h p) = ψ.action h p
    rw [← ψ.mul,mul_comm g.val h,ψ.mul]
    exact congrArg (ψ.action h) g.property
  have h := mfderiv_comp_apply (1 : G)
    ((fixedElement_contMDiff ψ g.val).mdifferentiableAt (by simp) (x := o 1))
    ((orbitMap_contMDiff ψ p).mdifferentiableAt (by simp) (x := (1 : G))) x
  change (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (ψ.action g.val ∘ o) 1) x = _ at h
  rw [hc,h₀] at h
  exact h.symm

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The literal kernel of the actual moment differential in the ambient
tangent model. This definition has no chosen product chart. -/
abbrev momentKernel (μ : M → D →L[ℝ] ℝ) (p : M) : Submodule ℝ E :=
  (momentLinear (E := E) μ p).ker

theorem stabilizerTangent_preserves_momentDifferential
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ η μ) (p : M) (g : ψ.stabilizer p) (v : E) :
    momentLinear (E := E) μ p (stabilizerTangent ψ p g v) = momentLinear (E := E) μ p v := by
  have hg : ψ.action g.val p = p := g.property
  have hc : μ ∘ ψ.action g.val = μ := funext (momentValue_preserved_comm ψ η μ hμ g.val)
  have h := mfderiv_comp_apply p
    (hμ.smooth.mdifferentiableAt (by simp) (x := ψ.action g.val p))
    ((fixedElement_contMDiff ψ g.val).mdifferentiableAt (by simp) (x := p)) v
  rw [hc,hg] at h
  exact h.symm

theorem orbitRange_le_momentKernel
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ η μ) (p : M) :
    (orbitLinear ψ p).range ≤ momentKernel (E := E) μ p := by
  rintro _ ⟨v,rfl⟩
  let o := fun g : G ↦ ψ.action g p
  have h₁ : o 1 = p := ψ.one p
  have hc : μ ∘ o = fun _ : G ↦ μ p :=
    funext (fun g ↦ momentValue_preserved_comm ψ η μ hμ g p)
  have hd := mfderiv_comp_apply (1 : G)
    (hμ.smooth.mdifferentiableAt (by simp) (x := o 1))
    ((orbitMap_contMDiff ψ p).mdifferentiableAt (by simp) (x := (1 : G))) v
  change (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ) (μ ∘ o) 1) v = _ at hd
  rw [hc,mfderiv_const,h₁] at hd
  exact hd.symm

/-- Actual orbit tangent directions viewed in the literal moment kernel. -/
def orbitInMomentKernel (ψ : SmoothAction D G E M) (μ : M → D →L[ℝ] ℝ) (p : M) :
    Submodule ℝ (momentKernel (E := E) μ p) :=
  (orbitLinear ψ p).range.comap (momentKernel (E := E) μ p).subtype

/-- The actual stabilizer derivative restricted to the actual moment kernel. -/
def momentKernelStabilizer (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ η μ) (p : M) (g : ψ.stabilizer p) :
    momentKernel (E := E) μ p →ₗ[ℝ] momentKernel (E := E) μ p :=
  LinearMap.codRestrict (momentKernel (E := E) μ p)
    ((stabilizerTangent ψ p g).toLinearMap.comp (momentKernel (E := E) μ p).subtype)
    (fun v ↦ by
      change momentLinear (E := E) μ p (stabilizerTangent ψ p g v.val) = 0
      rw [stabilizerTangent_preserves_momentDifferential ψ η μ hμ p g v.val]
      exact v.property)

theorem momentKernelStabilizer_one (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ η μ) (p : M)
    (v : momentKernel (E := E) μ p) :
    momentKernelStabilizer ψ η μ hμ p 1 v = v :=
  Subtype.ext (stabilizerTangent_one ψ p v.val)

theorem momentKernelStabilizer_mul (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ η μ) (p : M)
    (g h : ψ.stabilizer p) (v : momentKernel (E := E) μ p) :
    momentKernelStabilizer ψ η μ hμ p (g*h) v =
      momentKernelStabilizer ψ η μ hμ p g (momentKernelStabilizer ψ η μ hμ p h v) :=
  Subtype.ext (stabilizerTangent_mul ψ p g h v.val)

theorem momentKernelStabilizer_fix_orbit (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ η μ) (p : M)
    (g : ψ.stabilizer p) (v : orbitInMomentKernel ψ μ p) :
    momentKernelStabilizer ψ η μ hμ p g v.val = v.val := by
  apply Subtype.ext
  change stabilizerTangent ψ p g v.val.val = v.val.val
  obtain ⟨x,hx⟩ : ∃ x : D, orbitLinear ψ p x = v.val.val := v.property
  rw [← hx]
  exact stabilizerTangent_fix_orbit ψ p g x

end

end CannasHarness.Smooth.Ch24FiniteSlice
