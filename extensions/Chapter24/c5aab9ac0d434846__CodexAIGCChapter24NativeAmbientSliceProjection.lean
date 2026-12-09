import CannasHarness.CodexAIGCChapter24NativeTangentSliceComplement

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff BigOperators
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Extend the orbit component of the chosen tangent splitting to the
ambient space, keeping its invariance after finite averaging. Its
restriction has the exact prescribed transverse kernel. -/
theorem exists_nativeAmbientSliceProjection
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ η μ) (p : M)
    [Fintype ↥(ψ.stabilizer p)]
    (N : Submodule ℝ (momentKernel (E := E) μ p))
    (hC : IsCompl (orbitInMomentKernel ψ μ p) N)
    (hN : ∀ g : ψ.stabilizer p, N.map (momentKernelStabilizer ψ η μ hμ p g) = N) :
    ∃ P : E →L[ℝ] (orbitLinear ψ p).range,
      (∀ v : (orbitLinear ψ p).range, P v.val = v) ∧
      (∀ (g : ψ.stabilizer p) (v : E), P (stabilizerTangent ψ p g v) = P v) ∧
      (∀ v : momentKernel (E := E) μ p, P v.val = 0 ↔ v ∈ N) := by
  let K := momentKernel (E := E) μ p
  let O := (orbitLinear ψ p).range
  let Q := orbitInMomentKernel ψ μ p
  have hOK : O ≤ K := orbitRange_le_momentKernel ψ η μ hμ p
  let a : Q ≃ₗ[ℝ] O := Submodule.comapSubtypeEquivOfLe hOK
  obtain ⟨B,hB⟩ := K.exists_isCompl
  let P₁ : E →ₗ[ℝ] K := K.projectionOnto B hB
  let P₂ : K →ₗ[ℝ] Q := Q.projectionOnto N hC
  let P₀ : E →ₗ[ℝ] O := a.toLinearMap.comp (P₂.comp P₁)
  let A : ψ.stabilizer p → E →ₗ[ℝ] E := fun g ↦ (stabilizerTangent ψ p g).toLinearMap
  let P := reynoldsRetraction A P₀
  have hP₀ (v : K) : P₀ v.val = a (P₂ v) := by
    change a (P₂ (P₁ v.val)) = _
    rw [Submodule.projectionOnto_apply_left hB v]
  have hFix (g : ψ.stabilizer p) (o : O) : A g o.val = o.val := by
    obtain ⟨x,hx⟩ : ∃ x : D, orbitLinear ψ p x = o.val := o.property
    rw [← hx]
    exact stabilizerTangent_fix_orbit ψ p g x
  have hP₀O (o : O) : P₀ o.val = o := by
    let q : Q := a.symm o
    have h := hP₀ q.val
    change P₀ o.val = a (P₂ q.val) at h
    rw [Submodule.projectionOnto_apply_left hC q,a.apply_symm_apply] at h
    exact h
  have hPO (o : O) : P o.val = o :=
    reynoldsRetraction_is_retraction A P₀ hFix hP₀O o
  have hPA (g : ψ.stabilizer p) (v : E) : P (A g v) = P v :=
    reynoldsRetraction_invariant A P₀ (stabilizerTangent_mul ψ p) g v
  have hPN (v : K) (hv : v ∈ N) : P v.val = 0 := by
    change reynoldsRetraction A P₀ v.val = 0
    rw [reynoldsRetraction_apply]
    have hh (g : ψ.stabilizer p) : P₀ (A g v.val) = 0 := by
      let w := momentKernelStabilizer ψ η μ hμ p g v
      have hw : w ∈ N := by
        rw [← hN g]
        exact ⟨v,hv,rfl⟩
      have hw₂ : P₂ w = 0 := by
        change w ∈ P₂.ker
        change w ∈ (Q.projectionOnto N hC).ker
        rwa [Submodule.ker_projectionOnto hC]
      have he := hP₀ w
      change P₀ (A g v.val) = a (P₂ w) at he
      rw [hw₂,map_zero] at he
      exact he
    simp only [hh,Finset.sum_const_zero,smul_zero]
  refine ⟨P.toContinuousLinearMap,hPO,hPA,fun v ↦ ⟨?_,hPN v⟩⟩
  intro hv
  let e := Submodule.prodEquivOfIsCompl Q N hC
  let o := (e.symm v).1
  let n := (e.symm v).2
  have hs : o.val + n.val = v := e.apply_symm_apply v
  have he : P v.val = a o := by
    rw [← hs]
    change P (o.val.val + n.val.val) = a o
    rw [map_add]
    have h := hPO (a o)
    change P o.val.val = a o at h
    rw [h,hPN n.val n.property,add_zero]
  have hEq : a o = 0 := he.symm.trans hv
  have ho : o = 0 := a.injective (hEq.trans (map_zero a).symm)
  rw [ho,Submodule.coe_zero,zero_add] at hs
  exact hs ▸ n.property

end CannasHarness.Smooth.Ch24FiniteSlice
