import CannasHarness.CodexAIGCChapter27NativeRangeNormal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Cannas §27.1 / Homework 21. The critical tangent space in the
actual chart is symplectic; use the genuine lowering and generator. -/
set_option autoImplicit false
noncomputable section
open Set ChartedSpace Function
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27NativeCriticalTangentSymplectic

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartFundamental Ch27MomentComponentChartHessian Ch27MomentComponentGeneratorSkewAdjoint
open Ch27NativeRangeNormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def loweringBilinear (Ω : E →L[ℝ] E →L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun u := (Ω u).toLinearMap
  map_add' x y := by ext z; simp
  map_smul' a x := by ext z; simp

/-- A skew endomorphism with a complementary kernel and range preserves
nondegeneracy on its kernel. The output includes both orientations. -/
theorem restricted_lowering_injective (Ω : E →L[ℝ] E →L[ℝ] ℝ)
    (D : E →L[ℝ] E) (hΩ : Injective Ω)
    (hD : ∀ u v : E, Ω (D u) v + Ω u (D v) = 0)
    (hKR : IsCompl D.ker D.toLinearMap.range) :
    let K := D.ker
    let B := (loweringBilinear Ω).compl₁₂ K.subtype K.subtype
    Injective B ∧ Injective B.flip := by
  let K := D.ker
  let B := (loweringBilinear Ω).compl₁₂ K.subtype K.subtype
  have hleft : Injective B := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm ?_ bot_le
    intro u hu
    change u = 0
    have hz : B u = 0 := hu
    apply Subtype.ext
    change (u.val : E) = 0
    apply hΩ
    ext v
    have hv : v ∈ D.ker ⊔ D.toLinearMap.range := by rw [hKR.sup_eq_top]; trivial
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hv
    obtain ⟨t,ht⟩ := hy
    change D t = y at ht
    have hux : Ω u.val x = 0 := by
      exact DFunLike.congr_fun hz ⟨x,hx⟩
    have huz : D u.val = 0 := u.property
    have huy := hD u.val t
    rw [huz,Ω.map_zero,zero_apply,zero_add,ht] at huy
    rw [Ω.map_zero,zero_apply]
    rw [← hxy, (Ω u.val).map_add, hux, huy, zero_add]
  have hsur : Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := K)).symm).mp hleft
  exact ⟨hleft, B.flip_injective_iff₁.mpr hsur⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The actual tangent kernel of a critical component is nondegenerate
for the actual preferred-chart symplectic form, including in the
orientation used to test independent Hamiltonian differentials. -/
theorem actualMomentCriticalTangent_nondegenerate (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let x := (chartAt E p) p
      let D := fderiv ℝ (fundamentalInChart ψ X p) x
      let K := D.ker
      let B := (loweringBilinear (chartSymplecticLower w p x)).compl₁₂ K.subtype K.subtype
      Injective B ∧ Injective B.flip := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p hp
  let x := (chartAt E p) p
  let D := fderiv ℝ (fundamentalInChart ψ X p) x
  let Ω := chartSymplecticLower w p x
  obtain ⟨A, _, hpos, _, hskew, hinv, homega⟩ := actualMomentCriticalGenerator_skew n ψ w μ hm hψ X p hp
  have hΩ : Injective Ω := by
    obtain ⟨e,he⟩ := hinv
    have he' : (e : E →L[ℝ] E →L[ℝ] ℝ) = Ω := he
    rw [← he']
    exact e.injective
  exact restricted_lowering_injective Ω D hΩ homega (generator_ker_isCompl_range A D hpos hskew)

end CannasHarness.Smooth.Ch27NativeCriticalTangentSymplectic
