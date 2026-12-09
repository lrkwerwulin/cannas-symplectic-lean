import CannasHarness.NativeCriticalTangentSymplectic
import CannasHarness.CodexAIGCChapter27CriticalLevelTransversality
import CannasHarness.CodexAIGCChapter27MomentComponentFixedCurveVelocity

/-! Actual commuting Hamiltonian orbit velocities are tangent to the
critical kernel. Thus ambient partial rank stays full on that kernel. -/
set_option autoImplicit false
noncomputable section
open Set ChartedSpace Function
open scoped Manifold ContDiff Topology BigOperators

namespace CannasHarness.Smooth.Ch27NativeCriticalPartialRank

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentCriticalLocus Ch27MomentComponentChartFundamental
open Ch27MomentComponentChartHessian Ch27MomentComponentFixedCurveVelocity
open Ch27MomentComponentTangentRepresentation
open Ch27NativeCriticalTangentSymplectic
open CannasHarness.Chapter27CriticalLevelTransversality

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem competing_generator_in_critical_kernel (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (X Y : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let x := (chartAt E p) p
      fundamentalInChart ψ Y p x ∈ (fderiv ℝ (fundamentalInChart ψ X p) x).ker := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X Y p hp
  let c := chartAt E p
  let x := c p
  let O : PeriodOneGroup n → M := fun g ↦ ψ.action g p
  let γ : ℝ → M := fun t ↦ ψ.action (periodOneTorusOneParameter Y t) p
  have h0 : γ 0 = p := by
    change ψ.action (periodOneTorusOneParameter Y 0) p = p
    rw [periodOneTorusOneParameter_zero, ψ.one]
  have hO : ContMDiff 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) ∞ O :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  let d : ℝ →L[ℝ] E := (mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) O 1).comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Y)
  have hd : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ 0 d := by
    have h := HasMFDerivAt.comp (0 : ℝ) (hO.mdifferentiableAt (by simp)).hasMFDerivAt
      (torusOneParameter_hasMFDerivAt Y 0)
    rw [periodOneTorusOneParameter_zero] at h
    exact h
  have hfix : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ g : torusGeneratedClosedSubgroup X,
      ψ.action (g : PeriodOneGroup n) (γ t) = γ t := by
    apply Filter.Eventually.of_forall
    intro t g
    have hg : (g : PeriodOneGroup n) ∈ closure (range (periodOneTorusOneParameter X)) := by
      rw [← torusGeneratedClosedSubgroup_coe]
      exact g.property
    have hgp := (torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm X p).mp hp g hg
    change ψ.action (g : PeriodOneGroup n) (ψ.action (periodOneTorusOneParameter Y t) p) =
      ψ.action (periodOneTorusOneParameter Y t) p
    rw [← ψ.mul, mul_comm, ψ.mul, hgp]
  have hvel := fixedCurve_chartVelocity_mem_momentHessian_ker n ψ w μ hm X p hp γ 0 d h0 hd hfix
  have hzero : ψ.fundamental X p = 0 :=
    (torus_fundamental_zero_iff_fixed_oneParameter_closure n ψ X p).mpr
      ((torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm X p).mp hp)
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p) (d 1) ∈
    (fderiv ℝ (fderiv ℝ (componentInChart μ X p)) x).ker at hvel
  rw [componentInChart_hessian_ker_eq_linearized_fundamental_ker ψ w μ hm X p hzero] at hvel
  have hd1 : d 1 = ψ.fundamental Y p := by
    change (mfderiv 𝓘(ℝ,TorusVector n) 𝓘(ℝ,E) O 1) ((1 : ℝ) • Y) = _
    rw [one_smul]
    rfl
  change fundamentalInChart ψ Y p x ∈ (fderiv ℝ (fundamentalInChart ψ X p) x).ker
  have heq : fundamentalInChart ψ Y p x = (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p) (ψ.fundamental Y p) := by
    change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (c.symm x)) (ψ.fundamental Y (c.symm x)) = _
    rw [c.left_inv (mem_chart_source E p)]
  rw [heq, ← hd1]
  exact hvel

omit [FiniteDimensional ℝ E] in
theorem independent_of_surjective_pairing {I : Type*} [Fintype I]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u : I → E)
    (h : Surjective (fun v : E ↦ fun i : I ↦ B (u i) v)) :
    LinearIndependent ℝ u := by
  classical
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm ?_ bot_le
  intro a ha
  change a = 0
  have ha0 : Fintype.linearCombination ℝ u a = 0 := ha
  ext i
  let g : I → ℝ := Pi.single i (1 : ℝ)
  obtain ⟨v,hv⟩ := h g
  have hc := congrArg (fun z : E ↦ B z v) ha0
  change B (Fintype.linearCombination ℝ u a) v = B 0 v at hc
  simp only [Fintype.linearCombination_apply,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,map_zero,LinearMap.zero_apply] at hc
  have hv' (j : I) : B (u j) v = g j := congrArg (fun f : I → ℝ ↦ f j) hv
  simp only [hv'] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa [g] using hc
  · intro j _ hj
    simp [g, Pi.single_eq_of_ne hj]
  · simp

theorem actual_partial_differentials_surjective_on_critical_kernel {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (Y : I → TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let x := (chartAt E p) p
      let K := (fderiv ℝ (fundamentalInChart ψ X p) x).ker
      let D : E →ₗ[ℝ] (I → ℝ) := LinearMap.pi
        (fun i ↦ (fderiv ℝ (componentInChart μ (Y i) p) x).toLinearMap)
      Surjective D → Surjective (D.comp K.subtype) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y p hp
  let x := (chartAt E p) p
  let K := (fderiv ℝ (fundamentalInChart ψ X p) x).ker
  let D : E →ₗ[ℝ] (I → ℝ) := LinearMap.pi
    (fun i ↦ (fderiv ℝ (componentInChart μ (Y i) p) x).toLinearMap)
  let B := loweringBilinear (chartSymplecticLower w p x)
  let u (i : I) := fundamentalInChart ψ (Y i) p x
  change Surjective D → Surjective (D.comp K.subtype)
  intro hD
  have hpair (v : E) (i : I) : D v i = B (u i) v := by
    have hx : x ∈ (chartAt E p).target := (chartAt E p).map_source (mem_chart_source E p)
    exact (componentInChart_fderiv_eq_contraction ψ w μ hm (Y i) p x hx v).trans
      (chartSymplecticLower_apply w p x (u i) v).symm
  have hsu : Surjective (fun v : E ↦ fun i : I ↦ B (u i) v) := by
    intro a
    obtain ⟨v,hv⟩ := hD a
    exact ⟨v,funext fun i ↦ (hpair v i).symm.trans (congrFun hv i)⟩
  have hind := independent_of_surjective_pairing B u hsu
  have hK (i : I) : u i ∈ K := competing_generator_in_critical_kernel n ψ w μ hm X (Y i) p hp
  have hB : Injective ((B.compl₁₂ K.subtype K.subtype).flip) :=
    (actualMomentCriticalTangent_nondegenerate n ψ w μ hm hψ X p hp).2
  exact restricted_differentials_surjective K B hB u hind hK D 1 one_ne_zero
    (fun v i ↦ (hpair v i).trans (one_mul _).symm)

end CannasHarness.Smooth.Ch27NativeCriticalPartialRank
