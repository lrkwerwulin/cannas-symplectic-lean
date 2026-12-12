import CannasHarness.Chapter27ActualEffectiveTorusFullRank
import CannasHarness.Chapter27OriginalHessianRepresentationInvariant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27OriginalInvariantHessian Ch27NativeMomentRegularity Ch27ActualIntegerLine
open CannasHarness.Chapter29StandardCircleProductManifold

section Linear
variable {D E Y : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Exact dimension bound from real rank-nullity, without pretending
that the orbit directions span all of the actual derivative kernel. -/
theorem actual_injective_orbit_into_surjective_kernel_dimension
    (A : D →L[ℝ] E) (B : E →L[ℝ] Y)
    (hA : Injective A) (hB : Surjective B) (hAB : B.comp A=0) :
    Module.finrank ℝ D+Module.finrank ℝ Y ≤ Module.finrank ℝ E := by
  have hSub : LinearMap.range A.toLinearMap ≤ LinearMap.ker B.toLinearMap := by
    rintro _ ⟨q,rfl⟩
    exact congrArg (fun L : D →L[ℝ] Y => L q) hAB
  have hRA : Module.finrank ℝ (LinearMap.range A.toLinearMap)=Module.finrank ℝ D :=
    (LinearEquiv.ofInjective A.toLinearMap hA).finrank_eq.symm
  have hRB : Module.finrank ℝ (LinearMap.range B.toLinearMap)=Module.finrank ℝ Y := by
    rw [LinearMap.range_eq_top.mpr hB,finrank_top]
  have hAineq := Submodule.finrank_mono hSub
  rw [hRA] at hAineq
  have hRsum := B.toLinearMap.finrank_range_add_finrank_ker
  rw [hRB] at hRsum
  omega
end Linear

section Native
variable {I M : Type*} [Fintype I] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The true derivative of the original torus orbit map lands in the
true original moment differential kernel. This is actual
differentiation of original moment invariance, not a supplied orbit
manifold, isotropic tangent, or rank assumption. -/
theorem actual_original_orbit_derivative_moment_kernel :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ p : M,
      let A : CircleProductModel I →L[ℝ] E :=
        mfderiv 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,E) (fun g => ψ.action g p) 1
      let B : E →L[ℝ] (CircleProductModel I →L[ℝ] ℝ) :=
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) μ p
      B.comp A=0 := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ p A B
  let D := CircleProductModel I
  let O : (I → Circle) → M := fun g => ψ.action g p
  have hO : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ O :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hO1 : O 1=p := ψ.one p
  have hEq : μ ∘ O = fun _ => μ p := by
    funext g
    exact ContinuousLinearMap.ext (fun X => original_component_invariant ψ w μ hμ g p X)
  have hD₁ := mfderiv_comp (1 : I → Circle) (hμ.smooth.mdifferentiableAt (by simp))
    (hO.mdifferentiableAt (by simp))
  have hB₁ : (show E →L[ℝ] (D →L[ℝ] ℝ) from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ (O 1))=B :=
    congrArg (fun q : M => (show E →L[ℝ] (D →L[ℝ] ℝ) from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ q)) hO1
  have hD : (show D →L[ℝ] (D →L[ℝ] ℝ) from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ) (μ ∘ O) 1)=B.comp A :=
    hD₁.trans (congrArg (fun H : E →L[ℝ] (D →L[ℝ] ℝ) => H.comp A) hB₁)
  have h0 := (congrArg (fun f : (I → Circle) → (D →L[ℝ] ℝ) =>
    (show D →L[ℝ] (D →L[ℝ] ℝ) from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ) f 1)) hEq).trans
      (mfderiv_const (c := μ p))
  exact hD.symm.trans h0

/-- Actual original fundamental tangent directions are isotropic,
calibrated by the true native moment derivative and contraction law. -/
theorem actual_original_native_orbit_tangent_isotropic :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (p : M) (X Y : CircleProductModel I),
      Form.eval₂ w.form p (ψ.fundamental X p) (ψ.fundamental Y p)=0 := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ p X Y
  let D := CircleProductModel I
  have hA := actual_original_orbit_derivative_moment_kernel ψ w μ hμ p
  have hK : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p) (ψ.fundamental Y p)=0 :=
    congrArg (fun L : D →L[ℝ] (D →L[ℝ] ℝ) => L Y) hA
  rw [← hμ.hamiltonian X p (ψ.fundamental Y p),
    actual_native_moment_component_derivative μ hμ.smooth X p]
  exact congrArg (fun L : D →L[ℝ] ℝ => L X) hK

end Native

section ConnectedRepair
variable {I M : Type*} [Fintype I] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ConnectedSpace M]

/-- CONNECTED repair of printed 27.3. Genuine effectivity gives a true
full-rank source point and injective native infinitesimal orbit
derivative there. Original invariance puts its image in the true
kernel. Exact rank-nullity proves the claimed inequality. The missing
connectedness in the printed statement is NOT silently discharged. -/
theorem actual_connected_effective_torus_dimension_bound :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ g : I → Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      2*Module.finrank ℝ (CircleProductModel I) ≤ Module.finrank ℝ E := by
  classical
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ hEff
  let D := CircleProductModel I
  obtain ⟨p,hR⟩ := actual_effective_native_torus_has_full_rank_source ψ w μ hμ hEff
  let A : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g => ψ.action g p) 1
  let B : E →L[ℝ] (D →L[ℝ] ℝ) := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p
  have hA : Injective A := by
    intro u v huv
    by_contra huv'
    apply ((actual_native_moment_surjective_iff_no_infinitesimal_stabilizer ψ w μ hμ p).mp hR)
      (u-v) (sub_ne_zero.mpr huv')
    change A (u-v)=0
    rw [map_sub,huv,sub_self]
  have hK : B.comp A=0 := actual_original_orbit_derivative_moment_kernel ψ w μ hμ p
  have hDim : Module.finrank ℝ D=Fintype.card I := by simp [D,CircleProductModel,Module.finrank_pi_fintype]
  have hDualDim : Module.finrank ℝ (D →L[ℝ] ℝ)=Fintype.card I :=
    (nativeCircleDualCoordinates (I := I)).toLinearEquiv.finrank_eq.trans (by simp)
  have hd := actual_injective_orbit_into_surjective_kernel_dimension A B hA hR hK
  have hSame : Module.finrank ℝ (D →L[ℝ] ℝ)=Module.finrank ℝ D := hDualDim.trans hDim.symm
  change 2*Module.finrank ℝ D ≤ Module.finrank ℝ E
  calc
    2*Module.finrank ℝ D = Module.finrank ℝ D+Module.finrank ℝ (D →L[ℝ] ℝ) :=
      (two_mul _).trans (congrArg (fun n => Module.finrank ℝ D+n) hSame.symm)
    _ ≤ _ := hd

end ConnectedRepair

#print axioms actual_injective_orbit_into_surjective_kernel_dimension
#print axioms actual_original_orbit_derivative_moment_kernel
#print axioms actual_original_native_orbit_tangent_isotropic
#print axioms actual_connected_effective_torus_dimension_bound
end CannasHarness.Smooth.Ch27HigherRank
