import CannasHarness.Chapter30ActualOpenSmoothPartialInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! An injective native derivative is enough for local
injectivity. Take a true continuous linear left inverse in
the target chart, then apply the native inverse function theorem
to that projected local map (not to the possibly non-square map). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualRegularStabilizerFinite
open Ch30NativeOpenInverse

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

theorem exists_actual_native_locally_injective_of_injective_jet (f : M→N) (p : M)
    (hf : ContMDiff IE IF ∞ f) (hJ : Injective (mfderiv IE IF f p : E→L[ℝ]F)) :
    ∃ U : Opens M,p∈U ∧ InjOn f (U:Set M) := by
  let J : E→L[ℝ]F := mfderiv IE IF f p
  obtain ⟨t,ht⟩ := J.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hJ)
  let ℓ := t.toContinuousLinearMap
  have hℓ : ℓ.comp J=ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.congr_fun ht x
  let q := f p
  let b : N→F := extChartAt IF q
  let U := f ⁻¹' (chartAt F q).source
  let g := ℓ∘b∘f
  have hU : IsOpen U := (chartAt F q).open_source.preimage hf.continuous
  have hpU : p∈U := mem_chart_source F q
  have hb : ContMDiffOn IF IF ∞ b (chartAt F q).source := contMDiffOn_extChartAt
  have hbf : ContMDiffOn IE IF ∞ (b∘f) U := hb.comp hf.contMDiffOn (fun _ hx=>hx)
  have hgs : ContMDiffOn IE IE ∞ g U := ℓ.contDiff.contMDiff.comp_contMDiffOn hbf
  have hbd : HasMFDerivAt IF IF b q (ContinuousLinearMap.id ℝ F) :=
    (((contMDiffAt_extChartAt (I:=IF) (n:=∞) (x:=q)).mdifferentiableAt (by simp)).hasMFDerivAt
      ).congr_mfderiv mfderiv_extChartAt_self
  have hfd : HasMFDerivAt IE IF f p J := (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have htd : HasMFDerivAt IF IE ℓ (b q) ℓ := ℓ.hasFDerivAt.hasMFDerivAt
  have hd := htd.comp p (hbd.comp p hfd)
  change HasMFDerivAt IE IE g p (ℓ.comp ((ContinuousLinearMap.id ℝ F).comp J)) at hd
  rw [ContinuousLinearMap.id_comp,hℓ] at hd
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨C,hC,_,hEq⟩ := exists_actual_native_open_partial_inverse
    g hU hpU hgs (ContinuousLinearEquiv.refl ℝ E) hd
  refine ⟨⟨C.source,C.open_source⟩,hC,fun x hx y hy hxy=>C.toPartialEquiv.injOn hx hy ?_⟩
  rw [hEq hx,hEq hy]
  exact congrArg (fun z : N=>ℓ (b z)) hxy

#print axioms exists_actual_native_locally_injective_of_injective_jet
end CannasHarness.Smooth.Ch30ActualRegularStabilizerFinite
