import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.Topology.Order.DenselyOrdered

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology
namespace CannasHarness.Chapter28ActualSliceTensorFromRadialPairing

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- A genuine radial Hamiltonian identity with an invertible linear
rotation completely determines the slice tensor at its zero.
Only ordinary fixed-tangent evaluation continuity at zero is needed;
no differentiability or nondegeneracy of the candidate tensor, and
no supplied tensor identity at the zero itself. -/
theorem actualSliceTensor_zero_of_radialPairing
    (R : S≃ₗ[ℝ]S) (U : Set S) (hU:IsOpen U) (h0:(0:S)∈U)
    (B : S→LinearMap.BilinForm ℝ S) (Q : LinearMap.BilinForm ℝ S)
    (hCont : ∀u v:S,ContinuousAt (fun x:S↦B x u v) 0)
    (hPair : ∀x∈U,∀v:S,B x (R x) v=Q x v) :
    ∀u v:S,B 0 u v=Q (R.symm u) v := by
  intro u v
  let z : S := R.symm u
  let a : ℝ→S := fun t↦t•z
  let f : ℝ→ℝ := fun t↦B (a t) u v
  let g : ℝ→ℝ := fun _↦Q z v
  have ha : Continuous a := continuous_id.smul continuous_const
  have ha0 : a 0=0 := zero_smul _ _
  have hF' : ContinuousAt (fun w:S↦B w u v) (a 0) := ha0.symm ▸ hCont u v
  have hF : ContinuousAt f 0 := hF'.comp ha.continuousAt
  have hg : ContinuousAt g 0 := continuousAt_const
  have hN : ∀ᶠ t in 𝓝[>] (0:ℝ),a t∈U := by
    have hs : U∈𝓝 (a 0) := ha0.symm ▸ hU.mem_nhds h0
    exact ((ha.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds) hs
  have hEv : f=ᶠ[𝓝[>] (0:ℝ)]g := by
    filter_upwards [hN,self_mem_nhdsWithin] with t ht hpos
    have hRu : R (a t)=t•u := by
      change R (t•R.symm u)=_
      rw [map_smul,R.apply_symm_apply]
    have he : t*f t=t*g t := calc
      _=B (a t) (t•u) v := by simp [f,smul_eq_mul]
      _=B (a t) (R (a t)) v := by rw [hRu]
      _=Q (a t) v := hPair (a t) ht v
      _=_ := by simp [a,g,smul_eq_mul]
    exact mul_left_cancel₀ (ne_of_gt hpos) he
  have he := tendsto_nhds_unique_of_eventuallyEq (hF.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) hEv
  change B (a 0) u v=Q z v at he
  rwa [ha0] at he

/-- Matching exact rotations and quadratic momentum derivatives
force a match of the actual center slice tensors of two charts.
Their neighborhoods and form fields can differ. -/
theorem actualTwoSliceTensors_zero_of_same_radialPairing
    (R : S≃ₗ[ℝ]S) (U₀ U₁ : Set S) (hU₀:IsOpen U₀) (hU₁:IsOpen U₁)
    (h₀:(0:S)∈U₀) (h₁:(0:S)∈U₁)
    (B₀ B₁ : S→LinearMap.BilinForm ℝ S) (Q : LinearMap.BilinForm ℝ S)
    (hC₀ : ∀u v:S,ContinuousAt (fun x:S↦B₀ x u v) 0)
    (hC₁ : ∀u v:S,ContinuousAt (fun x:S↦B₁ x u v) 0)
    (hP₀ : ∀x∈U₀,∀v:S,B₀ x (R x) v=Q x v)
    (hP₁ : ∀x∈U₁,∀v:S,B₁ x (R x) v=Q x v) :
    B₀ 0=B₁ 0 := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  exact (actualSliceTensor_zero_of_radialPairing R U₀ hU₀ h₀ B₀ Q hC₀ hP₀ u v).trans
    (actualSliceTensor_zero_of_radialPairing R U₁ hU₁ h₁ B₁ Q hC₁ hP₁ u v).symm

end CannasHarness.Chapter28ActualSliceTensorFromRadialPairing

