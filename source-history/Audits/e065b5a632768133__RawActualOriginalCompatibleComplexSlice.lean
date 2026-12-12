import CannasHarness.Chapter28ActualOriginalSymplecticSliceCompatibleComplex
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalCompatibleComplexSlice
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualRealDiagonalInverseRoot
open CannasHarness.Chapter28ActualOriginalSymplecticSliceCompatibleComplex

/-- The true inverse spectral factor with repeated eigenvalue 4,
on a vector mixing the two distinct basis axes. -/
theorem raw_repeated_eigenvalue_inverse_root_on_diagonal_vector :
    let T : (Fin 2→ℝ)→ₗ[ℝ](Fin 2→ℝ) := (4:ℝ) • LinearMap.id
    let x : Fin 2→ℝ := fun i↦if i=0 then 1 else 2
    let K := actualRealDiagonalOperator (Pi.basisFun ℝ (Fin 2)) (fun _↦4) (fun a↦(Real.sqrt a)⁻¹)
    K x=(1/2:ℝ) • x ∧ K (K (T x))=x := by
  let b := Pi.basisFun ℝ (Fin 2)
  let T : (Fin 2→ℝ)→ₗ[ℝ](Fin 2→ℝ) := (4:ℝ) • LinearMap.id
  let K := actualRealDiagonalOperator b (fun _↦4) (fun a↦(Real.sqrt a)⁻¹)
  let x : Fin 2→ℝ := fun i↦if i=0 then 1 else 2
  have hT (v:Fin 2→ℝ) : T v=(4:ℝ) • v := rfl
  have hs : Real.sqrt 4=2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hK (v:Fin 2→ℝ) : K v=(1/2:ℝ) • v := by
    have he := actualRealDiagonalOperator_eigen b (fun _↦4) T (fun i↦hT (b i))
      (fun a↦(Real.sqrt a)⁻¹) v 4 (hT v)
    change K v=(Real.sqrt 4)⁻¹ • v at he
    rw [hs,inv_eq_one_div] at he
    exact he
  refine ⟨hK x,?_⟩
  change K (K (T x))=x
  rw [hK (K (T x)),hK (T x),hT,smul_smul,smul_smul]
  norm_num

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- Independent original input: after applying any element of the
literal original full stabilizer, the actual Ω evaluation on a
vector and its compatible rotation is unchanged and positive. -/
theorem raw_original_slice_compatible_pairing_invariant_and_positive
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) :
    ∃(W:Submodule ℝ E)(Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W))(Jc:W→ₗ[ℝ]W),
      Injective Q ∧
      (∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) ∧
      (∀x:W,Jc (Jc x)= -x) ∧
      ∀(h:ψ.stabilizer p)(x:W),x≠0 →
        Form.eval₂ Ω.form p (Q h x).val (Jc (Q h x)).val=Form.eval₂ Ω.form p x.val (Jc x).val ∧
        0<Form.eval₂ Ω.form p (Q h x).val (Jc (Q h x)).val := by
  obtain ⟨W,Q,Jc,_hUW,_hD,hQi,hQ,hQB,_hSm,_hC,hJQ,hJ,_hJB,_hJBS,hJBP⟩ :=
    exists_actualOriginalNativeCompatibleComplexSlice ψ p C χ hMark Ω μ hψ hμ hEff
  let B := actualNativeOrbitBilinear Ω.form p
  refine ⟨W,Q,Jc,hQi,hQ,hJ,?_⟩
  intro h x hx
  have he := hQB h x (Jc x)
  change B (Q h x).val (Q h (Jc x)).val=B x.val (Jc x).val at he
  have hp := hJBP x hx
  change 0<B x.val (Jc x).val at hp
  rw [←hJQ h x] at he
  unfold B at he hp
  rw [actualNativeOrbitBilinear_eval,actualNativeOrbitBilinear_eval] at he
  rw [actualNativeOrbitBilinear_eval] at hp
  exact ⟨he,he.symm ▸ hp⟩

#print axioms raw_repeated_eigenvalue_inverse_root_on_diagonal_vector
#print axioms raw_original_slice_compatible_pairing_invariant_and_positive
end CannasHarness.RawActualOriginalCompatibleComplexSlice
