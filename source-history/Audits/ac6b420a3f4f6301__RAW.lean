import CannasHarness.Chapter18ActualOriginalInvolutionRank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The author statement in arbitrary dimension and a signed, sharp
native phase-plane occurrence; no formal placeholder for field or derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open scoped ContDiff Manifold
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Ch18OriginalPoissonLeibniz
open CannasHarness.Ch18OriginalInvolutionRank

namespace RawOriginalInvolutionRank

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem raw_printed_involution_span_and_cardinality [Nonempty M] (r : ℕ)
    (W : (p : M) → TangentSpace IE p [⋀^Fin 2]→L[ℝ] ℝ)
    (hW : ∀ (p : M) (u : TangentSpace IE p), (∀ v : TangentSpace IE p, W p ![u,v] = 0) → u = 0)
    (f : Fin r → M → ℝ) (_hf : ∀ i, ContMDiff IE IR ∞ (f i))
    (hCommute : ∀ (i j : Fin r) (p : M), W p ![nativeHamiltonVector W hW (f i) p,
      nativeHamiltonVector W hW (f j) p] = 0)
    (U : Set M) (ho : IsOpen U) (hd : Dense U)
    (hInd : ∀ p ∈ U, LinearIndependent ℝ fun i =>
      (show E →L[ℝ] ℝ from mfderiv IE IR (f i) p).toLinearMap) :
    (∀ (p : M) (u v : TangentSpace IE p),
      u ∈ Submodule.span ℝ (Set.range fun i => (nativeHamiltonVector W hW (f i) p : E)) →
      v ∈ Submodule.span ℝ (Set.range fun i => (nativeHamiltonVector W hW (f i) p : E)) →
      W p ![u,v] = 0) ∧ r ≤ Module.finrank ℝ E / 2 := by
  refine ⟨?_,?_⟩
  · intro p u v hu hv
    exact actual_original_involution_span_isotropic W hW f p (fun i j => hCommute i j p) u v hu hv
  · simpa using actual_original_involution_card_le_half W hW f hCommute ho hd hInd

abbrev Phase := ℝ × ℝ
local notation "IP" => 𝓘(ℝ,Phase)

private def areaTensor : Phase [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1
  map_update_add' v i x y := by
    fin_cases i <;> simp [Function.update_of_ne] <;> ring
  map_update_smul' v i c x := by
    fin_cases i <;> simp [Function.update_of_ne] <;> ring
  map_eq_zero_of_eq' v i j hij hne := by
    fin_cases i <;> fin_cases j <;> simp_all <;> ring
  cont := by fun_prop

private def areaForm (_ : Phase) : Phase [⋀^Fin 2]→L[ℝ] ℝ := areaTensor

private theorem areaValue (p : Phase) (x y : Phase) :
    twoFormValue (E := Phase) areaForm p x y = x.1*y.2-x.2*y.1 := by
  rfl

private theorem nondegenerateArea : NativeNondegenerate (E := Phase) areaForm := by
  intro p x hx
  let u : Phase := x
  have h₁ := hx (show Phase from (0,1))
  have h₂ := hx (show Phase from (1,0))
  rw [areaValue] at h₁ h₂
  change u = (0,0)
  apply Prod.ext
  · simpa using h₁
  · exact neg_eq_zero.mp (by simpa using h₂)

private def momentum (p : Phase) : ℝ := p.2
private def exampleFamily (_ : Fin 1) := momentum

/-- The independent one-function family p on the actual dq∧dp plane
attains the bound; its real Hamiltonian tangent is the horizontal line. -/
theorem raw_phase_plane_bound_is_sharp (z : Phase) :
    (nativeHamiltonVector (E := Phase) areaForm nondegenerateArea momentum z =
      (show Phase from (1,0))) ∧
    (∀ i j, nativePoisson (E := Phase) areaForm nondegenerateArea
      (exampleFamily i) (exampleFamily j) z = 0) ∧
    (2 * Module.finrank ℝ (involutionSpan (E := Phase) areaForm nondegenerateArea exampleFamily z)
      = Module.finrank ℝ Phase) := by
  have hP : HasFDerivAt momentum (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hx : nativeHamiltonVector (E := Phase) areaForm nondegenerateArea momentum z =
      (show Phase from (1,0)) := by
    apply nativeHamiltonVector_unique _ nondegenerateArea
    intro v
    rw [areaValue,mfderiv_eq_fderiv,hP.fderiv]
    simp
    rfl
  have hInvol : ∀ i j, nativePoisson (E := Phase) areaForm nondegenerateArea
      (exampleFamily i) (exampleFamily j) z = 0 := by
    intro i j
    unfold nativePoisson exampleFamily
    rw [hx,areaValue]
    norm_num
  have hind : LinearIndependent ℝ fun i =>
      (show Phase →L[ℝ] ℝ from mfderiv IP IR (exampleFamily i) z).toLinearMap := by
    rw [linearIndependent_unique_iff]
    change ((show Phase →L[ℝ] ℝ from mfderiv IP IR momentum z).toLinearMap) ≠ 0
    rw [mfderiv_eq_fderiv,hP.fderiv]
    intro h
    have hz := DFunLike.congr_fun h (0,1)
    change (1 : ℝ) = 0 at hz
    exact one_ne_zero hz
  have hr := actual_original_involution_span_card_rank areaForm nondegenerateArea exampleFamily z hind
  refine ⟨hx,hInvol,?_⟩
  rw [hr]
  norm_num [Phase,Module.finrank_prod]

#print axioms raw_printed_involution_span_and_cardinality
#print axioms raw_phase_plane_bound_is_sharp
end RawOriginalInvolutionRank
