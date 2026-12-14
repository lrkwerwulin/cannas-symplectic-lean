import CannasHarness.Chapter17ActualKahlerGeneralIntrinsicForm
import CannasHarness.Chapter14ActualComplexAltRealLiftRestriction
import CannasHarness.Chapter14ActualNativeDolbeaultKernelImage

/-! The same intrinsic Kähler form is smooth in the actual
complexified coefficient codec and belongs to the true (1,1)
grade. Type membership is obtained from its actual J-invariance. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1590000
noncomputable section

open ChartedSpace Module Set
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter17ActualKahlerGlobal
open Ch17ActualKahlerProduct Ch17ActualKahlerChart Chapter14ActualComplexification

section Grade
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "V" => E

private theorem cx_kahler_grade_one_of_actual_J_invariance
    (J : V →L[ℝ] V) (hJ : ∀ v, J (J v) = -v)
    (w : ActualAlt (Fin 2) (Cx V)) (hw : cxAltRealPull J.toLinearMap w = w) :
    w ∈ cxNativeExactGrade V J (1 : Fin 3) := by
  let A := cxExtend V J.toLinearMap
  apply (cx_native_exact_grade_iff_kernel_tuple_support V J hJ (1 : Fin 3) w).mpr
  intro u s hp hn hs
  change s.card ≠ 1 at hs
  have heval : w (fun i => A (u i)) = w u :=
    congrArg (fun f : ActualAlt (Fin 2) (Cx V) => f u) hw
  have hcase (μ : ℂ) (hμ : μ * μ = -1)
      (h : ∀ i : Fin 2, A (u i) = μ • u i) : w u = 0 := by
    have hu : (fun i => A (u i)) = fun i => μ • u i := funext h
    rw [hu, w.map_smul_univ (fun _ => μ) u, Fin.prod_univ_two, hμ, neg_one_smul] at heval
    have h0 : (2 : ℂ) * w u = 0 := by
      rw [two_mul]
      exact (congrArg (fun c : ℂ => c + w u) heval.symm).trans (neg_add_cancel _)
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hb : s.card ≤ 2 := by
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ s)
  rcases (show s.card = 0 ∨ s.card = 2 by omega) with h₀ | h₂
  · have he : s = ∅ := Finset.card_eq_zero.mp h₀
    apply hcase (-Complex.I) cx_neg_I_mul_neg_I
    intro i
    exact (cx_type_mem_iff A (-Complex.I) (u i)).mp (hn i (by simp [he]))
  · have he : s = Finset.univ := s.card_eq_iff_eq_univ.mp (by simpa only [Fintype.card_fin] using h₂)
    apply hcase Complex.I Complex.I_mul_I
    intro i
    exact (cx_type_mem_iff A Complex.I (u i)).mp (hp i (by simp [he]))

end Grade

section SmoothType
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "V" => E
local notation "IR" => 𝓘(ℝ,V)
variable [IsManifold 𝓘(ℂ,E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem cx_kahler_general_J_invariant (K : NativeKahlerTensor V M) (x : M) :
    cxAltRealPull (cxInducedComplexAtlasJ V M x).toLinearMap (cxKahlerGeneralIntrinsic K x) =
      cxKahlerGeneralIntrinsic K x := by
  let J := cxInducedComplexAtlasJ V M x
  let w := cxKahlerGeneralIntrinsic K x
  refine actualAltTwo_ext_of_realLifts
    (f := cxAltRealPull J.toLinearMap w) (g := w) ?_
  intro p q
  let u := altTwoArgs p q
  have hu : (fun i => realLift (TangentSpace IR x) (u i)) =
      altTwoArgs (realLift (TangentSpace IR x) p) (realLift (TangentSpace IR x) q) := by
    funext i
    fin_cases i <;> rfl
  change cxAltRealPull J.toLinearMap w
    (altTwoArgs (realLift (TangentSpace IR x) p) (realLift (TangentSpace IR x) q)) =
    w (altTwoArgs (realLift (TangentSpace IR x) p) (realLift (TangentSpace IR x) q))
  rw [← hu]
  have hJ (r : TangentSpace IR x) : cxInducedComplexAtlasJ V M x r = tangentJ x r :=
    cx_kahler_general_atlas_J_same K x r
  have H := cx_alt_real_pull_tmul J.toLinearMap w (fun _ => 1) u
  change cxAltRealPull J.toLinearMap w (fun i => realLift (TangentSpace IR x) (u i)) =
    w (fun i => realLift (TangentSpace IR x) (J (u i))) at H
  change cxAltRealPull J.toLinearMap w (fun i => realLift (TangentSpace IR x) (u i)) =
    w (fun i => realLift (TangentSpace IR x) (u i))
  rw [H]
  have h := cx_kahler_general_intrinsic_on_real K x (fun i => J (u i))
  rw [h, cx_kahler_general_intrinsic_on_real K x u]
  change (K.omega x (J (u 0)) (J (u 1)) : ℂ) = (K.omega x (u 0) (u 1) : ℂ)
  exact congrArg Complex.ofReal (by
    change K.omega x (cxInducedComplexAtlasJ V M x (u 0))
        (cxInducedComplexAtlasJ V M x (u 1)) = _
    rw [hJ,hJ]
    exact K.J_invariant x (u 0) (u 1))

theorem cx_kahler_general_grade_eleven (K : NativeKahlerTensor V M) (x : M) :
    cxKahlerGeneralIntrinsic K x ∈
      cxNativeExactGrade V (cxInducedComplexAtlasJ V M x) (1 : Fin 3) :=
  cx_kahler_grade_one_of_actual_J_invariance (E := E) (cxInducedComplexAtlasJ V M x)
    (cx_induced_complex_atlas_J_square V M x) (cxKahlerGeneralIntrinsic K x)
    (cx_kahler_general_J_invariant K x)

omit [CompleteSpace E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem cx_kahler_general_smooth (K : NativeKahlerTensor V M) :
    cxNativeAtlasCoeffRegular V M ∞ (cxKahlerGeneralIntrinsic K) := by
  let B := Basis.ofVectorSpace ℝ V
  apply (cx_native_atlas_coeff_regular_iff V M ∞ (B.baseChange ℂ) _).mpr
  intro a
  apply contDiffOn_pi.mpr
  intro t
  let L := Complex.ofRealCLM.comp (nativeChartBilinearReadout (B (t 0)) (B (t 1)))
  refine (L.contDiff.comp_contDiffOn (K.smooth a)).congr (fun z hz => ?_)
  change cxActualAltCoeff (B.baseChange ℂ)
      (cxActualAtlasFormInChart V M a (cxKahlerGeneralIntrinsic K) z) t =
    (nativeChartPairing K.omega a z (B (t 0)) (B (t 1)) : ℂ)
  simpa only [cx_actual_alt_coeff_apply, Basis.baseChange_apply, cx_real_lift_apply] using
    cx_kahler_general_intrinsic_chart_on_real K a z hz (fun i => B (t i))

omit [CompleteSpace E] [IsManifold 𝓘(ℂ,E) ∞ M] in
def cxKahlerGeneralSmooth (K : NativeKahlerTensor V M) : cxNativeCoeffSections V M ∞ 2 :=
  ⟨cxKahlerGeneralIntrinsic K, cx_kahler_general_smooth K⟩

def cxKahlerGeneralEleven (K : NativeKahlerTensor V M) :
    cxActualNativeSmoothBidegree V M 1 1 :=
  ⟨cxKahlerGeneralIntrinsic K,
    ⟨cx_kahler_general_smooth K, cx_kahler_general_grade_eleven K⟩⟩

end SmoothType

#print axioms cx_kahler_general_J_invariant
#print axioms cx_kahler_general_grade_eleven
#print axioms cx_kahler_general_smooth
#print axioms cxKahlerGeneralSmooth
#print axioms cxKahlerGeneralEleven

end CannasHarness.Chapter17ActualKahlerGlobal
