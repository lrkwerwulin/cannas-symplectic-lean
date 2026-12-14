import CannasHarness.Chapter17ActualComplexSubmanifoldKahler

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function
open scoped Manifold ContDiff
open CannasHarness.Ch17ActualKahlerProduct
open CannasHarness.Ch17ActualAnalyticPullback

namespace CannasHarness.Raw.Ch17ActualComplexSubmanifoldKahler

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] {S : Set M} [ChartedSpace F S]

local notation "FR" => 𝓘(ℝ,F)
local notation "ER" => 𝓘(ℝ,E)
local notation "FC" => 𝓘(ℂ,F)
local notation "EC" => 𝓘(ℂ,E)

theorem literal_subtype_inclusion_real_smooth
    (hι : ContMDiff FC EC ω (Subtype.val : S → M)) :
    ContMDiff FR ER ∞ (Subtype.val : S → M) :=
  analyticMap_native_real_smooth hι

theorem literal_subtype_inclusion_real_derivative (hι : ContMDiff FC EC ω (Subtype.val : S → M))
    (p : S) (u : F) :
    (mfderiv FR ER (Subtype.val : S → M) p : F →L[ℝ] E) u =
      (mfderiv FC EC (Subtype.val : S → M) p : F →L[ℂ] E) u :=
  analyticMap_native_mfderiv_real_exact hι p u

theorem literal_subtype_actual_inclusion_commutes_with_J
    (hι : ContMDiff FC EC ω (Subtype.val : S → M)) (p : S) (u : TangentSpace FR p) :
    let D : F →L[ℝ] E := mfderiv FR ER (Subtype.val : S → M) p
    D (tangentJ p u) = tangentJ p.val (D u) :=
  analyticMap_mfderiv_actual_J hι p u

variable [CompleteSpace F] [IsManifold 𝓘(ℂ,F) ω S]

theorem literal_subtype_form_closed_positive_and_nondegenerate
    (K : NativeKahlerTensor E M) (hι : ContMDiff FC EC ω (Subtype.val : S → M))
    (hinj : ∀ p : S, Injective (mfderiv FC EC (Subtype.val : S → M) p : F →L[ℂ] E)) :
    let A := originalComplexSubmanifoldKahler K hι hinj
    IsManifold FC ω S ∧
      (∀ a z, z ∈ (chartAt F a).target →
        ∀ u v w, chartCyclicExterior (nativeChartPairing A.omega a) z u v w = 0) ∧
      (∀ p (u : TangentSpace FR p), u ≠ 0 → 0 < A.omega p u (tangentJ p u)) ∧
      ∀ p (u : TangentSpace FR p), (∀ v, A.omega p u v = 0) → u = 0 := by
  let A := originalComplexSubmanifoldKahler K hι hinj
  exact ⟨A.complexAtlas,A.closed,A.positive,A.nondegenerate⟩

theorem literal_subtype_form_is_actual_pullback
    (K : NativeKahlerTensor E M) (hι : ContMDiff FC EC ω (Subtype.val : S → M))
    (hinj : ∀ p : S, Injective (mfderiv FC EC (Subtype.val : S → M) p : F →L[ℂ] E))
    (p : S) (u v : TangentSpace FR p) :
    let D : F →L[ℝ] E := mfderiv FR ER (Subtype.val : S → M) p
    (originalComplexSubmanifoldKahler K hι hinj).omega p u v =
      K.omega p.val (D u) (D v) :=
  nativeKahlerAnalyticPullback_omega K Subtype.val hι hinj p u v

theorem literal_subtype_hermitian_pullback_and_smooth_gram
    (K : NativeKahlerTensor E M) (hι : ContMDiff FC EC ω (Subtype.val : S → M))
    (hinj : ∀ p : S, Injective (mfderiv FC EC (Subtype.val : S → M) p : F →L[ℂ] E))
    (p : S) (u v : TangentSpace FR p) :
    let D : F →L[ℝ] E := mfderiv FR ER (Subtype.val : S → M) p
    let A := originalComplexSubmanifoldKahler K hι hinj
    A.hermitian p u v = K.hermitian p.val (D u) (D v) ∧
      ∀ a, ContDiffOn ℝ ∞ (nativeChartPairing A.gram a) (chartAt F a).target := by
  let A := originalComplexSubmanifoldKahler K hι hinj
  exact ⟨originalComplexSubmanifoldKahler_literal_hermitian K hι hinj p u v,A.gram_smooth⟩

#print axioms literal_subtype_inclusion_real_smooth
#print axioms literal_subtype_inclusion_real_derivative
#print axioms literal_subtype_actual_inclusion_commutes_with_J
#print axioms literal_subtype_form_closed_positive_and_nondegenerate
#print axioms literal_subtype_form_is_actual_pullback
#print axioms literal_subtype_hermitian_pullback_and_smooth_gram

end CannasHarness.Raw.Ch17ActualComplexSubmanifoldKahler
