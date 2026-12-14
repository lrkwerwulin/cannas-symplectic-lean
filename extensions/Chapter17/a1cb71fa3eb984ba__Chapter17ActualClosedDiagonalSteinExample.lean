import CannasHarness.Chapter17ActualEuclideanPotentialSignedExterior

/-! A concrete closed analytic submanifold of the genuine complex
two-space: the literal diagonal, with its actual singleton complex
atlas and injective true inclusion differential. The restricted
potential and induced real two-form are evaluated in this same chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1790000
noncomputable section
open Set Function ChartedSpace
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Chapter17ActualEuclideanPotential
open Chapter17ActualKahlerGlobal Ch17ActualAnalyticPullback Ch17ActualKahlerProduct

def euclideanDiagonal : Set (Model 2) := {v | v 0 = v 1}

abbrev Diagonal := ↥euclideanDiagonal

theorem euclidean_diagonal_closed : IsClosed euclideanDiagonal :=
  isClosed_eq (continuous_apply (0 : Fin 2)) (continuous_apply (1 : Fin 2))

def euclideanDiagonalLinear : ℂ →L[ℂ] Model 2 :=
  ContinuousLinearMap.pi (fun _ : Fin 2 => ContinuousLinearMap.id ℂ ℂ)

theorem euclidean_diagonal_linear_slots (z : ℂ) (j : Fin 2) :
    euclideanDiagonalLinear z j = z := rfl

def euclideanDiagonalHomeomorph : Diagonal ≃ₜ ℂ where
  toFun p := p.val 0
  invFun z := ⟨euclideanDiagonalLinear z,rfl⟩
  left_inv p := by
    apply Subtype.ext
    funext j
    fin_cases j
    · rfl
    · exact p.property
  right_inv z := rfl
  continuous_toFun := (continuous_apply (0 : Fin 2)).comp continuous_subtype_val
  continuous_invFun := euclideanDiagonalLinear.continuous.subtype_mk (fun _ => rfl)

def euclideanDiagonalChart : OpenPartialHomeomorph Diagonal ℂ :=
  euclideanDiagonalHomeomorph.toOpenPartialHomeomorph

scoped instance euclideanDiagonalChartedSpace : ChartedSpace ℂ Diagonal :=
  euclideanDiagonalChart.singletonChartedSpace rfl

scoped instance euclideanDiagonalAnalytic : IsManifold 𝓘(ℂ,ℂ) ω Diagonal :=
  euclideanDiagonalChart.isManifold_singleton rfl

scoped instance euclideanDiagonalSmooth : IsManifold 𝓘(ℂ,ℂ) ∞ Diagonal :=
  IsManifold.of_le le_top

local notation "CS" => 𝓘(ℂ,ℂ)
local notation "CV" => 𝓘(ℂ,Model 2)
local notation "RS" => 𝓘(ℝ,ℂ)
local notation "RV" => 𝓘(ℝ,Model 2)

theorem euclidean_diagonal_chart_actual (p : Diagonal) :
    (chartAt ℂ p : Diagonal → ℂ) p = p.val 0 := rfl

theorem euclidean_diagonal_actual_analytic_inclusion :
    ContMDiff CS CV ω (Subtype.val : Diagonal → Model 2) := by
  intro p
  refine contMDiffAt_iff.mpr ⟨continuous_subtype_val.continuousAt,?_⟩
  rw [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
  change ContDiffAt ℂ ω (euclideanDiagonalLinear : ℂ → Model 2) (p.val 0)
  exact euclideanDiagonalLinear.contDiff.contDiffAt

theorem euclidean_diagonal_actual_complex_inclusion_derivative (p : Diagonal) :
    (mfderiv CS CV (Subtype.val : Diagonal → Model 2) p : ℂ →L[ℂ] Model 2) =
      euclideanDiagonalLinear := by
  have hd := (euclidean_diagonal_actual_analytic_inclusion p).mdifferentiableAt (by simp)
  rw [mfderiv,if_pos hd,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  change fderiv ℂ (euclideanDiagonalLinear : ℂ → Model 2) (p.val 0) = _
  exact euclideanDiagonalLinear.hasFDerivAt.fderiv

theorem euclidean_diagonal_complex_inclusion_injective (p : Diagonal) :
    Injective (mfderiv CS CV (Subtype.val : Diagonal → Model 2) p : ℂ →L[ℂ] Model 2) := by
  rw [euclidean_diagonal_actual_complex_inclusion_derivative]
  intro u v h
  exact congrFun h 0

theorem euclidean_diagonal_actual_real_inclusion_derivative (p : Diagonal) (u : ℂ) :
    (mfderiv RS RV (Subtype.val : Diagonal → Model 2) p : ℂ →L[ℝ] Model 2) u =
      euclideanDiagonalLinear u := by
  rw [analyticMap_native_mfderiv_real_exact euclidean_diagonal_actual_analytic_inclusion p u,
    euclidean_diagonal_actual_complex_inclusion_derivative]
  rfl

def euclideanDiagonalKahler : NativeKahlerTensor ℂ Diagonal :=
  originalComplexSubmanifoldKahler (euclideanNativeKahler 2)
    euclidean_diagonal_actual_analytic_inclusion euclidean_diagonal_complex_inclusion_injective

def euclideanDiagonalPotential : cxNativeRealPotential ℂ Diagonal :=
  cxNativeRealPotentialPullback ℂ Diagonal (Model 2) (Model 2) Subtype.val
    euclidean_diagonal_actual_analytic_inclusion (euclideanRealPotential 2)

theorem euclidean_diagonal_potential_literal (p : Diagonal) :
    euclideanDiagonalPotential.val p = 2 * Complex.normSq (p.val 0) := by
  change (∑ j : Fin 2, Complex.normSq (p.val j)) = _
  have hd : p.val 0 = p.val 1 := p.property
  rw [Fin.sum_univ_two,← hd,two_mul]

theorem euclidean_diagonal_kahler_real_slots (p : Diagonal) (u v : ℂ) :
    euclideanDiagonalKahler.omega p u v = 2 * (u.re*v.im - u.im*v.re) := by
  have hh := nativeKahlerAnalyticPullback_omega (euclideanNativeKahler 2)
    (Subtype.val : Diagonal → Model 2) euclidean_diagonal_actual_analytic_inclusion
    euclidean_diagonal_complex_inclusion_injective p u v
  change euclideanDiagonalKahler.omega p u v =
    (euclideanNativeKahler 2).omega p.val
      (mfderiv RS RV (Subtype.val : Diagonal → Model 2) p u)
      (mfderiv RS RV (Subtype.val : Diagonal → Model 2) p v) at hh
  rw [hh,euclidean_diagonal_actual_real_inclusion_derivative,
    euclidean_diagonal_actual_real_inclusion_derivative,euclidean_native_kahler_real_slots]
  simp only [Fin.sum_univ_two,euclidean_diagonal_linear_slots,two_mul]

theorem euclidean_diagonal_original_global_proper_potential :
    cxNativePotentialCompactPreimages euclideanDiagonalPotential.val ∧
      cxKahlerIsGlobalPotential euclideanDiagonalKahler euclideanDiagonalPotential := by
  exact (cx_kahler_closed_submanifold_restrict_proper_potential (euclideanNativeKahler 2)
    euclidean_diagonal_actual_analytic_inclusion euclidean_diagonal_complex_inclusion_injective
    euclidean_diagonal_closed (euclideanRealPotential 2) (euclidean_native_global_potential 2)
    (euclideanPotential_compact_preimages 2)).2

#print axioms euclidean_diagonal_closed
#print axioms euclideanDiagonalHomeomorph
#print axioms euclidean_diagonal_chart_actual
#print axioms euclidean_diagonal_actual_analytic_inclusion
#print axioms euclidean_diagonal_actual_complex_inclusion_derivative
#print axioms euclidean_diagonal_actual_real_inclusion_derivative
#print axioms euclidean_diagonal_potential_literal
#print axioms euclidean_diagonal_kahler_real_slots
#print axioms euclidean_diagonal_original_global_proper_potential

end CannasHarness.Chapter17ActualEuclideanPotential
