import CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitNativePeriodJet
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet

local notation "C" => ActualBookUnitCircle
local notation "D" n => (Fin n → ℝ)
local notation "T" n => ActualBookUnitTorus n
local notation "IT" n => 𝓘(ℝ,D n)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance : ChartedSpace ℝ C := actualBookUnitCircleChartedSpace
local instance {n : ℕ} : ChartedSpace (D n) (T n) := actualBookUnitTorusChartedSpace n

theorem raw_book_native_time_identity_everywhere (n : ℕ) (x : D n) :
    (mfderiv (IT n) (IT n) (actualBookUnitTimeParameter n) x : (D n) →L[ℝ] (D n)) =
      ContinuousLinearMap.id ℝ (D n) := actualBookUnitTimeParameter_mfderiv x

theorem raw_book_native_circle_negative_integer_readout (g : C) :
    ((mfderiv IR (IT 1) (actualBookUnitCircleAlong (fun _ : Fin 1 ↦ (-2:ℤ))) g) (1:ℝ) :
      Fin 1 → ℝ) 0 = (-2 : ℝ) := by
  have h := congrArg (fun v : Fin 1 → ℝ ↦ v 0)
    (actualBookUnitCircleAlong_native_generator (fun _ : Fin 1 ↦ (-2:ℤ)) g)
  exact h.trans (by norm_num [actualBookIntegralLieEmbedding_apply])

section Original
variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (ActualBookUnitTorus n) M]
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "V" => ActualBookUnitMoment n

theorem raw_book_native_orbit_exact_exposing_hamiltonian (z : Fin n → ℤ)
    (hm : ContMDiff (ModelWithCorners.prod (IT n) Iₘ) Iₘ ∞ (fun gp : (T n) × M ↦ gp.1 • gp.2))
    (μ : M → V) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (h : ∀ (q : M) (X : D n) (v : E), Ω q (actualOriginalVertexOrbitJet («D»:=D n)
      (E:=E) (G:=T n) q X) v = (show E →L[ℝ] ℝ from mfderiv Iₘ IR (fun x ↦ μ x X) q) v)
    (p : M) (v : E) :
    Ω p ((mfderiv IR Iₘ (fun c : C ↦ actualBookCircleRestrictedAction z (c,p)) 1) (1:ℝ)) v =
      (show E →L[ℝ] ℝ from mfderiv Iₘ IR (actualBookScalarMomentAlong μ z) p) v := by
  rw [← actualBookCircleRestrictedMoment_eval_one μ z]
  exact actualBookCircleRestrictedHamiltonian z hm μ Ω h p 1 v

omit [TopologicalSpace M] [MulAction (ActualBookUnitTorus n) M] in
theorem raw_book_actual_exposing_restriction_range_equal (μ : M → V) (p : M) (z : Fin n → ℤ)
    (h : actualBookIntegralLieEmbedding n z ∈ actualStrictVertexLieDirections (range μ) (μ p)) :
    {q | actualBookCircleRestrictedMoment μ z q 1 = actualBookCircleRestrictedMoment μ z p 1} =
      μ ⁻¹' {μ p} :=
  (actualBookExposedCircleRestrictedMoment_same_minimum μ p z h).2
end Original

#print axioms raw_book_native_time_identity_everywhere
#print axioms raw_book_native_circle_negative_integer_readout
#print axioms raw_book_native_orbit_exact_exposing_hamiltonian
#print axioms raw_book_actual_exposing_restriction_range_equal
