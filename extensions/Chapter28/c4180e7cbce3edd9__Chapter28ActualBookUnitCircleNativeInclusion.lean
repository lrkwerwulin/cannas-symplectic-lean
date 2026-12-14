import CannasHarness.Chapter28ActualBookUnitNativePeriodJet
import CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitNativePeriodJet
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive

abbrev ActualBookUnitCircle := Multiplicative (AddCircle (1 : ℝ))

local notation "P" => AddCircle (1 : ℝ)
local notation "C" => ActualBookUnitCircle
local notation "IR" => 𝓘(ℝ,ℝ)

@[reducible]
def actualBookUnitCircleChartedSpace : ChartedSpace ℝ C := actualAddCircleChartedSpace 1 zero_lt_one

local instance : ChartedSpace ℝ C := actualBookUnitCircleChartedSpace

theorem actualBookUnitCircle_isManifold : IsManifold IR ∞ C :=
  actualAddCircle_isManifold 1 zero_lt_one

attribute [local instance] actualBookUnitCircle_isManifold

/-- The physical real clock on the same quotient ℝ/ℤ. -/
def actualBookUnitCircleClock (t : ℝ) : C := Multiplicative.ofAdd (t : P)

theorem actualBookUnitCircleClock_zero : actualBookUnitCircleClock 0 = 1 :=
  AddCircle.coe_zero (1:ℝ)

private def unitWindow (a : ℝ) : OpenPartialHomeomorph ℝ C :=
  actualCircleWindow 1 zero_lt_one a

private theorem unitWindow_source_center (t : ℝ) :
    t ∈ (unitWindow (t - 1/2)).source := by
  change t - 1/2 < t ∧ t < t - 1/2 + 1
  constructor <;> linarith

private theorem unitWindow_mem_atlas (a : ℝ) :
    (unitWindow a).symm ∈ maximalAtlas IR ∞ C :=
  subset_maximalAtlas (actualAddCircleWindow_mem_atlas 1 zero_lt_one a)

theorem actualBookUnitCircleClock_contMDiff : ContMDiff IR IR ∞ actualBookUnitCircleClock := by
  intro t
  let a := t - 1/2
  have h := contMDiffAt_symm_of_mem_maximalAtlas (unitWindow_mem_atlas a)
    (unitWindow_source_center t)
  exact h

theorem actualBookUnitCircleClock_hasMFDerivAt (t : ℝ) :
    HasMFDerivAt IR IR actualBookUnitCircleClock t (ContinuousLinearMap.id ℝ ℝ) := by
  let a := t - 1/2
  let c := actualBookUnitCircleClock t
  let b := Quotient.out (Multiplicative.toAdd c) - 1/2
  have ht : t ∈ (actualCircleWindowTransition 1 zero_lt_one a b).source := by
    rw [actualCircleWindowTransition,OpenPartialHomeomorph.trans_source]
    exact ⟨unitWindow_source_center t, mem_chart_source ℝ c⟩
  obtain ⟨k,hk⟩ := actualCircleWindowTransition_eventually_translation 1 zero_lt_one a b ht
  have hD : HasFDerivAt (chartAt ℝ c ∘ actualBookUnitCircleClock)
      (ContinuousLinearMap.id ℝ ℝ) t :=
    ((hasFDerivAt_id t).add_const (k • (1:ℝ))).congr_of_eventuallyEq hk
  refine ⟨actualBookUnitCircleClock_contMDiff.continuous.continuousAt, ?_⟩
  have he : writtenInExtChartAt IR IR t actualBookUnitCircleClock =
      chartAt ℝ c ∘ actualBookUnitCircleClock := by
    rw [writtenInExtChartAt,extChartAt_model_space_eq_id,extChartAt_coe]
    rfl
  have ht' : extChartAt IR t t = t := rfl
  have hu : range IR = (univ : Set ℝ) := range_id
  rw [he,ht',hu,hasFDerivWithinAt_univ]
  change HasFDerivAt (chartAt ℝ c ∘ actualBookUnitCircleClock) (ContinuousLinearMap.id ℝ ℝ) t
  exact hD

private theorem contMDiff_of_clock {E H N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    (f : C → N) (h : ContMDiff IR J ∞ (f ∘ actualBookUnitCircleClock)) :
    ContMDiff IR J ∞ f := by
  intro g
  let e := chartAt ℝ g
  have hg : g ∈ e.source := mem_chart_source ℝ g
  have h₁ : ContMDiffAt IR IR ∞ (e : C → ℝ) g :=
    (contMDiffOn_chart (I:=IR) (n:=∞) (x:=g) g hg).contMDiffAt (e.open_source.mem_nhds hg)
  have h₂ : ContMDiffAt IR J ∞ ((f ∘ actualBookUnitCircleClock) ∘ e) g :=
    h.contMDiffAt.comp g h₁
  apply h₂.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hg] with x hx
  exact congrArg f (e.left_inv hx).symm

variable {n : ℕ}
local notation "D" => (Fin n → ℝ)
local notation "T" => ActualBookUnitTorus n
local notation "IT" => 𝓘(ℝ,D)
local notation "π" => actualBookUnitTimeParameter n
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n
local instance : IsManifold IT ∞ T := actualBookUnitTorus_isManifold n

/-- Exact signed real linear velocity of the already defined original
integer cocharacter, in the true period-one coordinates. -/
def actualBookUnitCircleAlongLinear (z : Fin n → ℤ) : ℝ →L[ℝ] D :=
  ContinuousLinearMap.toSpanSingleton ℝ (actualBookIntegralLieEmbedding n z)

theorem actualBookUnitCircleAlong_real_clock (z : Fin n → ℤ) :
    (actualBookUnitCircleAlong z : C → T) ∘ actualBookUnitCircleClock =
      (π : D → T) ∘ actualBookUnitCircleAlongLinear z :=
  funext (actualBookUnitCircleAlong_literal_phase z)

theorem actualBookUnitCircleAlong_contMDiff (z : Fin n → ℤ) :
    ContMDiff IR IT ∞ (actualBookUnitCircleAlong z : C → T) := by
  apply contMDiff_of_clock
  rw [actualBookUnitCircleAlong_real_clock]
  exact actualBookUnitTimeParameter_contMDiff.comp (actualBookUnitCircleAlongLinear z).contMDiff

/-- Actual native derivative of the SAME integer circle homomorphism
at every phase, in the genuinely fixed quotient atlases. -/
theorem actualBookUnitCircleAlong_hasMFDerivAt (z : Fin n → ℤ) (g : C) :
    HasMFDerivAt IR IT (actualBookUnitCircleAlong z : C → T) g (actualBookUnitCircleAlongLinear z) := by
  let L := actualBookUnitCircleAlongLinear z
  let S := (actualBookUnitCircleAlong z : C → T)
  let t : ℝ := Quotient.out (Multiplicative.toAdd g)
  have hg : actualBookUnitCircleClock t = g := QuotientAddGroup.out_eq' _
  have hS : MDifferentiableAt IR IT S (actualBookUnitCircleClock t) :=
    (actualBookUnitCircleAlong_contMDiff z).mdifferentiableAt (by simp)
  let J : ℝ →L[ℝ] D := mfderiv IR IT S (actualBookUnitCircleClock t)
  have h₁ : HasMFDerivAt IR IT (S ∘ actualBookUnitCircleClock) t
      (J.comp (ContinuousLinearMap.id ℝ ℝ)) :=
    hS.hasMFDerivAt.comp t (actualBookUnitCircleClock_hasMFDerivAt t)
  have hJ : J.comp (ContinuousLinearMap.id ℝ ℝ) = J := ContinuousLinearMap.comp_id J
  have h₂ : HasMFDerivAt IR IT ((π : D → T) ∘ L) t
      ((ContinuousLinearMap.id ℝ D).comp L) :=
    (actualBookUnitTimeParameter_hasMFDerivAt (L t)).comp t
      ((L.hasFDerivAt (x:=t)).hasMFDerivAt)
  have hL : (ContinuousLinearMap.id ℝ D).comp L = L := ContinuousLinearMap.id_comp L
  let d := fun F : ℝ → T ↦ (show ℝ →L[ℝ] D from mfderiv IR IT F t)
  have heq : J = L := calc
    J = J.comp (ContinuousLinearMap.id ℝ ℝ) := hJ.symm
    _ = d (S ∘ actualBookUnitCircleClock) := h₁.mfderiv.symm
    _ = d ((π : D → T) ∘ L) := congrArg d (actualBookUnitCircleAlong_real_clock z)
    _ = (ContinuousLinearMap.id ℝ D).comp L := h₂.mfderiv
    _ = L := hL
  have hh : HasMFDerivAt IR IT S (actualBookUnitCircleClock t) J := hS.hasMFDerivAt
  have hhL := hh.congr_mfderiv heq
  exact hg ▸ hhL

theorem actualBookUnitCircleAlong_native_generator (z : Fin n → ℤ) (g : C) :
    (show ℝ →L[ℝ] D from mfderiv IR IT (actualBookUnitCircleAlong z : C → T) g) (1:ℝ) = actualBookIntegralLieEmbedding n z := by
  have he : (show ℝ →L[ℝ] D from mfderiv IR IT (actualBookUnitCircleAlong z : C → T) g) =
      actualBookUnitCircleAlongLinear z := (actualBookUnitCircleAlong_hasMFDerivAt z g).mfderiv
  refine (congrArg (fun A : ℝ →L[ℝ] D ↦ A (1:ℝ)) he).trans ?_
  change (1:ℝ) • actualBookIntegralLieEmbedding n z = actualBookIntegralLieEmbedding n z
  exact one_smul ℝ _

#print axioms actualBookUnitCircleClock_contMDiff
#print axioms actualBookUnitCircleClock_hasMFDerivAt
#print axioms actualBookUnitCircleAlong_real_clock
#print axioms actualBookUnitCircleAlong_contMDiff
#print axioms actualBookUnitCircleAlong_hasMFDerivAt
#print axioms actualBookUnitCircleAlong_native_generator
end CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
