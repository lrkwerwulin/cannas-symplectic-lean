import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Function BigOperators
namespace CannasHarness.Chapter28ActualBookUnitPeriodDualLattice

abbrev ActualBookUnitTorus (n : ℕ) := Multiplicative (Fin n → AddCircle (1 : ℝ))
abbrev ActualBookUnitMoment (n : ℕ) := (Fin n → ℝ) →L[ℝ] ℝ

def actualBookUnitTimeParameter (n : ℕ) (v : Fin n → ℝ) : ActualBookUnitTorus n :=
  Multiplicative.ofAdd (fun i => (v i : AddCircle (1 : ℝ)))

def actualBookIntegralLieEmbedding (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℝ) where
  toFun z i := z i
  map_add' z w := by
    ext i
    exact Int.cast_add (z i) (w i)
  map_smul' k z := by
    ext i
    change (((k • z) i : ℤ) : ℝ) = (k • (fun j => (z j : ℝ))) i
    simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_mul,Int.cast_id]

theorem actualBookIntegralLieEmbedding_apply (n : ℕ) (z : Fin n → ℤ) (i : Fin n) :
    actualBookIntegralLieEmbedding n z i = (z i : ℝ) :=
  rfl

theorem actualBookUnitTimeParameter_eq_one_iff (n : ℕ) (v : Fin n → ℝ) :
    actualBookUnitTimeParameter n v = 1 ↔ v ∈ range (actualBookIntegralLieEmbedding n) := by
  classical
  constructor
  · intro hf
    have hf' : (fun i => (v i : AddCircle (1 : ℝ))) = 0 := hf
    have he (i : Fin n) : ∃ z : ℤ, (z : ℝ) = v i := by
      obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp (congrFun hf' i)
      exact ⟨z,by simpa only [Int.smul_one_eq_cast] using hz⟩
    choose z hz using he
    exact ⟨z,funext hz⟩
  · rintro ⟨z,rfl⟩
    change (fun i => (actualBookIntegralLieEmbedding n z i : AddCircle (1 : ℝ))) = 0
    ext i
    apply (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mpr
    exact ⟨z i,by rw [Int.smul_one_eq_cast,actualBookIntegralLieEmbedding_apply]⟩

def actualBookUnitMomentCoordinates (n : ℕ) : ActualBookUnitMoment n ≃L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := ℝ) (Fin n)

def actualBookUnitDualLatticeEmbedding (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] ActualBookUnitMoment n :=
  (((actualBookUnitMomentCoordinates n).symm.toContinuousLinearMap.toLinearMap).restrictScalars ℤ).comp
    (actualBookIntegralLieEmbedding n)

private theorem actualBookUnitDualLatticeEmbedding_coordinates (n : ℕ) (z : Fin n → ℤ) :
    actualBookUnitMomentCoordinates n (actualBookUnitDualLatticeEmbedding n z) =
      actualBookIntegralLieEmbedding n z :=
  (actualBookUnitMomentCoordinates n).apply_symm_apply _

private theorem actualBookUnitDualLatticeEmbedding_eval (n : ℕ) (z : Fin n → ℤ) (v : Fin n → ℝ) :
    actualBookUnitDualLatticeEmbedding n z v = ∑ j, v j * (z j : ℝ) := by
  change (LinearEquiv.piRing ℝ ℝ (Fin n) ℝ).symm (fun j => (z j : ℝ)) v = _
  simp only [LinearEquiv.piRing_symm_apply,smul_eq_mul]

theorem actualBookUnitDualLatticeEmbedding_injective (n : ℕ) :
    Injective (actualBookUnitDualLatticeEmbedding n) := by
  intro z w h
  have he := congrArg (actualBookUnitMomentCoordinates n) h
  rw [actualBookUnitDualLatticeEmbedding_coordinates,actualBookUnitDualLatticeEmbedding_coordinates] at he
  ext i
  have he' : (z i : ℝ) = (w i : ℝ) := congrFun he i
  exact_mod_cast he'

/-- The literal dual lattice: covectors integer on every genuine
unit-return direction of the same stock period-one ambient torus. -/
def actualBookUnitPeriodDualLattice (n : ℕ) : Set (ActualBookUnitMoment n) :=
  {ℓ | ∀ v : Fin n → ℝ, actualBookUnitTimeParameter n v = 1 → ∃ k : ℤ, ℓ v = (k : ℝ)}

theorem actualBookUnitDualLatticeEmbedding_range (n : ℕ) :
    range (actualBookUnitDualLatticeEmbedding n) = actualBookUnitPeriodDualLattice n := by
  classical
  ext ℓ
  constructor
  · rintro ⟨z,rfl⟩ v hv
    obtain ⟨a,rfl⟩ := (actualBookUnitTimeParameter_eq_one_iff n v).mp hv
    refine ⟨∑ i, a i*z i,?_⟩
    simp only [actualBookUnitDualLatticeEmbedding_eval,actualBookIntegralLieEmbedding_apply,
      Int.cast_sum,Int.cast_mul]
  · intro h
    have hUnit (i : Fin n) : actualBookUnitTimeParameter n (Pi.single i (1:ℝ)) = 1 := by
      apply (actualBookUnitTimeParameter_eq_one_iff n _).mpr
      refine ⟨Pi.single i (1:ℤ),?_⟩
      ext j
      rw [actualBookIntegralLieEmbedding_apply,Pi.single_apply,Pi.single_apply]
      split_ifs <;> simp
    have hRead (i : Fin n) : ∃ k : ℤ, ℓ (Pi.single i (1:ℝ)) = (k:ℝ) :=
      h _ (hUnit i)
    choose z hz using hRead
    refine ⟨z,(actualBookUnitMomentCoordinates n).injective ?_⟩
    rw [actualBookUnitDualLatticeEmbedding_coordinates]
    ext i
    change (z i:ℝ) = ℓ (Pi.single i (1:ℝ))
    exact (hz i).symm

#print axioms actualBookUnitTimeParameter_eq_one_iff
#print axioms actualBookUnitDualLatticeEmbedding_injective
#print axioms actualBookUnitDualLatticeEmbedding_range
end CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
