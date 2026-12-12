import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

noncomputable section
open Set Function Topology
open scoped BigOperators

namespace CannasHarness.Smooth.Ch27ActualLatticeCensor
variable {I : Type*} [Fintype I]

/-- The actual integral functional on all real torus covector coordinates. -/
def integerCovectorPairing (k : I → ℤ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, (k i : ℝ) • ContinuousLinearMap.proj i

@[simp] theorem integerCovectorPairing_apply (k : I → ℤ) (x : I → ℝ) :
    integerCovectorPairing k x = ∑ i, (k i : ℝ)*x i := by
  simp [integerCovectorPairing]

/-- Every nonzero lattice vector determines a GENUINE surjective and open
linear functional. Its actual equation cuts out a proper hyperplane. -/
theorem integerCovectorPairing_surjective_open (k : I → ℤ) (hk : k≠0) :
    Surjective (integerCovectorPairing k) ∧ IsOpenMap (integerCovectorPairing k) := by
  classical
  have hExists : ∃ j, k j≠0 := by
    by_contra! hn
    exact hk (funext hn)
  obtain ⟨j,hj⟩ := hExists
  have hReal : (k j : ℝ) ≠ 0 := by exact_mod_cast hj
  have hSurj : Surjective (integerCovectorPairing k) := by
    intro y
    refine ⟨Pi.single j (y/(k j : ℝ)),?_⟩
    rw [integerCovectorPairing_apply,Finset.sum_eq_single j]
    · simp
      field_simp [hReal]
    · intro i _hi hne
      simp [hne]
    · simp
  exact ⟨hSurj,(integerCovectorPairing k).isOpenMap hSurj⟩

/-- Every actual inverse image of a finite scalar set is closed and has
dense complement. No zero direction is allowed in this construction. -/
theorem integerPairing_finite_censor_closed_dense_complement (k : I → ℤ) (hk : k≠0)
    (V : Set ℝ) (hV : V.Finite) :
    IsClosed (integerCovectorPairing k ⁻¹' V) ∧
      Dense ((integerCovectorPairing k ⁻¹' V)ᶜ) := by
  refine ⟨hV.isClosed.preimage (integerCovectorPairing k).continuous,?_⟩
  exact (hV.countable.dense_compl ℝ).preimage (integerCovectorPairing_surjective_open k hk).2

/-- Exact countable Baire avoidance of all actual lattice hyperplanes.
Finite scalar value sets can vary with the lattice vector. The conclusion
is precisely avoidance, not a theorem about which geometric points are
regular unless one separately verifies the lattice obstruction. -/
theorem all_actual_lattice_censors_have_dense_complement (V : (I → ℤ) → Set ℝ)
    (hV : ∀ k : I → ℤ, k≠0 → (V k).Finite) :
    Dense {x : I → ℝ | ∀ k : I → ℤ, k≠0 → integerCovectorPairing k x∉V k} := by
  let J := {k : I → ℤ // k≠0}
  let W (k : J) := (integerCovectorPairing k.1 ⁻¹' V k.1)ᶜ
  have hProperties (k : J) : IsOpen (W k) ∧ Dense (W k) := by
    obtain ⟨hC,hD⟩ :=
      integerPairing_finite_censor_closed_dense_complement k.1 k.2 (V k.1) (hV k.1 k.2)
    exact ⟨hC.isOpen_compl,hD⟩
  have hD : Dense (⋂ k, W k) :=
    dense_iInter_of_isOpen (fun k => (hProperties k).1) (fun k => (hProperties k).2)
  apply hD.mono
  intro x hx k hk
  exact mem_iInter.mp hx ⟨k,hk⟩

#print axioms integerCovectorPairing_surjective_open
#print axioms integerPairing_finite_censor_closed_dense_complement
#print axioms all_actual_lattice_censors_have_dense_complement
end CannasHarness.Smooth.Ch27ActualLatticeCensor
