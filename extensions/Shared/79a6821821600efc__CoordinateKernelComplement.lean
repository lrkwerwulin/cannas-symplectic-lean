import CannasHarness.IntegralPivot

set_option autoImplicit false
noncomputable section
open Set Function
open scoped BigOperators

namespace CannasHarness.Smooth.Ch27CoordinateKernelComplement
open Ch27TorusNativeOneParameter Ch27IntegralMomentPullback Ch27IntegralPivot

/-- A coordinate inclusion defined by an injection between finite index sets. -/
def coordinateColumns {n k : ℕ} (idx : Fin k → Fin n) : Fin n → Fin k → ℤ :=
  fun j i ↦ if j = idx i then 1 else 0

theorem coordinateColumns_single {n k : ℕ} (idx : Fin k → Fin n) (i : Fin k) :
    matrixCLM (coordinateColumns idx) (Pi.single i 1) =
      (Pi.single (idx i) 1 : TorusVector n) := by
  funext j
  rw [matrixCLM_single]
  by_cases h : j = idx i <;> simp [coordinateColumns, h]

theorem matrixCLM_basisExpansion {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (x : TorusVector n) : matrixCLM A x =
      ∑ i, x i • matrixCLM A (Pi.single i 1) := by
  have h (i : Fin n) : x i • (Pi.single i (1 : ℝ) : TorusVector n) = Pi.single i (x i) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  conv_lhs => rw [← Finset.univ_sum_single x, ← Finset.sum_congr rfl (fun i _ ↦ h i), map_sum]
  simp only [map_smul]

/-- Every real subspace has an actual coordinate complement. This is not
a claim of an integral direct sum: only the complementary inclusion is
integer, and it becomes a real isomorphism after quotienting. -/
theorem exists_coordinate_quotient_equiv (n : ℕ) (K : Submodule ℝ (TorusVector n)) :
    ∃ (k : ℕ) (idx : Fin k → Fin n), Injective idx ∧
      Bijective (K.mkQ.comp (matrixCLM (coordinateColumns idx)).toLinearMap) := by
  classical
  let v : Fin n → TorusVector n ⧸ K := fun i ↦ K.mkQ (Pi.single i 1)
  have hv : Submodule.span ℝ (range v) = ⊤ := by
    change Submodule.span ℝ (range (K.mkQ ∘ fun i : Fin n ↦ (Pi.single i 1 : TorusVector n))) = ⊤
    rw [range_comp, ← Submodule.map_span]
    have hb : (fun i : Fin n ↦ (Pi.single i 1 : TorusVector n)) = Pi.basisFun ℝ (Fin n) :=
      funext (fun i ↦ (Pi.basisFun_apply ℝ (Fin n) i).symm)
    rw [hb]
    rw [(Pi.basisFun ℝ (Fin n)).span_eq, Submodule.map_top, K.range_mkQ]
  obtain ⟨I,a,ha,hspan,hLI⟩ := exists_linearIndependent' (K := ℝ) v
  letI : Finite I := Finite.of_injective a ha
  letI := Fintype.ofFinite I
  let k := Fintype.card I
  let e : Fin k ≃ I := (Fintype.equivFin I).symm
  let idx := a ∘ e
  have hLI' : LinearIndependent ℝ (v ∘ idx) := hLI.comp e e.injective
  have hspan' : Submodule.span ℝ (range (v ∘ idx)) = ⊤ := by
    change Submodule.span ℝ (range ((v ∘ a) ∘ e)) = ⊤
    rw [e.surjective.range_comp, hspan, hv]
  let b : Module.Basis (Fin k) ℝ (TorusVector n ⧸ K) := Module.Basis.mk hLI' hspan'.ge
  have hb (i : Fin k) : b i = v (idx i) := Module.Basis.mk_apply _ _ _
  refine ⟨k,idx,ha.comp e.injective,?_⟩
  have he : ∀ x : TorusVector k,
      (K.mkQ.comp (matrixCLM (coordinateColumns idx)).toLinearMap) x = b.equivFun.symm x := by
    intro x
    change K.mkQ (matrixCLM (coordinateColumns idx) x) = b.equivFun.symm x
    rw [matrixCLM_basisExpansion, map_sum, b.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, coordinateColumns_single, hb]
  rw [funext he]
  exact b.equivFun.symm.bijective

end CannasHarness.Smooth.Ch27CoordinateKernelComplement
