import CannasHarness.NativeFaithfulIntegralBasis

noncomputable section
open scoped BigOperators Manifold ContDiff

namespace CannasHarness.NativeDelzant

def integerWeightMap {I : Type*} {n : ℕ} (w : I → Fin n → ℤ) :
    (Fin n → ℤ) →ₗ[ℤ] (I → ℤ) where
  toFun r i := ∑ j, r j * w i j
  map_add' r s := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a r := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem cast_integerWeightMap {I : Type*} {n : ℕ} (w : I → Fin n → ℤ)
    (z : Fin n → ℤ) (i : I) :
    (integerWeightMap w z i : ℝ) =
      realWeightMap w (fun j => (z j : ℝ)) i := by
  change ((∑ j, z j * w i j : ℤ) : ℝ) = ∑ j, (z j : ℝ) * (w i j : ℝ)
  push_cast
  rfl

/-- Restrict the real weight isomorphism and its integral inverse to an
actual ℤ-linear isomorphism of the two full lattices. -/
theorem integerWeightMap_equiv {I : Type*} {n : ℕ} (w : I → Fin n → ℤ)
    (B : (Fin n → ℝ) ≃ₗ[ℝ] (I → ℝ))
    (hB : B.toLinearMap = realWeightMap w)
    (hInv : ∀ (z : I → ℤ) (j : Fin n), ∃ k : ℤ,
      B.symm (fun χ => (z χ : ℝ)) j = (k : ℝ)) :
    ∃ Z : (Fin n → ℤ) ≃ₗ[ℤ] (I → ℤ), Z.toLinearMap = integerWeightMap w := by
  classical
  have hi : Function.Injective (integerWeightMap w) := by
    intro a b hab
    have hh : B (fun j => (a j : ℝ)) = B (fun j => (b j : ℝ)) := by
      change B.toLinearMap (fun j => (a j : ℝ)) = B.toLinearMap (fun j => (b j : ℝ))
      rw [hB]
      funext i
      rw [← cast_integerWeightMap, ← cast_integerWeightMap, hab]
    have hab' := B.injective hh
    funext j
    have hj : (a j : ℝ) = (b j : ℝ) := congrFun hab' j
    exact_mod_cast hj
  have hs : Function.Surjective (integerWeightMap w) := by
    intro z
    choose u hu using hInv z
    refine ⟨u, ?_⟩
    have hu' : (fun j => (u j : ℝ)) = B.symm (fun χ => (z χ : ℝ)) :=
      funext fun j => (hu j).symm
    funext i
    have hh : (integerWeightMap w u i : ℝ) = (z i : ℝ) := by
      rw [cast_integerWeightMap, hu', ← hB]
      exact congrFun (B.apply_symm_apply (fun χ => (z χ : ℝ))) i
    exact_mod_cast hh
  exact ⟨LinearEquiv.ofBijective _ ⟨hi,hs⟩, rfl⟩

section Native
variable {E H F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [PreconnectedSpace M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M] [FaithfulSMul (Multiplicative (UnitTorus n)) M]
    [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H} [IsManifold (𝓘(ℝ, E)) ∞ M]
    [IsManifold J 1 (UnitTorus n)]
local notation "MI" => 𝓘(ℝ, E)

/-- In matched dimension, the integral weights of the original faithful
fixed-point tangent action induce a genuine lattice isomorphism. -/
theorem torusFixedPointRepresentation_latticeEquivalence
    (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2))
    (symp : Smooth.SymplecticForm E M)
    (hw : ∀ t : Multiplicative (UnitTorus n),
      Smooth.Form.pullback (fun y : M => t • y) symp.form = symp.form)
    (hd : Module.finrank ℝ E = 2*n) :
    ∃ (K : E →ₗ[ℝ] E) (hK : ∀ u, K (K u) = -u),
      letI : Module ℂ E := polarComplexModule K hK
      ∃ R : Multiplicative (UnitTorus n) →* (E →ₗ[ℂ] E),
        (∀ t u, R t u = torusFixedPointRepresentation x hx h t u) ∧
        Nat.card (nonzeroJointScalarLabels R) = n ∧
        ∃ w : nonzeroJointScalarLabels R → Fin n → ℤ,
          (∀ (χ : nonzeroJointScalarLabels R) (r : Fin n → ℝ),
            χ.val (Multiplicative.ofAdd (realUnitTorus r)) =
              Complex.exp (∑ j, (r j : ℂ) * (w χ j : ℂ) * (2 * Real.pi * Complex.I))) ∧
          ∃ Z : (Fin n → ℤ) ≃ₗ[ℤ] (nonzeroJointScalarLabels R → ℤ),
            Z.toLinearMap = integerWeightMap w := by
  obtain ⟨K,hK,R,hread,hcard,w,hformula,B,hB,hInv⟩ :=
    torusFixedPointRepresentation_integralWeightInverse x hx h symp hw hd
  exact ⟨K,hK,R,hread,hcard,w,hformula,integerWeightMap_equiv w B hB hInv⟩
end Native
end CannasHarness.NativeDelzant
