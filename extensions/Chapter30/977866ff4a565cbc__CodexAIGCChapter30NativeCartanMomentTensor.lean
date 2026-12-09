import CannasHarness.CodexAIGCChapter30NativeCartanMomentFunctions
import CannasHarness.CodexAIGCChapter30NativeCartanComplexPrincipal

/-! Homework 23(3), p206:b002: the actual complex polynomial tensor
ω⊗1+μ⊗X is equivariantly closed exactly for a genuine moment map. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 5
set_option maxRecDepth 2000
set_option maxHeartbeats 1900000

noncomputable section
open scoped ContDiff Manifold Polynomial TensorProduct
open TensorProduct ContinuousAlternatingMap CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

section Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A genuine monomial with scalar X detects its real tensor coefficient. -/
theorem cartan_X_tmul_eq_zero_iff (v : V) :
    (Polynomial.X : Polynomial ℂ) ⊗ₜ[ℝ] v = (0 : Polynomial ℂ ⊗[ℝ] V) ↔ v = 0 := by
  let l : Polynomial ℂ →ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap.comp ((Polynomial.lcoeff ℂ 1).restrictScalars ℝ)
  let L : (Polynomial ℂ ⊗[ℝ] V) →ₗ[ℝ] V :=
    (TensorProduct.lid ℝ V).toLinearMap.comp (TensorProduct.map l LinearMap.id)
  constructor
  · intro h
    have H := congrArg L h
    have hl : l (Polynomial.X : Polynomial ℂ) = 1 := by
      change ((Polynomial.X : Polynomial ℂ).coeff 1).re = 1
      simp
    have hv : L ((Polynomial.X : Polynomial ℂ) ⊗ₜ[ℝ] v) = v := by
      change TensorProduct.lid ℝ V (TensorProduct.map l LinearMap.id
        ((Polynomial.X : Polynomial ℂ) ⊗ₜ[ℝ] v)) = v
      rw [TensorProduct.map_tmul, hl, LinearMap.id_apply, TensorProduct.lid_tmul, one_smul]
    rwa [hv,_root_.map_zero] at H
  · rintro rfl
    exact tmul_zero _ _

end Polynomial

section Degree

variable (S : ℕ → Type*) [∀ k, AddCommGroup (S k)]

/-- A single actual geometric degree inside the form family. -/
def nativeDegreeSingleton (k : ℕ) (x : S k) : (j : ℕ) → S j :=
  fun j => if h : j = k then (congrArg S h.symm) ▸ x else 0

@[simp] theorem nativeDegreeSingleton_same (k : ℕ) (x : S k) :
    nativeDegreeSingleton S k x k = x := by simp [nativeDegreeSingleton]

theorem nativeDegreeSingleton_ne (k j : ℕ) (x : S k) (h : j ≠ k) :
    nativeDegreeSingleton S k x j = 0 := by simp [nativeDegreeSingleton,h]

theorem nativeDegreeSingleton_zero (k : ℕ) :
    nativeDegreeSingleton S k (0 : S k) = 0 := by
  funext j
  by_cases H : j=k
  · subst j; simp
  · exact nativeDegreeSingleton_ne S k j 0 H

end Degree

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {a : NativeCircleAction E M}

abbrev invariantDegreeSingleton (k : ℕ) (v : nativeInvariantSmoothForms a k) :
    InvariantRealFormFamily a :=
  nativeDegreeSingleton (fun j => ↥(nativeInvariantSmoothForms a j)) k v

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
@[simp] theorem invariantDegreeSingleton_same (k : ℕ) (v : nativeInvariantSmoothForms a k) :
    invariantDegreeSingleton k v k = v :=
  nativeDegreeSingleton_same (fun j => ↥(nativeInvariantSmoothForms a j)) k v

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem invariantDegreeSingleton_ne (k j : ℕ) (v : nativeInvariantSmoothForms a k) (h : j ≠ k) :
    invariantDegreeSingleton k v j = 0 :=
  nativeDegreeSingleton_ne (fun j => ↥(nativeInvariantSmoothForms a j)) k j v h

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem invariantDegreeSingleton_zero (k : ℕ) :
    invariantDegreeSingleton (a := a) k 0 = 0 :=
  nativeDegreeSingleton_zero (fun j => ↥(nativeInvariantSmoothForms a j)) k

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem invariantDegreeSingleton_grade (k : ℕ) (v : nativeInvariantSmoothForms a k) :
    invariantDegreeSingleton k v ∈ invariantRealFormsGrade a (k:ℤ) := by
  intro j hj
  apply invariantDegreeSingleton_ne
  exact fun h => hj (congrArg (fun n : ℕ => (n:ℤ)) h)

theorem invariantFamilyD_singleton (k : ℕ) (v : nativeInvariantSmoothForms a k) :
    invariantFamilyD (a := a) (invariantDegreeSingleton k v) =
      invariantDegreeSingleton (k+1) (invariantSmoothD k v) := by
  funext j
  cases j with
  | zero => exact (invariantDegreeSingleton_ne (k+1) 0 _ ((Nat.succ_ne_zero k).symm)).symm
  | succ j =>
    change invariantSmoothD j (invariantDegreeSingleton k v j) = _
    by_cases h : j=k
    · subst j
      rw [invariantDegreeSingleton_same,invariantDegreeSingleton_same]
    · rw [invariantDegreeSingleton_ne _ _ _ h, _root_.map_zero,
        invariantDegreeSingleton_ne _ _ _ (by omega)]

theorem invariantFamilyInsertion_singleton_succ (k : ℕ) (v : nativeInvariantSmoothForms a (k+1)) :
    invariantFamilyInsertion (a := a) (invariantDegreeSingleton (k+1) v) =
      invariantDegreeSingleton k (invariantSmoothInsertion k v) := by
  funext j
  change invariantSmoothInsertion j (invariantDegreeSingleton (k+1) v (j+1)) = _
  by_cases h : j=k
  · subst j
    rw [invariantDegreeSingleton_same,invariantDegreeSingleton_same]
  · rw [invariantDegreeSingleton_ne _ _ _ (by omega), _root_.map_zero,
      invariantDegreeSingleton_ne _ _ _ h]

theorem invariantFamilyInsertion_singleton_zero (v : nativeInvariantSmoothForms a 0) :
    invariantFamilyInsertion (a := a) (invariantDegreeSingleton 0 v) = 0 := by
  funext j
  change invariantSmoothInsertion j (invariantDegreeSingleton 0 v (j+1)) = 0
  rw [invariantDegreeSingleton_ne _ _ _ (by omega), _root_.map_zero]

/-- The actual equivariant two-form, with the scalar tensor displayed first. -/
def nativeEquivariantSymplecticTensor (ω₂ : nativeInvariantSmoothForms a 2)
    (μ₀ : nativeInvariantSmoothForms a 0) : NativeBookCartan a :=
  (1 : Polynomial ℂ) ⊗ₜ[ℝ] invariantDegreeSingleton 2 ω₂ +
    (Polynomial.X : Polynomial ℂ) ⊗ₜ[ℝ] invariantDegreeSingleton 0 μ₀

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeEquivariantSymplecticTensor_grade (ω₂ : nativeInvariantSmoothForms a 2)
    (μ₀ : nativeInvariantSmoothForms a 0) :
    nativeEquivariantSymplecticTensor ω₂ μ₀ ∈ nativeBookCartanGrade (a := a) 2 := by
  apply Submodule.add_mem
  · have h : (invariantDegreeSingleton 2 ω₂) ∈ invariantRealFormsGrade a (2 - 2*((0:ℕ):ℤ)) := by
      simpa using invariantDegreeSingleton_grade 2 ω₂
    have H := complexTensorGrade_monomial_mem (V := InvariantRealFormFamily a)
      (invariantRealFormsGrade a) 2 0 1 _ h
    rwa [Polynomial.monomial_zero_one] at H
  · have h : (invariantDegreeSingleton 0 μ₀) ∈ invariantRealFormsGrade a (2 - 2*((1:ℕ):ℤ)) := by
      simpa using invariantDegreeSingleton_grade 0 μ₀
    have H := complexTensorGrade_monomial_mem (V := InvariantRealFormFamily a)
      (invariantRealFormsGrade a) 2 1 1 _ h
    rwa [Polynomial.monomial_one_one_eq_X] at H

private theorem nativeBookCartanD_monomial (p : Polynomial ℂ) (x : InvariantRealFormFamily a) :
    nativeBookCartanD (a := a) (p ⊗ₜ[ℝ] x) =
      p ⊗ₜ[ℝ] invariantFamilyD (a := a) x -
      ((Polynomial.X : Polynomial ℂ)*p) ⊗ₜ[ℝ] invariantFamilyInsertion (a := a) x :=
  actualComplexCartanTensorD_tmul (V := InvariantRealFormFamily a)
    (invariantFamilyD (a := a)) (invariantFamilyInsertion (a := a)) p x

/-- Actual Cartan coefficient calculation on the genuine tensor.
The result is X⊗(dμ−ι_Xω). -/
theorem nativeEquivariantSymplecticTensor_d (ω₂ : nativeInvariantSmoothForms a 2)
    (μ₀ : nativeInvariantSmoothForms a 0) (hω : ω₂.val.exteriorDerivative = 0) :
    nativeBookCartanD (a := a) (nativeEquivariantSymplecticTensor ω₂ μ₀) =
      (Polynomial.X : Polynomial ℂ) ⊗ₜ[ℝ] ((invariantDegreeSingleton 1 (invariantSmoothD 0 μ₀)) -
        invariantDegreeSingleton 1 (invariantSmoothInsertion 1 ω₂)) := by
  have hw : invariantSmoothD 2 ω₂ = 0 := Subtype.ext hω
  have hD : invariantFamilyD (a := a) (invariantDegreeSingleton 2 ω₂) = 0 := by
    rw [invariantFamilyD_singleton, hw, invariantDegreeSingleton_zero]
  unfold nativeEquivariantSymplecticTensor
  rw [map_add,nativeBookCartanD_monomial,nativeBookCartanD_monomial,hD,
    invariantFamilyInsertion_singleton_zero,invariantFamilyInsertion_singleton_succ,
    invariantFamilyD_singleton, mul_one,tmul_zero,tmul_zero,zero_sub,sub_zero,tmul_sub,sub_eq_add_neg]
  exact add_comm _ _

/-- The true polynomial condition is equivalent to the equality of actual
one-form coefficients, not a stipulated meaning of equivariant closedness. -/
theorem nativeEquivariantSymplecticTensor_closed_iff (ω₂ : nativeInvariantSmoothForms a 2)
    (μ₀ : nativeInvariantSmoothForms a 0) (hω : ω₂.val.exteriorDerivative = 0) :
    nativeBookCartanD (a := a) (nativeEquivariantSymplecticTensor ω₂ μ₀) = 0 ↔
      μ₀.val.exteriorDerivative = a.insert ω₂.val := by
  rw [nativeEquivariantSymplecticTensor_d ω₂ μ₀ hω, cartan_X_tmul_eq_zero_iff, sub_eq_zero]
  constructor
  · intro H
    have H₁ := congrFun H 1
    rw [invariantDegreeSingleton_same,invariantDegreeSingleton_same] at H₁
    exact congrArg Subtype.val H₁
  · intro H
    have h : invariantSmoothD 0 μ₀ = invariantSmoothInsertion 1 ω₂ := Subtype.ext H
    rw [h]

end CannasHarness.Smooth.Ch30CartanPrincipal
