import CannasHarness.NativeFixedPointFiniteWeights

noncomputable section
open scoped BigOperators
open Module.End Submodule

namespace CannasHarness.NativeDelzant

def realWeightMap {I : Type*} {n : ℕ} (w : I → Fin n → ℤ) :
    (Fin n → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun r i := ∑ j, r j * (w i j : ℝ)
  map_add' r s := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a r := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem realWeightMap_apply {I : Type*} {n : ℕ} (w : I → Fin n → ℤ)
    (r : Fin n → ℝ) (i : I) :
    realWeightMap w r i = ∑ j, r j * (w i j : ℝ) := rfl

/-- A real one-parameter subgroup in the period-one torus is identically
trivial only for the zero real vector. -/
theorem realUnitTorus_all_smul_eq_zero {n : ℕ}
    (r : Fin n → ℝ) (h : ∀ s : ℝ, realUnitTorus (s • r) = 0) : r = 0 := by
  funext i
  by_contra hi
  change r i ≠ 0 at hi
  let a : ℝ := (1 / 2) / r i
  have ha : a * r i = 1 / 2 := div_mul_cancel₀ _ hi
  have hk := congrFun (h a) i
  change ((a * r i : ℝ) : AddCircle (1 : ℝ)) = 0 at hk
  rw [AddCircle.coe_eq_zero_iff] at hk
  obtain ⟨k,hk'⟩ := hk
  have hz : (k : ℝ) = 1 / 2 := by simpa only [zsmul_eq_mul, mul_one, ha] using hk'
  have hz' : ((2*k : ℤ) : ℝ) = 1 := by push_cast; linarith
  have hzz : 2*k = 1 := by exact_mod_cast hz'
  omega

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ}
variable (R : Multiplicative (UnitTorus n) →* (E →ₗ[ℂ] E))

/-- The characteristic scalar functions jointly detect the kernel because
their genuine eigenspaces span the original representation. -/
theorem jointLabels_detect_identity
    (hs : (⨆ χ : Multiplicative (UnitTorus n) → ℂ, ⨅ t, eigenspace (R t) (χ t)) = ⊤)
    (t : Multiplicative (UnitTorus n))
    (h1 : ∀ χ : nonzeroJointScalarLabels R, χ.val t = 1) :
    R t = 1 := by
  have ht : (⊤ : Submodule ℂ E) ≤ LinearMap.ker (R t - (1 : E →ₗ[ℂ] E)) := by
    rw [← hs]
    refine iSup_le fun χ => ?_
    intro v hv
    apply LinearMap.mem_ker.mpr
    change R t v - v = 0
    by_cases hv0 : v = 0
    · simp [hv0]
    · have he (s : Multiplicative (UnitTorus n)) : R s v = χ s • v :=
        Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv s)
      have hj := h1 ⟨χ,v,hv0,he⟩
      change χ t = 1 at hj
      rw [he, hj, one_smul, sub_self]
  ext v
  have h0 := LinearMap.mem_ker.mp (ht (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ E)))
  exact sub_eq_zero.mp h0

theorem faithful_weightMap_injective
    (hR : Function.Injective R)
    (hs : (⨆ χ : Multiplicative (UnitTorus n) → ℂ, ⨅ t, eigenspace (R t) (χ t)) = ⊤)
    (w : nonzeroJointScalarLabels R → Fin n → ℤ)
    (hw : ∀ (χ : nonzeroJointScalarLabels R) (r : Fin n → ℝ),
       χ.val (Multiplicative.ofAdd (realUnitTorus r)) =
          Complex.exp (∑ j, (r j : ℂ) * (w χ j : ℂ) * (2 * Real.pi * Complex.I))) :
    Function.Injective (realWeightMap w) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro r hr
  apply realUnitTorus_all_smul_eq_zero
  intro s
  have hWr := LinearMap.mem_ker.mp hr
  have hWs : realWeightMap w (s • r) = 0 := by rw [map_smul, hWr, smul_zero]
  let t := Multiplicative.ofAdd (realUnitTorus (s • r))
  have h1 (χ : nonzeroJointScalarLabels R) : χ.val t = 1 := by
    have hz : ∑ j, (s • r) j * (w χ j : ℝ) = 0 := congrFun hWs χ
    have hzc : ∑ j, ((s • r) j : ℂ) * (w χ j : ℂ) = 0 := by exact_mod_cast hz
    change χ.val (Multiplicative.ofAdd (realUnitTorus (s • r))) = 1
    rw [hw, ← Finset.sum_mul, hzc, zero_mul, Complex.exp_zero]
  have heq : R t = R 1 := (jointLabels_detect_identity R hs t h1).trans (map_one R).symm
  exact congrArg Multiplicative.toAdd (hR heq)

theorem faithful_weightCount_ge [Finite (nonzeroJointScalarLabels R)]
    (hR : Function.Injective R)
    (hs : (⨆ χ : Multiplicative (UnitTorus n) → ℂ, ⨅ t, eigenspace (R t) (χ t)) = ⊤)
    (w : nonzeroJointScalarLabels R → Fin n → ℤ)
    (hw : ∀ (χ : nonzeroJointScalarLabels R) (r : Fin n → ℝ),
       χ.val (Multiplicative.ofAdd (realUnitTorus r)) =
          Complex.exp (∑ j, (r j : ℂ) * (w χ j : ℂ) * (2 * Real.pi * Complex.I))) :
    n ≤ Nat.card (nonzeroJointScalarLabels R) := by
  classical
  letI := Fintype.ofFinite (nonzeroJointScalarLabels R)
  have hh := LinearMap.finrank_le_finrank_of_injective (faithful_weightMap_injective R hR hs w hw)
  simpa only [Module.finrank_pi, Fintype.card_fin, Nat.card_eq_fintype_card] using hh

end CannasHarness.NativeDelzant
