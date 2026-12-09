import CannasHarness.NativeFaithfulWeightRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
open scoped BigOperators Manifold ContDiff
open Module.End Submodule

namespace CannasHarness.NativeDelzant

section Abstract
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ}
variable (R : Multiplicative (UnitTorus n) →* (E →ₗ[ℂ] E))
local notation "I" => nonzeroJointScalarLabels R

/-- A real coordinate vector mapped to an integral weight vector is itself
integral, provided the tiled period-one torus action is faithful. -/
theorem faithful_weightMap_integer_preimage
    (hR : Function.Injective R)
    (hs : (⨆ χ : Multiplicative (UnitTorus n) → ℂ, ⨅ t, eigenspace (R t) (χ t)) = ⊤)
    (w : I → Fin n → ℤ)
    (hw : ∀ (χ : I) (r : Fin n → ℝ),
       χ.val (Multiplicative.ofAdd (realUnitTorus r)) =
          Complex.exp (∑ j, (r j : ℂ) * (w χ j : ℂ) * (2 * Real.pi * Complex.I)))
    (r : Fin n → ℝ) (z : I → ℤ)
    (hz : realWeightMap w r = fun χ => (z χ : ℝ)) :
    ∀ j : Fin n, ∃ k : ℤ, r j = (k : ℝ) := by
  let t := Multiplicative.ofAdd (realUnitTorus r)
  have h1 (χ : I) : χ.val t = 1 := by
    have hr : ∑ j, r j * (w χ j : ℝ) = (z χ : ℝ) := congrFun hz χ
    have hc : ∑ j, (r j : ℂ) * (w χ j : ℂ) = (z χ : ℂ) := by exact_mod_cast hr
    change χ.val (Multiplicative.ofAdd (realUnitTorus r)) = 1
    rw [hw, ← Finset.sum_mul, hc]
    exact Complex.exp_eq_one_iff.mpr ⟨z χ,rfl⟩
  have heq : R t = R 1 := (jointLabels_detect_identity R hs t h1).trans (map_one R).symm
  have hzero : realUnitTorus r = 0 := congrArg Multiplicative.toAdd (hR heq)
  intro j
  have hj := congrFun hzero j
  change ((r j : ℝ) : AddCircle (1 : ℝ)) = 0 at hj
  rw [AddCircle.coe_eq_zero_iff] at hj
  obtain ⟨k,hk⟩ := hj
  exact ⟨k, by simpa only [zsmul_eq_mul, mul_one] using hk.symm⟩

theorem faithful_weightMap_realEquiv_integerInverse [Finite I]
    (hR : Function.Injective R)
    (hs : (⨆ χ : Multiplicative (UnitTorus n) → ℂ, ⨅ t, eigenspace (R t) (χ t)) = ⊤)
    (w : I → Fin n → ℤ)
    (hw : ∀ (χ : I) (r : Fin n → ℝ),
       χ.val (Multiplicative.ofAdd (realUnitTorus r)) =
          Complex.exp (∑ j, (r j : ℂ) * (w χ j : ℂ) * (2 * Real.pi * Complex.I)))
    (hrank : Nat.card I = n) :
    ∃ B : (Fin n → ℝ) ≃ₗ[ℝ] (I → ℝ),
       B.toLinearMap = realWeightMap w ∧
       ∀ (z : I → ℤ) (j : Fin n), ∃ k : ℤ,
         B.symm (fun χ => (z χ : ℝ)) j = (k : ℝ) := by
  classical
  letI := Fintype.ofFinite I
  have hdim : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ (I → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, ← Nat.card_eq_fintype_card, hrank]
  have hinj := faithful_weightMap_injective R hR hs w hw
  have hsurj : Function.Surjective (realWeightMap w) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let B := LinearEquiv.ofBijective (realWeightMap w) ⟨hinj,hsurj⟩
  refine ⟨B,rfl,?_⟩
  intro z j
  exact faithful_weightMap_integer_preimage R hR hs w hw _ z (B.apply_symm_apply _) j
end Abstract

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

/-- In the matched dimension, the actual faithful tangent weight matrix
is a real equivalence and its inverse takes every integer vector to an
integer vector. -/
theorem torusFixedPointRepresentation_integralWeightInverse
    (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2))
    (ω' : Smooth.SymplecticForm E M)
    (hw : ∀ t : Multiplicative (UnitTorus n),
      Smooth.Form.pullback (fun y : M => t • y) ω'.form = ω'.form)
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
          ∃ B : (Fin n → ℝ) ≃ₗ[ℝ] (nonzeroJointScalarLabels R → ℝ),
            B.toLinearMap = realWeightMap w ∧
            ∀ (z : nonzeroJointScalarLabels R → ℤ) (j : Fin n),
              ∃ k : ℤ, B.symm (fun χ => (z χ : ℝ)) j = (k : ℝ) := by
  classical
  obtain ⟨K,hK,R,hread,hs,hfin,hupper,hwts⟩ :=
    torusFixedPointRepresentation_finiteIntegerWeights x hx h ω' hw
  letI : Module ℂ E := polarComplexModule K hK
  letI : FiniteDimensional ℂ E := polarComplex_finite K hK
  letI : IsScalarTower ℝ ℂ E := polarComplex_scalarTower K hK
  letI : Finite (nonzeroJointScalarLabels R) := hfin
  letI : IsManifold MI 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hinj : Function.Injective R := by
    intro s t he
    apply torusFixedPointRepresentation_injective x hx h
    ext v
    rw [← hread, ← hread, he]
  have hdim : Module.finrank ℂ E = n := by
    have hf := Module.finrank_mul_finrank ℝ ℂ E
    rw [Complex.finrank_real_complex, hd] at hf
    omega
  choose w hsact using hwts
  have hlower := faithful_weightCount_ge R hinj hs w hsact
  have heq : Nat.card (nonzeroJointScalarLabels R) = n :=
    le_antisymm (hupper.trans_eq hdim) hlower
  exact ⟨K,hK,R,hread,heq,w,hsact,faithful_weightMap_realEquiv_integerInverse R hinj hs w hsact heq⟩
end Native
end CannasHarness.NativeDelzant
