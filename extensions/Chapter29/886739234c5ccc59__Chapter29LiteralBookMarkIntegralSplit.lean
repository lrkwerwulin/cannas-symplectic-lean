import CannasHarness.Chapter29LiteralBookMarkActiveSlot

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section

open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookMarkIntegralSplit
open CannasHarness.Chapter29LiteralBookMarkActiveSlot

variable {K F U J : Type} [Fintype U] [Fintype J]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)
local notation "A" => literalBookMarkActiveLabel normal bound rows q
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "eA" => literalBookMarkActiveSlotEquiv normal bound rows q B idx hIdx hRow hActive hCover

include B hIdx hRow hActive hCover

/-- The original integer lattice splits into coefficients on the
literal active labels and the very same complement slots of B. -/
def literalBookMarkCoefficientSplit : (K → ℤ) ≃ₗ[ℤ] (A → ℤ) × (J → ℤ) := by
  let e : U ≃ A := eA
  let C : (U → ℤ) ≃ₗ[ℤ] (A → ℤ) :=
    LinearEquiv.piCongrLeft' ℤ (fun _ : U ↦ ℤ) e
  let D : ((U → ℤ) × (J → ℤ)) ≃ₗ[ℤ] ((A → ℤ) × (J → ℤ)) :=
    C.prodCongr (LinearEquiv.refl ℤ (J → ℤ))
  exact B.equivFun.trans ((LinearEquiv.sumArrowLequivProdArrow U J ℤ ℤ).trans D)

local notation "S" => literalBookMarkCoefficientSplit normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookMarkCoefficientSplit_fst (x : (K → ℤ)) (a : A) :
    (S x).1 a = B.equivFun x (Sum.inl ((eA).symm a)) := rfl

theorem literalBookMarkCoefficientSplit_snd (x : (K → ℤ)) (j : J) :
    (S x).2 j = B.equivFun x (Sum.inr j) := rfl

theorem literalBookMarkCoefficientSplit_symm (f : A → ℤ) (g : J → ℤ) :
    (S).symm (f,g) = B.equivFun.symm (Sum.elim (fun i ↦ f (eA i)) g) := by
  apply (S).injective
  rw [(S).apply_symm_apply]
  apply Prod.ext
  · funext a
    change f a = _
    rw [literalBookMarkCoefficientSplit_fst,B.equivFun.apply_symm_apply,
      Sum.elim_inl,(eA).apply_symm_apply]
  · funext j
    change g j = _
    rw [literalBookMarkCoefficientSplit_snd,B.equivFun.apply_symm_apply,Sum.elim_inr]

theorem literalBookMarkCoefficientSplit_normal_one (a : A) :
    (S (normal a.val.val)).1 a = 1 := by
  classical
  rw [literalBookMarkCoefficientSplit_fst,
    ← literalBookMarkActiveSlotEquiv_normal normal bound rows q B idx hIdx hRow hActive hCover a]
  simp [Basis.equivFun_self]

theorem literalBookMarkCoefficientSplit_normal_other (a r : A) (h : r ≠ a) :
    (S (normal r.val.val)).1 a = 0 := by
  classical
  have hne : Sum.inl ((eA).symm r) ≠ (Sum.inl ((eA).symm a) : U ⊕ J) := by
    intro he
    exact h ((eA).symm.injective (Sum.inl.inj he))
  rw [literalBookMarkCoefficientSplit_fst,
    ← literalBookMarkActiveSlotEquiv_normal normal bound rows q B idx hIdx hRow hActive hCover r]
  simp [Basis.equivFun_self,hne]

theorem literalBookMarkCoefficientSplit_normal_complement (a : A) (j : J) :
    (S (normal a.val.val)).2 j = 0 := by
  classical
  rw [literalBookMarkCoefficientSplit_snd,
    ← literalBookMarkActiveSlotEquiv_normal normal bound rows q B idx hIdx hRow hActive hCover a]
  simp [Basis.equivFun_self]

/-- Actual inclusion of the integer combination of active normals.
No splitting of the real torus, or separate assumption of saturation,
is used in defining it. -/
def literalBookMarkActiveNormalMap : (A → ℤ) →ₗ[ℤ] (K → ℤ) :=
  (S).symm.toLinearMap.comp (LinearMap.inl ℤ (A → ℤ) (J → ℤ))

local notation "N" => literalBookMarkActiveNormalMap normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookMarkActiveNormalMap_coefficients (f : A → ℤ) : S (N f) = (f,0) :=
  (S).apply_symm_apply (f,0)

theorem literalBookMarkActiveNormalMap_formula (f : A → ℤ) :
    N f = ∑ i : U, f (eA i) • normal (idx i) := by
  change (S).symm (f,0) = _
  rw [literalBookMarkCoefficientSplit_symm,Basis.equivFun_symm_apply,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero]
  exact Finset.sum_congr rfl (fun i _ ↦ congrArg (fun z : (K → ℤ) ↦ f (eA i) • z) (hRow i))

theorem literalBookMarkActiveNormalMap_mem_range (x : (K → ℤ)) :
    x ∈ (N).range ↔ (S x).2 = 0 := by
  constructor
  · rintro ⟨f,rfl⟩
    rw [literalBookMarkActiveNormalMap_coefficients]
  · intro h
    refine ⟨(S x).1,(S).injective ?_⟩
    rw [literalBookMarkActiveNormalMap_coefficients]
    exact Prod.ext rfl h.symm

/-- The integer span of these actual labelled normal rows is
saturated in the unchanged ambient period lattice. -/
theorem literalBookMarkActiveNormalMap_saturated (x : (K → ℤ)) (k : ℤ) (hk : k ≠ 0) :
    k • x ∈ (N).range ↔ x ∈ (N).range := by
  rw [literalBookMarkActiveNormalMap_mem_range,literalBookMarkActiveNormalMap_mem_range,map_smul]
  change k • (S x).2 = 0 ↔ (S x).2 = 0
  constructor
  · intro h
    funext j
    have hj := congrFun h j
    change k * (S x).2 j = 0 at hj
    exact (mul_eq_zero.mp hj).resolve_left hk
  · intro h
    rw [h,smul_zero]

/-- The same first projection yields the literal dot-product row
readouts required by the §29 reduction. These are simultaneous on all
active labels, not merely independent primitive individual rows. -/
theorem literalBookMark_exists_integer_readout [Fintype K] (a : A) :
    ∃ d : K → ℤ,
      (∑ k, d k * normal a.val.val k) = 1 ∧
      ∀ r : A, r ≠ a → (∑ k, d k * normal r.val.val k) = 0 := by
  classical
  let l : (A → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj a
  let p : ((A → ℤ) × (J → ℤ)) →ₗ[ℤ] (A → ℤ) := LinearMap.fst ℤ (A → ℤ) (J → ℤ)
  let f : (K → ℤ) →ₗ[ℤ] ℤ := l.comp (p.comp (S).toLinearMap)
  let F := LinearEquiv.piRing ℤ ℤ K ℤ
  let d := F f
  have hf (v : (K → ℤ)) : (∑ k, d k * v k) = f v := by
    have h := DFunLike.congr_fun (F.symm_apply_apply f) v
    change (LinearEquiv.piRing ℤ ℤ K ℤ).symm d v = f v at h
    rw [LinearEquiv.piRing_symm_apply] at h
    simpa only [smul_eq_mul,mul_comm] using h
  refine ⟨d,?_,?_⟩
  · rw [hf]
    exact literalBookMarkCoefficientSplit_normal_one normal bound rows q B idx hIdx hRow hActive hCover a
  · intro r hr
    rw [hf]
    exact literalBookMarkCoefficientSplit_normal_other normal bound rows q B idx hIdx hRow hActive hCover a r hr

#print axioms literalBookMarkCoefficientSplit
#print axioms literalBookMarkCoefficientSplit_fst
#print axioms literalBookMarkCoefficientSplit_snd
#print axioms literalBookMarkCoefficientSplit_symm
#print axioms literalBookMarkCoefficientSplit_normal_one
#print axioms literalBookMarkCoefficientSplit_normal_other
#print axioms literalBookMarkCoefficientSplit_normal_complement
#print axioms literalBookMarkActiveNormalMap_coefficients
#print axioms literalBookMarkActiveNormalMap_formula
#print axioms literalBookMarkActiveNormalMap_mem_range
#print axioms literalBookMarkActiveNormalMap_saturated
#print axioms literalBookMark_exists_integer_readout
end CannasHarness.Chapter29LiteralBookMarkIntegralSplit
