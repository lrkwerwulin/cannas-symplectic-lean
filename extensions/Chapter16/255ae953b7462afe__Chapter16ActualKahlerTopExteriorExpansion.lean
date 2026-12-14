import CannasHarness.Chapter16ActualKahlerPairedAntisymmetrization

/-! The factorial comes from assignments of actual covector pairs:
every assignment with a repeated pair dies by repeated columns, while
each permutation of pairs is even. No Pfaffian square or sign choice. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

noncomputable section
open Set Function Equiv Matrix
open scoped BigOperators Matrix Manifold ContDiff

namespace CannasHarness.Ch16KahlerTop
open Chapter14ActualComplexification Ch17ActualKahlerChart Ch17ActualKahlerProduct

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
local notation "Slots" => KahlerPairSlots n

theorem kahlerPairedTensor_sum_assignments (b : Fin n → ActualAltTwo W) :
    kahlerPairedTensor (fun _ : Fin n => altTwoPair (∑ j, b j)) =
      ∑ f : Fin n → Fin n, kahlerPairedTensor (fun i => altTwoPair (b (f i))) := by
  apply MultilinearMap.ext
  intro v
  simp only [kahlerPairedTensor_apply,altTwoPair_apply,altTwo_eval_sum,MultilinearMap.sum_apply]
  exact Fintype.prod_sum _

theorem kahler_repeated_pair_det_zero (p q : Fin n → W →ₗ[ℂ] ℂ) (f : Fin n → Fin n)
    (hf : ¬ Injective f) : cxDetWedge (kahlerInterleavedCovectors (p ∘ f) (q ∘ f)) = 0 := by
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i ≠ j ∧ f i = f j := by
    by_contra! h
    exact hf (fun i j e => by
      by_contra hh
      exact h i j hh e)
  apply AlternatingMap.ext
  intro v
  rw [cx_det_wedge_apply,AlternatingMap.zero_apply]
  apply Matrix.det_zero_of_column_eq (show (i,false) ≠ (j,false) from
    fun h => hij (congrArg Prod.fst h))
  intro k
  simp [cxCovectorMatrix,kahlerInterleavedCovectors,he]

theorem kahler_whole_pair_permutation_even (p : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (Equiv.prodCongr p (Equiv.refl Bool)) = 1 := by
  change Equiv.Perm.sign (Equiv.prodCongrLeft (fun _ : Bool => p)) = 1
  rw [Equiv.Perm.sign_prodCongrLeft,Fintype.prod_bool,Int.units_mul_self]

theorem kahler_same_pair_det_of_injective (p q : Fin n → W →ₗ[ℂ] ℂ)
    (f : Fin n → Fin n) (hf : Injective f) :
    cxDetWedge (kahlerInterleavedCovectors (p ∘ f) (q ∘ f)) =
      cxDetWedge (kahlerInterleavedCovectors p q) := by
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let E := Equiv.prodCongr e (Equiv.refl Bool)
  have hCov : kahlerInterleavedCovectors (p ∘ f) (q ∘ f) =
      kahlerInterleavedCovectors p q ∘ E := by
    funext s
    obtain ⟨j,d⟩ := s
    cases d <;> rfl
  have hSign : Equiv.Perm.sign E.symm = 1 := by
    change Equiv.Perm.sign E⁻¹ = 1
    rw [map_inv,kahler_whole_pair_permutation_even e,inv_one]
  rw [hCov]
  have h := kahler_det_wedge_reindex (kahlerInterleavedCovectors p q) E.symm
  rw [AlternatingMap.domDomCongr_perm,hSign,one_smul,Equiv.symm_symm] at h
  exact h.symm

theorem kahler_injective_assignment_count (n : ℕ) :
    Fintype.card {f : Fin n → Fin n // Injective f} = Nat.factorial n := by
  classical
  let e : Equiv.Perm (Fin n) ≃ {f : Fin n → Fin n // Injective f} :=
    { toFun := fun p => ⟨p,p.injective⟩
      invFun := fun f => Equiv.ofBijective f.val (Finite.injective_iff_bijective.mp f.property)
      left_inv := fun p => Equiv.ext (fun _ => rfl)
      right_inv := fun f => Subtype.ext rfl }
  rw [← Fintype.card_congr e,Fintype.card_perm,Fintype.card_fin]

theorem kahlerPairedWedgePower_sum_pairs (p q : Fin n → W →ₗ[ℂ] ℂ) :
    kahlerPairedWedgePower n (∑ j, altTwoCovectorWedge (p j) (q j)) =
      (Nat.factorial n : ℂ) • cxDetWedge (kahlerInterleavedCovectors p q) := by
  classical
  let A := cxDetWedge (kahlerInterleavedCovectors p q)
  have hAlt (f : Fin n → Fin n) :
      (kahlerPairedTensor (fun i => altTwoPair (altTwoCovectorWedge (p (f i)) (q (f i))))).alternatization =
        (2:ℂ)^n • cxDetWedge (kahlerInterleavedCovectors (p ∘ f) (q ∘ f)) :=
    kahlerAlternatize_decomposable_pairs (p ∘ f) (q ∘ f)
  have hLabel (f : Fin n → Fin n) :
      cxDetWedge (kahlerInterleavedCovectors (p ∘ f) (q ∘ f)) =
        if Injective f then A else 0 := by
    split
    · exact kahler_same_pair_det_of_injective p q f ‹_›
    · exact kahler_repeated_pair_det_zero p q f ‹_›
  unfold kahlerPairedWedgePower
  rw [kahlerPairedTensor_sum_assignments,map_sum]
  simp only [hAlt]
  rw [← Finset.smul_sum,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)),one_smul]
  simp only [hLabel]
  rw [← Finset.sum_filter,Finset.sum_const,← Fintype.card_subtype,kahler_injective_assignment_count,
    Nat.cast_smul_eq_nsmul]

theorem kahlerWeightedCovector_eval (q : Fin n → W →ₗ[ℂ] ℂ) (h : Fin n → ℂ) (x : W) :
    (∑ k, h k • q k) x = ∑ k, h k * q k x := by
  let ev : (W →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact map_sum ev (fun k => h k • q k) Finset.univ

theorem kahler_covector_wedge_weight_sum (p : W →ₗ[ℂ] ℂ) (q : Fin n → W →ₗ[ℂ] ℂ)
    (h : Fin n → ℂ) :
    altTwoCovectorWedge p (∑ k, h k • q k) =
      ∑ k, h k • altTwoCovectorWedge p (q k) := by
  apply altTwo_ext
  intro u v
  simp only [altTwo_covector_wedge_eval,altTwo_eval_sum,altTwo_eval_form_smul,kahlerWeightedCovector_eval,
    Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]
  congr 1 <;> (apply Finset.sum_congr rfl; intro k _; ring)

section Native

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
local notation "V" => KahlerCoord n

def kahlerTopDz (j : Fin n) : TensorDual V :=
  cxNativeCotangentCompare V (nativeKahlerDz j : NativeComplexCotangent V)

def kahlerTopDbar (k : Fin n) : TensorDual V :=
  cxNativeCotangentCompare V (nativeKahlerDzbar k : NativeComplexCotangent V)

def kahlerTopWeightedDbar (H : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    TensorDual V :=
  ∑ k, H j k • kahlerTopDbar k

def nativeKahlerTrueTopExterior (K : NativeKahlerTensor V M) (a : M) (z : V) :
    KahlerTopAlt n (Cx V) :=
  kahlerPairedWedgePower n (nativeBookKahlerComplexification K a z)

theorem nativeKahlerTrueTopExterior_weighted_det (K : NativeKahlerTensor V M) (a : M) (z : V) :
    nativeKahlerTrueTopExterior K a z =
      ((Nat.factorial n : ℂ) * (Complex.I / 2)^n) •
        cxDetWedge (kahlerInterleavedCovectors kahlerTopDz
          (kahlerTopWeightedDbar (nativeBookHermitian K a z))) := by
  let H := nativeBookHermitian K a z
  have h : nativeBookKahlerComplexification K a z =
      (Complex.I / 2) • ∑ j, altTwoCovectorWedge (kahlerTopDz j) (kahlerTopWeightedDbar H j) := by
    unfold nativeBookKahlerComplexification kahlerTopWeightedDbar
    simp only [kahler_covector_wedge_weight_sum,nativeKahlerCoordinateWedge,cxNativeWedge,
      kahlerTopDz,kahlerTopDbar,H]
  rw [nativeKahlerTrueTopExterior,h,kahlerPairedWedgePower_smul,kahlerPairedWedgePower_sum_pairs,
    smul_smul,mul_comm ((Complex.I / 2)^n)]

end Native

#print axioms kahlerPairedTensor_sum_assignments
#print axioms kahler_repeated_pair_det_zero
#print axioms kahler_whole_pair_permutation_even
#print axioms kahler_same_pair_det_of_injective
#print axioms kahler_injective_assignment_count
#print axioms kahlerPairedWedgePower_sum_pairs
#print axioms kahlerWeightedCovector_eval
#print axioms kahler_covector_wedge_weight_sum
#print axioms nativeKahlerTrueTopExterior_weighted_det

end CannasHarness.Ch16KahlerTop
