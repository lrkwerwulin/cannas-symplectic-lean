import CannasHarness.Chapter18ActualDiscretePeriodFloorProjection
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod

/-! Given fully classified transverse periods, their standard integer
basis has actual original lifts. A real linear shear after those
lifts gives exact integral coordinates also in the original shortest
direction. No basis of the full original subgroup is postulated. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8600000
noncomputable section
open Set Function Topology
open scoped BigOperators
namespace CannasHarness.Smooth.Ch18NativePeriodLattice

abbrev RealPeriodBlock (k : ℕ) := Fin k → ℝ
abbrev IntPeriodBlock (k : ℕ) := Fin k → ℤ
abbrev box (k l : ℕ) := RealPeriodBlock k × RealPeriodBlock l

def castBlock {k : ℕ} (z : IntPeriodBlock k) : RealPeriodBlock k := fun i => (z i : ℝ)

def IsIntegerBlock {k l : ℕ} (x : box k l) : Prop :=
  ∃ z : IntPeriodBlock k, x = (castBlock z,0)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def RealPeriodCoordinates (Γ : AddSubgroup V) {k l : ℕ} (L : V ≃ₗ[ℝ] box k l) : Prop :=
  ∀ x : V, x ∈ Γ ↔ IsIntegerBlock (L x)

theorem standardBlock_basis_isInteger {k l : ℕ} (i : Fin k) :
    IsIntegerBlock ((Pi.basisFun ℝ (Fin k)) i,(0 : RealPeriodBlock l)) := by
  classical
  refine ⟨Pi.single i (1:ℤ),Prod.ext ?_ rfl⟩
  funext j
  rw [Pi.basisFun_apply]
  change (Pi.single i (1:ℝ) : RealPeriodBlock k) j = ((Pi.single i (1:ℤ) : IntPeriodBlock k) j : ℝ)
  by_cases hj : j=i
  · subst j
    simp only [Pi.single_eq_same,Int.cast_one]
  · simp only [Pi.single_eq_of_ne hj,Int.cast_zero]

def extendPeriodLifts {k : ℕ} (v : Fin k → V) : RealPeriodBlock k →ₗ[ℝ] V :=
  (Pi.basisFun ℝ (Fin k)).constr ℝ v

theorem extendPeriodLifts_basis {k : ℕ} (v : Fin k → V) (i : Fin k) :
    extendPeriodLifts v ((Pi.basisFun ℝ (Fin k)) i) = v i :=
  (Pi.basisFun ℝ (Fin k)).constr_basis ℝ v i

theorem extendPeriodLifts_integer_mem {k : ℕ} (Γ : AddSubgroup V)
    (v : Fin k → V) (hv : ∀ i, v i ∈ Γ) (z : IntPeriodBlock k) :
    extendPeriodLifts v (castBlock z) ∈ Γ := by
  classical
  unfold extendPeriodLifts
  rw [(Pi.basisFun ℝ (Fin k)).constr_apply_fintype ℝ]
  simp only [Module.Basis.equivFun_apply,Pi.basisFun_repr,castBlock,Int.cast_smul_eq_zsmul ℝ]
  exact Γ.sum_mem (fun i _ => Γ.zsmul_mem (hv i) (z i))

variable (γ : V) (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ γ = 1)

def transverseLineCoordinates : V ≃ₗ[ℝ] (ℝ × ℓ.ker) where
  toFun x := (ℓ x,transverseProj γ ℓ hℓ x)
  invFun y := y.2.val + y.1 • γ
  left_inv x := by
    change (transverseProj γ ℓ hℓ x).val + ℓ x • γ = x
    rw [transverseProj_val,sub_add_cancel]
  right_inv y := by
    obtain ⟨a,w⟩ := y
    have hW : ℓ w.val = 0 := w.property
    apply Prod.ext
    · change ℓ (w.val + a • γ) = a
      rw [map_add,map_smul,hℓ,smul_eq_mul,mul_one,hW,zero_add]
    · change transverseProj γ ℓ hℓ (w.val + a • γ) = w
      rw [map_add,map_smul,transverseProj_generator,smul_zero,add_zero,transverseProj_section]
  map_add' x y := by
    change (ℓ (x+y),transverseProj γ ℓ hℓ (x+y)) =
      (ℓ x + ℓ y,transverseProj γ ℓ hℓ x + transverseProj γ ℓ hℓ y)
    rw [map_add,map_add]
  map_smul' a x := by
    change (ℓ (a • x),transverseProj γ ℓ hℓ (a • x)) =
      (a • ℓ x,a • transverseProj γ ℓ hℓ x)
    rw [map_smul,map_smul]

def periodCoordinateShear {k l : ℕ} (a : RealPeriodBlock k →ₗ[ℝ] ℝ) :
    (ℝ × box k l) ≃ₗ[ℝ] (ℝ × box k l) where
  toFun z := (z.1 - a z.2.1,z.2)
  invFun z := (z.1 + a z.2.1,z.2)
  left_inv z := Prod.ext (sub_add_cancel _ _) rfl
  right_inv z := Prod.ext (add_sub_cancel_right _ _) rfl
  map_add' x y := by
    apply Prod.ext
    · change x.1+y.1-a (x.2.1+y.2.1) = x.1-a x.2.1+(y.1-a y.2.1)
      rw [map_add]
      abel
    · rfl
  map_smul' r x := by
    apply Prod.ext
    · change r * x.1 - a (r • x.2.1) = r * (x.1 - a x.2.1)
      rw [map_smul,smul_eq_mul,mul_sub]
    · rfl

def prependPeriodBlock (k l : ℕ) :
    (ℝ × box k l) ≃ₗ[ℝ] box (k+1) l :=
  (LinearEquiv.prodAssoc ℝ ℝ (RealPeriodBlock k) (RealPeriodBlock l)).symm.trans
    ((Fin.consLinearEquiv ℝ (fun _ : Fin k.succ => ℝ)).prodCongr
      (LinearEquiv.refl ℝ (RealPeriodBlock l)))

theorem prependPeriodBlock_integer_iff {k l : ℕ} (r : ℝ) (w : box k l) :
    IsIntegerBlock (prependPeriodBlock k l (r,w)) ↔
      (∃ m : ℤ, r = (m : ℝ)) ∧ IsIntegerBlock w := by
  constructor
  · rintro ⟨d,hd⟩
    have hdF := congrArg Prod.fst hd
    have hdL := congrArg Prod.snd hd
    change Fin.cons r w.1 = castBlock d at hdF
    change w.2 = 0 at hdL
    refine ⟨⟨d 0,?_⟩,⟨fun i => d i.succ,Prod.ext ?_ hdL⟩⟩
    · exact congrFun hdF 0
    · funext i
      exact congrFun hdF i.succ
  · rintro ⟨⟨m,hm⟩,⟨z,hz⟩⟩
    have hzS : w.2 = 0 := congrArg Prod.snd hz
    refine ⟨Fin.cons m z,Prod.ext ?_ ?_⟩
    · change Fin.cons r w.1 = castBlock (Fin.cons m z)
      funext i
      cases i using Fin.cases with
      | zero => exact hm
      | succ j => exact congrFun (congrArg Prod.fst hz) j
    · exact hzS

/-- Relative to the already classified transverse subgroup, construct
actual original lifts of each coordinate integral generator and a
linear change sending the full original group exactly to the integer
block. A lift is never supplied as an extra condition. -/
theorem classify_from_transverse {k l : ℕ} (Γ : AddSubgroup V) (hγ : γ ∈ Γ) (hγ0 : γ ≠ 0)
    (hs : ∀ x : V, x ∈ Γ → x ≠ 0 → ‖γ‖ ≤ ‖x‖)
    (L : ℓ.ker ≃ₗ[ℝ] box k l)
    (hL : RealPeriodCoordinates (projectedGroup γ ℓ hℓ Γ) L) :
    ∃ A : V ≃ₗ[ℝ] box (k+1) l, RealPeriodCoordinates Γ A := by
  classical
  let b := Pi.basisFun ℝ (Fin k)
  let w (i : Fin k) := L.symm (b i,0)
  have hw (i : Fin k) : w i ∈ projectedGroup γ ℓ hℓ Γ := by
    apply (hL (w i)).mpr
    change IsIntegerBlock (L (L.symm (b i,0)))
    rw [L.apply_symm_apply]
    exact standardBlock_basis_isInteger i
  choose v hv hvp using (fun i => (mem_projectedGroup γ ℓ hℓ Γ (w i)).mp (hw i))
  let J := extendPeriodLifts v
  let P := transverseProj γ ℓ hℓ
  let inc := LinearMap.inl ℝ (RealPeriodBlock k) (RealPeriodBlock l)
  have hComp : P.toLinearMap.comp J = L.symm.toLinearMap.comp inc := by
    apply b.ext
    intro i
    change P (J (b i)) = L.symm (b i,0)
    rw [show J (b i) = v i from extendPeriodLifts_basis v i]
    exact hvp i
  have hJ (a : RealPeriodBlock k) : P (J a) = L.symm (a,0) :=
    DFunLike.congr_fun hComp a
  let A' : V ≃ₗ[ℝ] (ℝ × box k l) :=
    ((transverseLineCoordinates γ ℓ hℓ).trans
      ((LinearEquiv.refl ℝ ℝ).prodCongr L)).trans
      (periodCoordinateShear (ℓ.toLinearMap.comp J))
  let A := A'.trans (prependPeriodBlock k l)
  refine ⟨A,?_⟩
  intro x
  let a := (L (P x)).1
  let r := ℓ x - ℓ (J a)
  change x ∈ Γ ↔ IsIntegerBlock (prependPeriodBlock k l (r,L (P x)))
  rw [prependPeriodBlock_integer_iff]
  constructor
  · intro hx
    have hPx : P x ∈ projectedGroup γ ℓ hℓ Γ :=
      (mem_projectedGroup γ ℓ hℓ Γ (P x)).mpr ⟨x,hx,rfl⟩
    have hI := (hL (P x)).mp hPx
    obtain ⟨z,hz⟩ := hI
    have he : a = castBlock z := congrArg Prod.fst hz
    have hJa : J a ∈ Γ := he ▸ extendPeriodLifts_integer_mem Γ v hv z
    have hP : P (x-J a) = 0 := by
      rw [map_sub,hJ,he,←hz,L.symm_apply_apply,sub_self]
    obtain ⟨m,hm⟩ :=
      (transverse_kernel_integer γ ℓ hℓ Γ hγ hγ0 hs (x-J a) (Γ.sub_mem hx hJa)).mp hP
    refine ⟨⟨m,?_⟩,⟨z,hz⟩⟩
    change ℓ x-ℓ (J a) = (m:ℝ)
    rw [←map_sub,hm,map_zsmul,hℓ,zsmul_one]
  · rintro ⟨⟨m,hm⟩,⟨z,hz⟩⟩
    have he : a = castBlock z := congrArg Prod.fst hz
    have hJa : J a ∈ Γ := he ▸ extendPeriodLifts_integer_mem Γ v hv z
    have hP : P (x-J a) = 0 := by
      rw [map_sub,hJ,he,←hz,L.symm_apply_apply,sub_self]
    have hp' : x-J a = ℓ (x-J a) • γ := (transverseProj_eq_zero_iff γ ℓ hℓ _).mp hP
    have hℓ' : ℓ (x-J a) = (m:ℝ) := by rw [map_sub]; exact hm
    rw [hℓ',Int.cast_smul_eq_zsmul ℝ] at hp'
    have hEq : x = m • γ + J a := (sub_eq_iff_eq_add).mp hp'
    rw [hEq]
    exact Γ.add_mem (Γ.zsmul_mem hγ m) hJa

#print axioms extendPeriodLifts_integer_mem
#print axioms transverseLineCoordinates
#print axioms prependPeriodBlock_integer_iff
#print axioms classify_from_transverse
end CannasHarness.Smooth.Ch18NativePeriodLattice
