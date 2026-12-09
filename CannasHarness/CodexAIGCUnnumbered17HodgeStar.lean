import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Orientation

/-! Cannas da Silva §17.1, PDF106:b006 (printed 98). Pointwise
Hodge star on the actual graded pieces of Mathlib's exterior algebra. -/

set_option autoImplicit false
noncomputable section

open Module Set
open scoped BigOperators

namespace CannasHarness.Smooth.Ch17HodgeStar

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {n k l : ℕ}

abbrev Wedge (q : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] := ⋀[ℝ]^q V
abbrev Index (n q : ℕ) := Set.powersetCard (Fin n) q

/-- Increasing complements in the actual exterior-power basis. -/
def complement (h : k+l=n) : Index n k ≃ Index n l :=
  Set.powersetCard.compl (by simpa only [Fintype.card_fin] using (Nat.add_comm l k).trans h)

@[simp]
theorem complement_reverse (h : k+l=n) (s : Index n k) :
    complement ((Nat.add_comm l k).trans h) (complement h s) = s := by
  apply Subtype.ext
  exact compl_compl _

private theorem disjoint_complement (h : k+l=n) (s : Index n k) :
    Disjoint s.val (complement h s).val := by
  change Disjoint s.val s.valᶜ
  exact disjoint_compl_right

/-- The sign of the permutation sorting the increasing first block followed
by its increasing complementary block. This is the actual orientation sign
in Mathlib's exterior product theorem. -/
def shuffleSign (h : k+l=n) (s : Index n k) : ℝ :=
  (((Set.powersetCard.permOfDisjoint (disjoint_complement h s)).sign : ℤˣ) : ℤ)

private theorem signedScalar_smul (a : ℤˣ) (v : ExteriorAlgebra ℝ V) :
    ((a : ℤ) : ℝ) • v = a • v := by
  rw [Int.cast_smul_eq_zsmul]
  rfl

theorem shuffleSign_sq (h : k+l=n) (s : Index n k) : shuffleSign h s ^ 2 = 1 := by
  unfold shuffleSign
  rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint (disjoint_complement h s)).sign with H|H
  · rw [H]
    norm_num
  · rw [H]
    norm_num

/-- Pointwise star, extended linearly from actual sorted exterior wedges in
the supplied positively oriented orthonormal frame. The algebraic
construction is valid for any supplied ordered basis. -/
def hodgeStarBetween (b : Basis (Fin n) ℝ V) (h : k+l=n) : Wedge k V →ₗ[ℝ] Wedge l V :=
  (b.exteriorPower k).constr ℝ (fun s => shuffleSign h s • b.exteriorPower l (complement h s))

@[simp]
theorem hodgeStarBetween_basis (b : Basis (Fin n) ℝ V) (h : k+l=n) (s : Index n k) :
    hodgeStarBetween b h (b.exteriorPower k s) =
      shuffleSign h s • b.exteriorPower l (complement h s) :=
  (b.exteriorPower k).constr_basis ℝ _ _

def fullIndex (n : ℕ) : Index n n := ⟨Finset.univ, by simp⟩
def emptyIndex (n : ℕ) : Index n 0 := ⟨∅, by simp⟩

/-- The actual top exterior wedge, with the specified orientation. -/
def volumeWedge (b : Basis (Fin n) ℝ V) : Wedge n V :=
  b.exteriorPower n (fullIndex n)

/-- The actual scalar unit, presented in the degree-zero piece. -/
def unitWedge (b : Basis (Fin n) ℝ V) : Wedge 0 V :=
  b.exteriorPower 0 (emptyIndex n)

theorem unitWedge_coe (b : Basis (Fin n) ℝ V) :
    (unitWedge b : ExteriorAlgebra ℝ V) = 1 := by
  rw [unitWedge, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe]
  exact ExteriorAlgebra.ιMulti_zero_apply _

private theorem complement_empty (h : 0+n=n) : complement h (emptyIndex n) = fullIndex n := by
  apply Subtype.ext
  simp [emptyIndex, fullIndex, complement]

private theorem complement_full (h : n+0=n) : complement h (fullIndex n) = emptyIndex n := by
  apply Subtype.ext
  simp [emptyIndex, fullIndex, complement]

private theorem coe_volumeWedge_ne_zero (b : Basis (Fin n) ℝ V) :
    (volumeWedge b : ExteriorAlgebra ℝ V) ≠ 0 := by
  intro h
  exact (b.exteriorPower n).ne_zero _ (Subtype.ext h)

private theorem disjUnion_complement_full (h : k+l=n) (s : Index n k) :
    (Set.powersetCard.disjUnion (disjoint_complement h s)).val = Finset.univ := by
  change (s.val.disjUnion s.valᶜ disjoint_compl_right) = _
  rw [Finset.disjUnion_eq_union, Finset.union_compl]

/-- The unstarred forward ordered wedge, followed by its increasing complement,
is the genuine oriented top wedge times the shuffle sign. -/
theorem wedge_complement (b : Basis (Fin n) ℝ V) (h : k+l=n) (s : Index n k) :
    (b.exteriorPower k s : ExteriorAlgebra ℝ V) *
      (b.exteriorPower l (complement h s) : ExteriorAlgebra ℝ V) =
      shuffleSign h s • (volumeWedge b : ExteriorAlgebra ℝ V) := by
  rw [shuffleSign, signedScalar_smul]
  subst n
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe, volumeWedge]
  rw [ExteriorAlgebra.ιMulti_family_mul_of_disjoint _ _ _ _ (disjoint_complement rfl s)]
  have hd : Set.powersetCard.disjUnion (disjoint_complement rfl s) = fullIndex (k+l) :=
    Subtype.ext (disjUnion_complement_full rfl s)
  rw [hd]

private theorem generator_graded_comm (a : V) {q : ℕ} (v : Fin q → V) :
    ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ιMulti ℝ q v =
      ((-1 : ℝ)^q) • (ExteriorAlgebra.ιMulti ℝ q v * ExteriorAlgebra.ι ℝ a) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    let A := ExteriorAlgebra.ι ℝ a
    let B := ExteriorAlgebra.ι ℝ (v 0)
    let T := ExteriorAlgebra.ιMulti ℝ q (Matrix.vecTail v)
    have h : A * B = -(B * A) := by
      have H := (ExteriorAlgebra.ιMulti ℝ 2).map_swap ![v 0,a]
        (show (0 : Fin 2) ≠ 1 by decide)
      rw [show ![v 0,a] ∘ Equiv.swap (0 : Fin 2) 1 = ![a,v 0] by
        funext i; fin_cases i <;> rfl] at H
      simpa [A,B, Matrix.vecTail] using H
    have hT : A * T = ((-1 : ℝ)^q) • (T*A) := ih (Matrix.vecTail v)
    change A * (B*T) = ((-1 : ℝ)^(q+1)) • ((B*T)*A)
    calc
      A * (B*T) = - (B * (A*T)) := by rw [← mul_assoc, h, neg_mul, mul_assoc]
      _ = - (((-1 : ℝ)^q) • (B * (T*A))) := by rw [hT, Algebra.mul_smul_comm]
      _ = ((-1 : ℝ)^(q+1)) • ((B*T)*A) := by
        rw [mul_assoc, pow_succ, mul_comm _ (-1 : ℝ), mul_smul, neg_one_smul]

/-- Actual graded commutation of exterior monomials, not a rule assumed
for the complement indices. -/
theorem wedge_graded_comm (u : Fin k → V) (v : Fin l → V) :
    ExteriorAlgebra.ιMulti ℝ k u * ExteriorAlgebra.ιMulti ℝ l v =
      ((-1 : ℝ)^(k*l)) • (ExteriorAlgebra.ιMulti ℝ l v * ExteriorAlgebra.ιMulti ℝ k u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, ih (Matrix.vecTail u), Algebra.mul_smul_comm,
      ← mul_assoc (ExteriorAlgebra.ι ℝ (u 0)), generator_graded_comm (u 0) v,
      Algebra.smul_mul_assoc, smul_smul, mul_assoc, Nat.succ_mul, pow_add]

theorem shuffleSign_mul_complement (b : Basis (Fin n) ℝ V) (h : k+l=n) (s : Index n k) :
    shuffleSign h s * shuffleSign ((Nat.add_comm l k).trans h) (complement h s) =
      (-1 : ℝ)^(k*l) := by
  let h' : l+k=n := (Nat.add_comm l k).trans h
  have hf := wedge_complement b h s
  have hr := wedge_complement b h' (complement h s)
  rw [complement_reverse] at hr
  have hc : (b.exteriorPower k s : ExteriorAlgebra ℝ V) *
      (b.exteriorPower l (complement h s) : ExteriorAlgebra ℝ V) =
      ((-1 : ℝ)^(k*l)) •
        ((b.exteriorPower l (complement h s) : ExteriorAlgebra ℝ V) *
          (b.exteriorPower k s : ExteriorAlgebra ℝ V)) := by
    simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe,
      ExteriorAlgebra.ιMulti_family]
    exact wedge_graded_comm _ _
  rw [hf,hr,smul_smul] at hc
  have hs := smul_left_injective ℝ (coe_volumeWedge_ne_zero b) hc
  change shuffleSign h s * shuffleSign h' (complement h s) = _
  rw [hs, mul_assoc, ← sq, shuffleSign_sq, mul_one]

private theorem shuffleSign_empty (b : Basis (Fin n) ℝ V) (h : 0+n=n) :
    shuffleSign h (emptyIndex n) = 1 := by
  have hw := wedge_complement b h (emptyIndex n)
  rw [complement_empty] at hw
  change (unitWedge b : ExteriorAlgebra ℝ V) * (volumeWedge b : ExteriorAlgebra ℝ V) = _ at hw
  rw [unitWedge_coe, one_mul] at hw
  have hw' : (1 : ℝ) • (volumeWedge b : ExteriorAlgebra ℝ V) = _ :=
    (one_smul ℝ _).trans hw
  exact (smul_left_injective ℝ (coe_volumeWedge_ne_zero b) hw').symm

private theorem shuffleSign_full (b : Basis (Fin n) ℝ V) (h : n+0=n) :
    shuffleSign h (fullIndex n) = 1 := by
  have hw := wedge_complement b h (fullIndex n)
  rw [complement_full] at hw
  change (volumeWedge b : ExteriorAlgebra ℝ V) * (unitWedge b : ExteriorAlgebra ℝ V) = _ at hw
  rw [unitWedge_coe, mul_one] at hw
  have hw' : (1 : ℝ) • (volumeWedge b : ExteriorAlgebra ℝ V) = _ :=
    (one_smul ℝ _).trans hw
  exact (smul_left_injective ℝ (coe_volumeWedge_ne_zero b) hw').symm

theorem hodgeStar_unit (b : Basis (Fin n) ℝ V) :
    hodgeStarBetween b (Nat.zero_add n) (unitWedge b) = volumeWedge b := by
  rw [unitWedge, hodgeStarBetween_basis, shuffleSign_empty b, complement_empty, one_smul]
  rfl

theorem hodgeStar_volume (b : Basis (Fin n) ℝ V) :
    hodgeStarBetween b (Nat.add_zero n) (volumeWedge b) = unitWedge b := by
  rw [volumeWedge, hodgeStarBetween_basis, shuffleSign_full b, complement_full, one_smul]
  rfl

/-- The actual square on arbitrary exterior tensors, for complementary
degrees k and l. No positivity, basis restriction on x, or nonempty-degree
hypothesis is needed. -/
theorem hodgeStarBetween_square (b : Basis (Fin n) ℝ V) (h : k+l=n) :
    (hodgeStarBetween b ((Nat.add_comm l k).trans h)).comp (hodgeStarBetween b h) =
      ((-1 : ℝ)^(k*l)) • LinearMap.id := by
  apply (b.exteriorPower k).ext
  intro s
  rw [LinearMap.comp_apply, hodgeStarBetween_basis, map_smul, hodgeStarBetween_basis,
    smul_smul, complement_reverse, shuffleSign_mul_complement b]
  rfl

/-- Textbook indexing k ↦ n-k, without an implicit assumption k>0 or k<n. -/
def hodgeStar (b : Basis (Fin n) ℝ V) (hk : k ≤ n) : Wedge k V →ₗ[ℝ] Wedge (n-k) V :=
  hodgeStarBetween b (by omega)

theorem hodgeStar_square_on (b : Basis (Fin n) ℝ V) (hk : k ≤ n) (x : Wedge k V) :
    hodgeStarBetween b (show (n-k)+k=n by omega) (hodgeStar b hk x) =
      ((-1 : ℝ)^(k*(n-k))) • x :=
  LinearMap.congr_fun (hodgeStarBetween_square b (show k+(n-k)=n by omega)) x

#print axioms hodgeStarBetween_basis
#print axioms wedge_complement
#print axioms wedge_graded_comm
#print axioms hodgeStar_unit
#print axioms hodgeStar_volume
#print axioms hodgeStar_square_on


/-- The initial increasing block of a basis of length k+l. -/
def initialIndex (k l : ℕ) : Index (k+l) k :=
  Set.powersetCard.ofFinEmbEquiv (Fin.castAddOrderEmb l)

private theorem fullIndex_orderEmb (n : ℕ) :
    Set.powersetCard.ofFinEmbEquiv.symm (fullIndex n) = (OrderIso.refl (Fin n)).toOrderEmbedding := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact (Finset.orderEmbOfFin_unique' _ (fun _ => Finset.mem_univ _)).symm

private theorem complement_initialIndex (k l : ℕ) :
    complement (rfl : k+l=k+l) (initialIndex k l) =
      Set.powersetCard.ofFinEmbEquiv (Fin.natAddOrderEmb k) := by
  apply Subtype.ext
  ext i
  change i ∈ ((initialIndex k l).val)ᶜ ↔
    i ∈ (Set.powersetCard.ofFinEmbEquiv (Fin.natAddOrderEmb k : Fin l ↪o Fin (k+l))).val
  rw [Finset.mem_compl]
  change i ∉ initialIndex k l ↔ i ∈ Set.powersetCard.ofFinEmbEquiv (Fin.natAddOrderEmb k)
  unfold initialIndex
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
    Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  have hleft : i ∈ range (Fin.castAddOrderEmb l : Fin k ↪o Fin (k+l)) ↔ i.val < k := by
    constructor
    · rintro ⟨j,rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  have hright : i ∈ range (Fin.natAddOrderEmb k : Fin l ↪o Fin (k+l)) ↔ k ≤ i.val := by
    constructor
    · rintro ⟨j,rfl⟩
      change k ≤ k + j.val
      omega
    · intro hi
      exact ⟨⟨i.val-k, by have := i.isLt; omega⟩, Fin.ext (by change k+(i.val-k)=_; omega)⟩
  rw [hleft, hright, not_lt]

/-- The textbook third formula, with no sign for the ordered initial block. -/
theorem hodgeStar_initial (b : Basis (Fin (k+l)) ℝ V) :
    hodgeStarBetween b rfl (b.exteriorPower k (initialIndex k l)) =
      b.exteriorPower l (Set.powersetCard.ofFinEmbEquiv (Fin.natAddOrderEmb k)) := by
  have hw := wedge_complement b rfl (initialIndex k l)
  rw [complement_initialIndex] at hw
  have hr :
      (b.exteriorPower k (initialIndex k l) : ExteriorAlgebra ℝ V) *
        (b.exteriorPower l (Set.powersetCard.ofFinEmbEquiv (Fin.natAddOrderEmb k)) :
          ExteriorAlgebra ℝ V) = (volumeWedge b : ExteriorAlgebra ℝ V) := by
    simp only [volumeWedge, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe,
      ExteriorAlgebra.ιMulti_family, initialIndex, Equiv.symm_apply_apply,
      fullIndex_orderEmb, ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      rfl
    · intro j
      rw [Fin.append_right]
      rfl
  rw [hr] at hw
  have hw' : (1 : ℝ) • (volumeWedge b : ExteriorAlgebra ℝ V) = _ :=
    (one_smul ℝ _).trans hw
  have hsign := (smul_left_injective ℝ (coe_volumeWedge_ne_zero b) hw').symm
  rw [hodgeStarBetween_basis, hsign, one_smul, complement_initialIndex]

#print axioms hodgeStar_initial


/-- The induced pairing is the determinant pairing associated to the given
real bilinear metric. It makes no reference to the chosen ordered frame. -/
def exteriorPairing (g : V →ₗ[ℝ] Module.Dual ℝ V) (k : ℕ) :
    Wedge k V →ₗ[ℝ] Module.Dual ℝ (Wedge k V) :=
  (exteriorPower.pairingDual ℝ V k).comp (exteriorPower.map k g)

theorem exteriorPairing_decomposable (g : V →ₗ[ℝ] Module.Dual ℝ V)
    (u v : Fin k → V) :
    exteriorPairing g k (exteriorPower.ιMulti ℝ k u) (exteriorPower.ιMulti ℝ k v) =
    (Matrix.of fun i j => g (u j) (v i)).det := by
  simp [exteriorPairing]

private theorem exteriorPairing_basis (b : Basis (Fin n) ℝ V)
    (g : V →ₗ[ℝ] Module.Dual ℝ V) (hg : ∀ i, g (b i) = b.coord i) (s : Index n k) :
    exteriorPairing g k (b.exteriorPower k s) = (b.exteriorPower k).coord s := by
  rw [exteriorPairing, LinearMap.comp_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.basis_coord]
  have hg' : g ∘ b = b.coord := funext hg
  rw [hg']
  rfl

private theorem wedge_star_basis (b : Basis (Fin n) ℝ V)
    (h : k+l=n) (s t : Index n k) :
    (b.exteriorPower k s : ExteriorAlgebra ℝ V) *
      (hodgeStarBetween b h (b.exteriorPower k t) : ExteriorAlgebra ℝ V) =
      ((b.exteriorPower k).coord t (b.exteriorPower k s)) •
        (volumeWedge b : ExteriorAlgebra ℝ V) := by
  classical
  rw [hodgeStarBetween_basis]
  change (b.exteriorPower k s : ExteriorAlgebra ℝ V) *
    (shuffleSign h t • (b.exteriorPower l (complement h t) : ExteriorAlgebra ℝ V)) = _
  rw [Algebra.mul_smul_comm, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  by_cases he : s = t
  · subst t
    rw [if_pos rfl, wedge_complement, smul_smul, ← sq, shuffleSign_sq]
  · rw [if_neg he, zero_smul]
    have hn : ¬Disjoint s.val (complement h t).val := by
      intro hD
      apply he
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le _ (by simp)
      intro i hi
      by_contra hit
      exact Finset.disjoint_left.mp hD hi (Finset.mem_compl.mpr hit)
    simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe]
    rw [ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint _ _ _ _ hn, smul_zero]

private def wedgeStarPairMap (b : Basis (Fin n) ℝ V) (h : k+l=n) :
    Wedge k V →ₗ[ℝ] Wedge k V →ₗ[ℝ] ExteriorAlgebra ℝ V :=
  LinearMap.mk₂ ℝ
    (fun x y => (x : ExteriorAlgebra ℝ V) * (hodgeStarBetween b h y : ExteriorAlgebra ℝ V))
    (by intro x y z; exact add_mul _ _ _)
    (by intro r x y; exact Algebra.smul_mul_assoc _ _ _)
    (by intro x y z; rw [map_add]; exact mul_add _ _ _)
    (by intro r x y; rw [map_smul]; exact Algebra.mul_smul_comm _ _ _)

private def pairingVolumeMap (g : V →ₗ[ℝ] Module.Dual ℝ V) (vol : ExteriorAlgebra ℝ V) (k : ℕ) :
    Wedge k V →ₗ[ℝ] Wedge k V →ₗ[ℝ] ExteriorAlgebra ℝ V :=
  LinearMap.mk₂ ℝ
    (fun x y => exteriorPairing g k x y • vol)
    (by intro x y z; rw [map_add]; exact add_smul _ _ _)
    (by intro r x y; rw [map_smul]; exact mul_smul _ _ _)
    (by intro x y z; rw [map_add,add_smul])
    (by intro r x y; rw [map_smul,smul_eq_mul,mul_smul])

/-- Actual wedge characterization in terms of the intrinsic determinant
pairing and the supplied unit volume. The condition hg is exactly the
orthonormality relation g(b_i,−)=b.coord_i. -/
theorem wedge_hodgeStar_eq_pairing_volume (b : Basis (Fin n) ℝ V) (h : k+l=n)
    (g : V →ₗ[ℝ] Module.Dual ℝ V) (hg : ∀ i, g (b i) = b.coord i) (x y : Wedge k V) :
    (x : ExteriorAlgebra ℝ V) *
      (hodgeStarBetween b h y : ExteriorAlgebra ℝ V) =
      exteriorPairing g k x y • (volumeWedge b : ExteriorAlgebra ℝ V) := by
  have H : wedgeStarPairMap b h = pairingVolumeMap g (volumeWedge b) k := by
    apply (b.exteriorPower k).ext
    intro s
    apply (b.exteriorPower k).ext
    intro t
    change (b.exteriorPower k s : ExteriorAlgebra ℝ V) *
      (hodgeStarBetween b h (b.exteriorPower k t) : ExteriorAlgebra ℝ V) =
      exteriorPairing g k (b.exteriorPower k s) (b.exteriorPower k t) •
        (volumeWedge b : ExteriorAlgebra ℝ V)
    rw [exteriorPairing_basis b g hg, wedge_star_basis]
    classical
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    by_cases hs : s = t
    · subst t; rfl
    · rw [if_neg hs, if_neg (Ne.symm hs)]
  exact DFunLike.congr_fun (DFunLike.congr_fun H x) y

#print axioms exteriorPairing_decomposable
#print axioms wedge_hodgeStar_eq_pairing_volume


theorem hodgeStarBetween_surjective (b : Basis (Fin n) ℝ V) (h : k+l=n) :
    Function.Surjective (hodgeStarBetween b h) := by
  intro y
  let h' : l+k=n := (Nat.add_comm l k).trans h
  let s : ℝ := (-1 : ℝ)^(l*k)
  have hs : s ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨s⁻¹ • hodgeStarBetween b h' y, ?_⟩
  have hh := LinearMap.congr_fun (hodgeStarBetween_square b h') y
  change hodgeStarBetween b h (hodgeStarBetween b h' y) = s • y at hh
  rw [map_smul, hh, smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem wedge_right_separates (b : Basis (Fin n) ℝ V) (h : k+l=n)
    (y z : Wedge l V)
    (hz : ∀ x : Wedge k V, (x : ExteriorAlgebra ℝ V) * y = (x : ExteriorAlgebra ℝ V) * z) :
    y = z := by
  let g : V →ₗ[ℝ] Module.Dual ℝ V := b.constr ℝ b.coord
  have hg (i : Fin n) : g (b i) = b.coord i := b.constr_basis ℝ _ _
  obtain ⟨u,hu⟩ := hodgeStarBetween_surjective b h (y-z)
  have hc (i : Index n k) : (b.exteriorPower k).coord i u = 0 := by
    have hp := wedge_hodgeStar_eq_pairing_volume b h g hg (b.exteriorPower k i) u
    rw [hu, exteriorPairing_basis b g hg] at hp
    change (b.exteriorPower k i : ExteriorAlgebra ℝ V) * ((y : ExteriorAlgebra ℝ V)-z) = _ at hp
    rw [mul_sub,hz,sub_self] at hp
    exact (smul_eq_zero.mp hp.symm).resolve_right (coe_volumeWedge_ne_zero b)
  have hu0 : u = 0 := by
    apply (b.exteriorPower k).repr.injective
    ext i
    simpa only [Basis.coord_apply, map_zero, Finsupp.zero_apply] using hc i
  rw [hu0,map_zero] at hu
  exact sub_eq_zero.mp hu.symm

/-- Uniqueness for the intrinsic determinant pairing and oriented volume,
hence independence of every basis satisfying those same conditions. -/
theorem hodgeStarBetween_eq_of_metric_volume (b c : Basis (Fin n) ℝ V) (h : k+l=n)
    (g : V →ₗ[ℝ] Module.Dual ℝ V)
    (hb : ∀ i, g (b i) = b.coord i) (hc : ∀ i, g (c i) = c.coord i)
    (hv : volumeWedge b = volumeWedge c) :
    hodgeStarBetween b h = hodgeStarBetween c h := by
  apply LinearMap.ext
  intro y
  apply wedge_right_separates b h
  intro x
  rw [wedge_hodgeStar_eq_pairing_volume b h g hb, wedge_hodgeStar_eq_pairing_volume c h g hc, hv]

#print axioms hodgeStarBetween_eq_of_metric_volume


private theorem fullIndex_unique (s : Index n n) : s = fullIndex n := by
  apply Subtype.ext
  exact s.val.eq_univ_of_card (by simp)

/-- The orientation vector is the ordered product of all basis vectors. -/
theorem volumeWedge_eq_ιMulti (b : Basis (Fin n) ℝ V) :
    volumeWedge b = exteriorPower.ιMulti ℝ n b := by
  rw [volumeWedge, exteriorPower.basis_apply, exteriorPower.ιMulti_family, fullIndex_orderEmb]
  rfl

theorem volumeWedge_changeBasis (b c : Basis (Fin n) ℝ V) :
    volumeWedge c = b.det c • volumeWedge b := by
  classical
  have h₁ (w : Wedge n V) :
      w = (b.exteriorPower n).coord (fullIndex n) w • volumeWedge b := by
    conv_lhs => rw [← (b.exteriorPower n).sum_repr w]
    rw [Finset.sum_eq_single (fullIndex n)]
    · rfl
    · intro s _ hs
      exact (hs (fullIndex_unique s)).elim
    · intro hs
      exact (hs (Finset.mem_univ _)).elim
  have h₂ : (b.exteriorPower n).coord (fullIndex n) (volumeWedge c) = b.det c := by
    rw [exteriorPower.basis_coord, volumeWedge_eq_ιMulti,
      exteriorPower.ιMultiDual_apply_ιMulti, fullIndex_orderEmb, Basis.det_apply]
    rw [← Matrix.det_transpose (b.toMatrix c)]
    congr 1
  rw [h₁ (volumeWedge c), h₂]

section Orthonormal
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
open scoped RealInnerProductSpace

/-- Real inner product as a map into the algebraic dual for the exterior
determinant pairing. -/
def innerAsDual : U →ₗ[ℝ] Module.Dual ℝ U :=
  LinearMap.mk₂ ℝ (inner ℝ)
    (fun _ _ _ => inner_add_left _ _ _)
    (fun r x y => real_inner_smul_left x y r)
    (fun _ _ _ => inner_add_right _ _ _)
    (fun r x y => real_inner_smul_right x y r)

theorem innerAsDual_orthonormalBasis (b : OrthonormalBasis (Fin n) ℝ U) (i : Fin n) :
    innerAsDual (b i) = b.toBasis.coord i := by
  apply LinearMap.ext
  intro v
  change inner ℝ (b i) v = _
  rw [Basis.coord_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]

/-- Usual characterization of the pointwise metric Hodge operator on the
actual exterior algebra for a positively oriented orthonormal frame. -/
theorem wedge_hodgeStar_eq_inner_volume (b : OrthonormalBasis (Fin n) ℝ U) (h : k+l=n)
    (x y : Wedge k U) :
    (x : ExteriorAlgebra ℝ U) * (hodgeStarBetween b.toBasis h y : ExteriorAlgebra ℝ U) =
      exteriorPairing innerAsDual k x y • (volumeWedge b.toBasis : ExteriorAlgebra ℝ U) :=
  wedge_hodgeStar_eq_pairing_volume b.toBasis h innerAsDual (innerAsDual_orthonormalBasis b) x y

/-- Independence of the choice of positively oriented orthonormal basis,
proved from the intrinsic pairing and the equality of their unit volumes. -/
theorem hodgeStarBetween_eq_of_same_orientation (b c : OrthonormalBasis (Fin n) ℝ U)
    (ho : b.toBasis.orientation = c.toBasis.orientation) (h : k+l=n) :
    hodgeStarBetween b.toBasis h = hodgeStarBetween c.toBasis h := by
  apply hodgeStarBetween_eq_of_metric_volume _ _ h innerAsDual
    (innerAsDual_orthonormalBasis b) (innerAsDual_orthonormalBasis c)
  have hd : b.toBasis.det c.toBasis = 1 :=
    b.det_to_matrix_orthonormalBasis_of_same_orientation c ho
  rw [volumeWedge_changeBasis b.toBasis c.toBasis, hd, one_smul]

end Orthonormal

#print axioms volumeWedge_changeBasis
#print axioms wedge_hodgeStar_eq_inner_volume
#print axioms hodgeStarBetween_eq_of_same_orientation

end CannasHarness.Smooth.Ch17HodgeStar
