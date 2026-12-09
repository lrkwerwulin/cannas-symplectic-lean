import Mathlib.GroupTheory.Perm.Fin
import CannasHarness.CodexAIGCUnnumbered17HodgeStar
import CannasHarness.CodexAIGCUnnumbered15RealBasis

/-! Cannas da Silva §17.1, PDF106:b007, printed page 98: bridge the
metric exterior-power Hodge star to the genuine continuous real forms.
The fixed-frame differential operators below use the real exterior derivative. -/

set_option autoImplicit false
noncomputable section

open Module Set
open scoped BigOperators ContDiff Manifold

namespace CannasHarness.Smooth.Ch17HodgeCovector

open Ch17HodgeStar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n k l : ℕ}

abbrev AlternatingFiber (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :=
  E [⋀^Fin q]→L[ℝ] ℝ

def basisTuple (b : Basis (Fin n) ℝ E) (s : Index n k) : Fin k → E :=
  b ∘ Set.powersetCard.ofFinEmbEquiv.symm s

omit [FiniteDimensional ℝ E] in
private theorem powerBasis_eq_tuple (b : Basis (Fin n) ℝ E) (s : Index n k) :
    b.exteriorPower k s = exteriorPower.ιMulti ℝ k (basisTuple b s) := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  rfl

/-- The real determinant covector wedge dual to the corresponding increasing
exterior basis tensor. It is the actual continuous alternating map from V35. -/
abbrev basisCovector (b : Basis (Fin n) ℝ E) (s : Index n k) : AlternatingFiber E k :=
  Ch15RealBasis.realShape b s

theorem basisCovector_apply (b : Basis (Fin n) ℝ E) (s : Index n k) (v : Fin k → E) :
    basisCovector b s v =
      (b.exteriorPower k).repr (exteriorPower.ιMulti ℝ k v) s := by
  rw [exteriorPower.basis_repr_apply]
  rfl

@[simp]
theorem basisCovector_basisTuple (b : Basis (Fin n) ℝ E) (s t : Index n k) :
    basisCovector b s (basisTuple b t) = if t = s then 1 else 0 := by
  rw [basisCovector_apply, ← powerBasis_eq_tuple, Basis.repr_self, Finsupp.single_apply]

private def wedgeToCAM (b : Basis (Fin n) ℝ E) (k : ℕ) :
    Wedge k E →ₗ[ℝ] AlternatingFiber E k :=
  (b.exteriorPower k).constr ℝ (basisCovector b)

@[simp]
private theorem wedgeToCAM_basis (b : Basis (Fin n) ℝ E) (s : Index n k) :
    wedgeToCAM b k (b.exteriorPower k s) = basisCovector b s :=
  (b.exteriorPower k).constr_basis ℝ _ _

private def camToWedge (b : Basis (Fin n) ℝ E) (k : ℕ) :
    AlternatingFiber E k →ₗ[ℝ] Wedge k E where
  toFun A := ∑ s : Index n k, A (basisTuple b s) • b.exteriorPower k s
  map_add' A B := by
    simp only [ContinuousAlternatingMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [ContinuousAlternatingMap.smul_apply, smul_smul, Finset.smul_sum, smul_eq_mul,
      RingHom.id_apply]

private theorem camToWedge_basisCovector (b : Basis (Fin n) ℝ E) (s : Index n k) :
    camToWedge b k (basisCovector b s) = b.exteriorPower k s := by
  change (∑ t : Index n k, basisCovector b s (basisTuple b t) • b.exteriorPower k t) = _
  simp [basisCovector_basisTuple]

omit [FiniteDimensional ℝ E] in
private theorem cam_eq_of_basisTuple (b : Basis (Fin n) ℝ E) (A B : AlternatingFiber E k)
    (h : ∀ s : Index n k, A (basisTuple b s) = B (basisTuple b s)) : A = B := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (exteriorPower.alternatingMapLinearEquiv (R := ℝ) (M := E) (N := ℝ)).injective
  apply (b.exteriorPower k).ext
  intro s
  rw [powerBasis_eq_tuple, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact h s

private theorem wedgeToCAM_camToWedge (b : Basis (Fin n) ℝ E) (A : AlternatingFiber E k) :
    wedgeToCAM b k (camToWedge b k A) = A := by
  apply cam_eq_of_basisTuple b
  intro t
  change wedgeToCAM b k (∑ s : Index n k, A (basisTuple b s) • b.exteriorPower k s)
    (basisTuple b t) = A (basisTuple b t)
  simp only [map_sum, map_smul, wedgeToCAM_basis, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, basisCovector_basisTuple]
  simp

/-- Exact linear identification of the exterior-power model used in V57
and the continuous alternating covectors used by the actual differential. -/
def exteriorEquivCAM (b : Basis (Fin n) ℝ E) (k : ℕ) :
    Wedge k E ≃ₗ[ℝ] AlternatingFiber E k :=
  LinearEquiv.ofLinear (wedgeToCAM b k) (camToWedge b k)
    (by apply LinearMap.ext; intro A; exact wedgeToCAM_camToWedge b A)
    (by apply (b.exteriorPower k).ext; intro s
        rw [LinearMap.comp_apply,wedgeToCAM_basis,camToWedge_basisCovector]
        rfl)

@[simp]
theorem exteriorEquivCAM_basis (b : Basis (Fin n) ℝ E) (s : Index n k) :
    exteriorEquivCAM b k (b.exteriorPower k s) = basisCovector b s :=
  wedgeToCAM_basis b s

theorem exteriorEquivCAM_apply_pairing (b : Basis (Fin n) ℝ E)
    (g : E →ₗ[ℝ] Module.Dual ℝ E) (hg : ∀ i, g (b i) = b.coord i)
    (x : Wedge k E) (v : Fin k → E) :
    exteriorEquivCAM b k x v = exteriorPairing g k x (exteriorPower.ιMulti ℝ k v) := by
  let eval : AlternatingFiber E k →ₗ[ℝ] ℝ := {
    toFun := fun A => A v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let eval' : Module.Dual ℝ (Wedge k E) →ₗ[ℝ] ℝ := {
    toFun := fun A => A (exteriorPower.ιMulti ℝ k v)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hh : eval.comp (exteriorEquivCAM b k).toLinearMap = eval'.comp (exteriorPairing g k) := by
    apply (b.exteriorPower k).ext
    intro s
    change exteriorEquivCAM b k (b.exteriorPower k s) v = _
    rw [exteriorEquivCAM_basis, basisCovector_apply, exteriorPower.basis_repr_apply]
    change _ = exteriorPairing g k (b.exteriorPower k s) (exteriorPower.ιMulti ℝ k v)
    rw [exteriorPairing, LinearMap.comp_apply, exteriorPower.basis_apply,
      exteriorPower.map_apply_ιMulti_family, show g ∘ b = b.coord from funext hg]
    rfl
  exact DFunLike.congr_fun hh x

/-- Hodge star on the real cotangent forms themselves. -/
def starCAM (b : Basis (Fin n) ℝ E) (h : k+l=n) :
    AlternatingFiber E k →ₗ[ℝ] AlternatingFiber E l :=
  (exteriorEquivCAM b l).toLinearMap.comp
    ((hodgeStarBetween b h).comp (exteriorEquivCAM b k).symm.toLinearMap)

@[simp]
theorem starCAM_exterior (b : Basis (Fin n) ℝ E) (h : k+l=n) (x : Wedge k E) :
    starCAM b h (exteriorEquivCAM b k x) = exteriorEquivCAM b l (hodgeStarBetween b h x) := by
  unfold starCAM
  simp

theorem starCAM_basisCovector (b : Basis (Fin n) ℝ E) (h : k+l=n) (s : Index n k) :
    starCAM b h (basisCovector b s) =
      shuffleSign h s • basisCovector b (complement h s) := by
  rw [← exteriorEquivCAM_basis b s, starCAM_exterior, hodgeStarBetween_basis, map_smul,
    exteriorEquivCAM_basis]

theorem starCAM_square (b : Basis (Fin n) ℝ E) (h : k+l=n) (A : AlternatingFiber E k) :
    starCAM b ((Nat.add_comm l k).trans h) (starCAM b h A) =
      ((-1 : ℝ)^(k*l)) • A := by
  obtain ⟨x,rfl⟩ := (exteriorEquivCAM b k).surjective A
  rw [starCAM_exterior, starCAM_exterior]
  have hx := LinearMap.congr_fun (hodgeStarBetween_square b h) x
  change hodgeStarBetween b ((Nat.add_comm l k).trans h) (hodgeStarBetween b h x) =
    ((-1 : ℝ)^(k*l)) • x at hx
  rw [hx,map_smul]

/-- For a fixed basis the actual star is a continuous linear map; no
smoothly varying basis or metric is assumed. -/
def starCAMCLM (b : Basis (Fin n) ℝ E) (h : k+l=n) :
    AlternatingFiber E k →L[ℝ] AlternatingFiber E l := by
  letI : FiniteDimensional ℝ (AlternatingFiber E k) :=
    FiniteDimensional.of_injective (exteriorEquivCAM b k).symm.toLinearMap
      (exteriorEquivCAM b k).symm.injective
  exact (starCAM b h).toContinuousLinearMap

#print axioms exteriorEquivCAM_basis
#print axioms exteriorEquivCAM_apply_pairing
#print axioms starCAM_basisCovector
#print axioms starCAM_square
#print axioms starCAMCLM


section Orthonormal
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

theorem exteriorEquivCAM_eq_of_orthonormal (b c : OrthonormalBasis (Fin n) ℝ U) :
    exteriorEquivCAM b.toBasis k = exteriorEquivCAM c.toBasis k := by
  apply LinearEquiv.ext
  intro x
  ext v
  rw [exteriorEquivCAM_apply_pairing b.toBasis innerAsDual (innerAsDual_orthonormalBasis b),
    exteriorEquivCAM_apply_pairing c.toBasis innerAsDual (innerAsDual_orthonormalBasis c)]

/-- The Hodge star on true real covectors is independent of the choice of
oriented orthonormal basis, not just the star on the exterior surrogate. -/
theorem starCAM_eq_of_same_orientation (b c : OrthonormalBasis (Fin n) ℝ U)
    (ho : b.toBasis.orientation = c.toBasis.orientation) (h : k+l=n) :
    starCAM b.toBasis h = starCAM c.toBasis h := by
  unfold starCAM
  rw [exteriorEquivCAM_eq_of_orthonormal b c, exteriorEquivCAM_eq_of_orthonormal b c,
    hodgeStarBetween_eq_of_same_orientation b c ho h]
end Orthonormal

section Flat

omit [FiniteDimensional ℝ E] in
/-- The real tangent space of the vector-space model is the model itself. -/
def flatCoefficients (A : Form E E k) : E → AlternatingFiber E k :=
  fun x => A x

omit [FiniteDimensional ℝ E] in
/-- The actual real exterior derivative on the model space. -/
def flatD (A : Form E E k) : Form E E (k+1) := fun x => extDeriv (E := E) (F := ℝ) (flatCoefficients A) x

omit [FiniteDimensional ℝ E] in
private theorem form_inChart_self (A : Form E E k) (x : E) : Form.inChart A x = A := by
  funext z
  unfold Form.inChart Form.pullback
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
  change (A z).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) z) = A z
  rw [mfderiv_id]
  ext v
  rfl

omit [FiniteDimensional ℝ E] in
theorem flatD_eq_exteriorDerivative (A : Form E E k) : flatD A = Form.exteriorDerivative A := by
  funext z
  unfold flatD Form.exteriorDerivative
  rw [form_inChart_self, chartAt_self_eq]
  change extDeriv (flatCoefficients A) z = (extDerivWithin (flatCoefficients A) univ z).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) z)
  rw [extDerivWithin_univ,mfderiv_id]
  ext v
  rfl

omit [FiniteDimensional ℝ E] in
theorem isSmooth_flatForm_iff (A : Form E E k) :
    Form.IsSmooth A ↔ ContDiff ℝ ∞ (flatCoefficients A) := by
  constructor
  · intro h
    have hh := h (0 : E)
    rw [form_inChart_self, chartAt_self_eq] at hh
    exact contDiffOn_univ.mp hh
  · intro h x
    rw [form_inChart_self]
    exact h.contDiffOn

omit [FiniteDimensional ℝ E] in
theorem flatD_isSmooth (A : Form E E k) (hA : Form.IsSmooth A) :
    Form.IsSmooth (flatD A) := by
  rw [isSmooth_flatForm_iff] at hA ⊢
  let P : (E →L[ℝ] AlternatingFiber E k) →L[ℝ] AlternatingFiber E (k+1) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
  exact P.contDiff.comp (hA.fderiv_right (by rw [ENat.coe_top_add_one]))

/-- For a constant orthonormal frame the pointwise star defines an actual
operator on the continuous real form sections of the model manifold. -/
def flatStar (b : Basis (Fin n) ℝ E) (h : k+l=n) (A : Form E E k) : Form E E l :=
  fun p => starCAM b h (A p)

theorem flatStar_isSmooth (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (A : Form E E k) (hA : Form.IsSmooth A) :
    Form.IsSmooth (flatStar b h A) := by
  rw [isSmooth_flatForm_iff] at hA ⊢
  exact (starCAMCLM b h).contDiff.comp hA

/-- Flat constant-frame codifferential on forms of degree k+1, with the
book's sign (-1)^(n((k+1)+1)+1) and the actual real derivative. -/
def flatCodifferential (b : Basis (Fin n) ℝ E) (hk : k+1 ≤ n)
    (A : Form E E (k+1)) : Form E E k :=
  ((-1 : ℝ) ^ (n * (k+2) + 1)) •
    flatStar b (show (n-(k+1)+1)+k=n by omega)
      (flatD (flatStar b (show (k+1)+(n-(k+1))=n by omega) A))

theorem flatCodifferential_isSmooth (b : Basis (Fin n) ℝ E) (hk : k+1 ≤ n)
    (A : Form E E (k+1)) (hA : Form.IsSmooth A) :
    Form.IsSmooth (flatCodifferential b hk A) := by
  have hs := flatStar_isSmooth b (show (n-(k+1)+1)+k=n by omega)
    (flatD (flatStar b (show (k+1)+(n-(k+1))=n by omega) A))
    (flatD_isSmooth _ (flatStar_isSmooth b _ A hA))
  rw [isSmooth_flatForm_iff] at hs ⊢
  exact contDiff_const.smul hs

/-- Actual flat Laplacian dδ+δd, omitting the nonexistent δ from degree 0
and d into degrees above the ambient dimension. -/
def flatLaplacian (b : Basis (Fin n) ℝ E) :
    (q : ℕ) → q ≤ n → Form E E q → Form E E q
  | 0, _, A => if h : 1 ≤ n then flatCodifferential b h (flatD A) else 0
  | q+1, hq, A => flatD (flatCodifferential b hq A) +
      if h : q+2 ≤ n then flatCodifferential b h (flatD A) else 0

theorem flatLaplacian_zero_eq (b : Basis (Fin n) ℝ E) (hn : 1 ≤ n) (A : Form E E 0) :
    flatLaplacian b 0 (Nat.zero_le n) A = flatCodifferential b hn (flatD A) := by
  simp [flatLaplacian,hn]

theorem flatLaplacian_positive_eq (b : Basis (Fin n) ℝ E) (hn : k+2 ≤ n)
    (A : Form E E (k+1)) :
    flatLaplacian b (k+1) (by omega) A =
      flatD (flatCodifferential b (by omega) A) + flatCodifferential b hn (flatD A) := by
  simp [flatLaplacian,hn]

end Flat

#print axioms starCAM_eq_of_same_orientation
#print axioms flatD_eq_exteriorDerivative
#print axioms flatStar_isSmooth
#print axioms flatCodifferential_isSmooth
#print axioms flatLaplacian_zero_eq
#print axioms flatLaplacian_positive_eq


section ScalarFormula
variable {d : ℕ}
local notation "B" => Basis (Fin (d+1)) ℝ E
local notation "HC" => (Nat.add_comm 1 d)

omit [FiniteDimensional ℝ E] in
private theorem fullTuple (b : Basis (Fin n) ℝ E) : basisTuple b (fullIndex n) = b := by
  unfold basisTuple
  have he : Set.powersetCard.ofFinEmbEquiv.symm (fullIndex n) =
      (OrderIso.refl (Fin n)).toOrderEmbedding := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact (Finset.orderEmbOfFin_unique' _ (fun _ => Finset.mem_univ _)).symm
  rw [he]
  rfl

private theorem extEquiv_eval_basis (b : Basis (Fin n) ℝ E) (s : Index n k) (x : Wedge k E) :
    exteriorEquivCAM b k x (basisTuple b s) = (b.exteriorPower k).repr x s := by
  let eval : AlternatingFiber E k →ₗ[ℝ] ℝ := {
    toFun := fun A => A (basisTuple b s)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have h : eval.comp (exteriorEquivCAM b k).toLinearMap = (b.exteriorPower k).coord s := by
    apply (b.exteriorPower k).ext
    intro t
    change exteriorEquivCAM b k (b.exteriorPower k t) (basisTuple b s) = _
    rw [exteriorEquivCAM_basis, basisCovector_basisTuple, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply]
    by_cases hst : s=t
    · subst t; rfl
    · rw [if_neg hst, if_neg (Ne.symm hst)]
  exact DFunLike.congr_fun h x

omit [FiniteDimensional ℝ E] in
private theorem complement_star_coeff (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (s : Index n k) (x : Wedge k E) :
    (b.exteriorPower l).repr (hodgeStarBetween b h x) (complement h s) =
      shuffleSign h s * (b.exteriorPower k).repr x s := by
  let lhs := ((b.exteriorPower l).coord (complement h s)).comp (hodgeStarBetween b h)
  let rhs := shuffleSign h s • (b.exteriorPower k).coord s
  have hh : lhs = rhs := by
    apply (b.exteriorPower k).ext
    intro t
    change (b.exteriorPower l).coord (complement h s) (hodgeStarBetween b h (b.exteriorPower k t)) =
      shuffleSign h s * (b.exteriorPower k).coord s (b.exteriorPower k t)
    rw [hodgeStarBetween_basis,map_smul,Basis.coord_apply,Basis.coord_apply,
      Basis.repr_self,Basis.repr_self,Finsupp.single_apply,Finsupp.single_apply,smul_eq_mul]
    by_cases hts : t = s
    · subst t
      simp
    · have hcomp : complement h s ≠ complement h t := fun H => hts ((complement h).injective H.symm)
      simp [hts, Ne.symm hcomp]
  exact DFunLike.congr_fun hh x

private def singletonIndex (i : Fin (d+1)) : Index (d+1) 1 :=
  ⟨{i}, Finset.card_singleton i⟩

omit [FiniteDimensional ℝ E] in
private theorem basisTuple_singleton (b : B) (i : Fin (d+1)) :
    basisTuple b (singletonIndex i) = fun _ : Fin 1 => b i := by
  funext j
  change b (Set.powersetCard.ofFinEmbEquiv.symm (singletonIndex i) j) = b i
  congr 1
  exact Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)

private theorem complement_singleton (i : Fin (d+1)) :
    complement HC (singletonIndex i) = Set.powersetCard.ofFinEmbEquiv i.succAboveOrderEmb := by
  apply Subtype.ext
  ext j
  change j ∈ ({i}ᶜ : Finset (Fin (d+1))) ↔
      j ∈ Set.powersetCard.ofFinEmbEquiv i.succAboveOrderEmb
  rw [Finset.mem_compl, Finset.mem_singleton, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
    Fin.range_succAboveOrderEmb]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem basisTuple_remove (b : B) (i : Fin (d+1)) :
    basisTuple b (complement HC (singletonIndex i)) = i.removeNth b := by
  rw [complement_singleton]
  simp only [basisTuple, Equiv.symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem sign_singleton (b : B) (i : Fin (d+1)) :
    shuffleSign HC (singletonIndex i) = (-1 : ℝ)^i.val := by
  have h := wedge_complement b HC (singletonIndex i)
  simp only [powerBasis_eq_tuple, exteriorPower.ιMulti_apply_coe,
    basisTuple_singleton, basisTuple_remove] at h
  have hProd : ExteriorAlgebra.ιMulti ℝ 1 (fun _ : Fin 1 => b i) *
      ExteriorAlgebra.ιMulti ℝ d (i.removeNth b) =
      ExteriorAlgebra.ιMulti ℝ (d+1) (Matrix.vecCons (b i) (i.removeNth b)) := by
    simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
      Matrix.cons_val_zero, Matrix.vecTail, mul_one]
    rw [show Matrix.vecCons (b i) (i.removeNth b) ∘ Fin.succ = i.removeNth b by
      funext j
      rw [Function.comp_apply, Matrix.cons_val_succ]]
  have hTuple : Matrix.vecCons (b i) (i.removeNth b) = b ∘ (i.cycleRange).symm := by
    funext j
    cases j using Fin.cases <;>
      simp [Fin.removeNth, Function.comp_apply]
  rw [hProd, hTuple, AlternatingMap.map_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange] at h
  rw [volumeWedge_eq_ιMulti] at h
  have hcast : ((((-1 : ℤˣ)^i.val : ℤ) : ℝ)) = (-1 : ℝ)^i.val := by
    norm_cast
  have h' : ((-1 : ℝ)^i.val) • (ExteriorAlgebra.ιMulti ℝ (d+1) b) =
      shuffleSign HC (singletonIndex i) • (ExteriorAlgebra.ιMulti ℝ (d+1) b) := by
    rw [← hcast, Int.cast_smul_eq_zsmul]
    exact h
  have hNZ : (ExteriorAlgebra.ιMulti ℝ (d+1) b) ≠ 0 := by
    intro hh
    have hh' : volumeWedge b = 0 := by
      apply Subtype.ext
      rw [volumeWedge_eq_ιMulti, exteriorPower.ιMulti_apply_coe]
      exact hh
    exact (b.exteriorPower (d+1)).ne_zero _ hh'
  exact (smul_left_injective ℝ hNZ h').symm

/-- The sign from a deleted coordinate exactly matches the insertion sign of
the real exterior derivative. -/
theorem starCAM_one_eval_removed (b : B) (i : Fin (d+1)) (A : AlternatingFiber E 1) :
    starCAM b HC A (i.removeNth b) = ((-1 : ℝ)^i.val) * A ![b i] := by
  obtain ⟨x,rfl⟩ := (exteriorEquivCAM b 1).surjective A
  rw [starCAM_exterior, ← basisTuple_remove b i, extEquiv_eval_basis,
    complement_star_coeff, sign_singleton b, ← extEquiv_eval_basis, basisTuple_singleton]
  rw [show (fun _ : Fin 1 => b i) = ![b i] from funext (fun j => by fin_cases j; rfl)]

private theorem starCAM_top_eval (b : Basis (Fin n) ℝ E) (A : AlternatingFiber E n) :
    starCAM b (Nat.add_zero n) A (0 : Fin 0 → E) = A b := by
  obtain ⟨x,rfl⟩ := (exteriorEquivCAM b n).surjective A
  have h := complement_star_coeff b (Nat.add_zero n) (fullIndex n) x
  have hC : complement (Nat.add_zero n) (fullIndex n) = emptyIndex n := by
    apply Subtype.ext
    change (Finset.univ : Finset (Fin n))ᶜ = ∅
    simp
  have hs : shuffleSign (Nat.add_zero n) (fullIndex n) = 1 := by
    have hb := hodgeStarBetween_basis b (Nat.add_zero n) (fullIndex n)
    change hodgeStarBetween b (Nat.add_zero n) (volumeWedge b) = _ at hb
    rw [hodgeStar_volume, hC] at hb
    have hb' : (1 : ℝ) • unitWedge b = shuffleSign (Nat.add_zero n) (fullIndex n) • unitWedge b :=
      (one_smul ℝ _).trans hb
    exact (smul_left_injective ℝ ((b.exteriorPower 0).ne_zero (emptyIndex n)) hb').symm
  rw [hC,hs,one_mul] at h
  rw [starCAM_exterior,
    show (0 : Fin 0 → E) = basisTuple b (emptyIndex n) from Subsingleton.elim _ _,
    extEquiv_eval_basis,h, ← extEquiv_eval_basis, fullTuple]

#print axioms starCAM_one_eval_removed
#print axioms starCAM_top_eval


private def evalCAM (v : Fin k → E) : AlternatingFiber E k →L[ℝ] ℝ :=
  (show AlternatingFiber E k →ₗ[ℝ] ℝ from {
    toFun := fun A => A v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }).mkContinuous (∏ i, ‖v i‖)
      (fun A => (A.le_opNorm v).trans_eq (mul_comm _ _))

omit [FiniteDimensional ℝ E] in
private theorem flatD_apply (A : Form E E k) (x : E) (v : Fin (k+1) → E) :
    (flatCoefficients (flatD A) x) v =
      ∑ i, (-1 : ℤ)^i.val • fderiv ℝ (flatCoefficients A) x (v i) (i.removeNth v) :=
  ContinuousAlternatingMap.alternatizeUncurryFin_apply _ _

/-- For an arbitrary smooth one-form and constant frame, the signed chart
formula is minus the sum of the coordinate derivatives of its coefficients. -/
theorem flatCodifferential_one_eval (b : B) (A : Form E E 1) (hA : Form.IsSmooth A)
    (x : E) :
    flatCoefficients (flatCodifferential b (k := 0) (by omega) A) x (0 : Fin 0 → E) =
      -(∑ i : Fin (d+1), fderiv ℝ (fun y : E => flatCoefficients A y ![b i]) x (b i)) := by
  let SA : Form E E d := flatStar b HC A
  have hAS := (isSmooth_flatForm_iff A).mp hA
  have hD : fderiv ℝ (flatCoefficients SA) x =
      (starCAMCLM b HC).comp (fderiv ℝ (flatCoefficients A) x) :=
    ((starCAMCLM b HC).hasFDerivAt.comp x
      ((hAS.differentiable (by simp) x).hasFDerivAt)).fderiv
  have hsign : (-1 : ℝ)^((d+1)*(0+2)+1) = -1 := by
    rw [pow_succ, Nat.mul_comm (d+1) (0+2), pow_mul]
    norm_num
  change ((-1 : ℝ)^((d+1)*(0+2)+1)) •
    starCAM b (Nat.add_zero (d+1)) (flatCoefficients (flatD SA) x) (0 : Fin 0 → E) = _
  rw [hsign, neg_one_smul, starCAM_top_eval, flatD_apply SA x b, hD]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hCoeff : fderiv ℝ (fun y : E => flatCoefficients A y ![b i]) x =
      (evalCAM ![b i]).comp (fderiv ℝ (flatCoefficients A) x) :=
    ((evalCAM ![b i]).hasFDerivAt.comp x
      ((hAS.differentiable (by simp) x).hasFDerivAt)).fderiv
  rw [hCoeff]
  change (-1 : ℤ)^i.val •
      starCAM b HC (fderiv ℝ (flatCoefficients A) x (b i)) (i.removeNth b) =
    fderiv ℝ (flatCoefficients A) x (b i) ![b i]
  rw [starCAM_one_eval_removed, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg,
    Int.cast_one, smul_eq_mul, ← mul_assoc, ← sq, ← pow_mul]
  rw [Nat.mul_comm _ 2, pow_mul]
  norm_num

/-- A smooth real function seen as its actual degree-zero continuous form. -/
def scalarForm (f : E → ℝ) : Form E E 0 := fun x =>
  let v : AlternatingFiber E 0 := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f x)
  v

omit [FiniteDimensional ℝ E] in
theorem scalarForm_isSmooth (f : E → ℝ) (hf : ContDiff ℝ ∞ f) :
    Form.IsSmooth (scalarForm f) := by
  rw [isSmooth_flatForm_iff]
  let L : ℝ →L[ℝ] AlternatingFiber E 0 :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE
      (𝕜 := ℝ) (E := E) (ι := Fin 0) (F := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  exact L.contDiff.comp hf

omit [FiniteDimensional ℝ E] in
theorem flatD_scalar_apply (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x v : E) :
    flatCoefficients (flatD (scalarForm f)) x ![v] = fderiv ℝ f x v := by
  let L : ℝ →L[ℝ] AlternatingFiber E 0 :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE
      (𝕜 := ℝ) (E := E) (ι := Fin 0) (F := ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hD : fderiv ℝ (flatCoefficients (scalarForm f)) x =
      L.comp (fderiv ℝ f x) :=
    (L.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv
  rw [flatD_apply, Fin.sum_univ_one, hD]
  change (-1 : ℤ)^0 • fderiv ℝ f x v = _
  simp

/-- The scalar formula in every constant frame orthonormal for the selected
flat metric. Its derivatives are the actual first and second real derivatives. -/
theorem flatLaplacian_scalar_eval (b : B) (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x : E) :
    flatCoefficients (flatLaplacian b 0 (Nat.zero_le _) (scalarForm f)) x (0 : Fin 0 → E) =
      -(∑ i : Fin (d+1), fderiv ℝ (fun y : E => fderiv ℝ f y (b i)) x (b i)) := by
  rw [flatLaplacian_zero_eq b (by omega), flatCodifferential_one_eval _
    _ (flatD_isSmooth _ (scalarForm_isSmooth f hf))]
  simp_rw [flatD_scalar_apply f hf]

end ScalarFormula

#print axioms flatCodifferential_one_eval
#print axioms flatD_scalar_apply
#print axioms flatLaplacian_scalar_eval


/-- The exact scalar exercise on Euclidean ℝⁿ, including the empty sum in
dimension zero, with literal coordinate vectors and second derivatives. -/
theorem euclidean_flatLaplacian_scalar_eval (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin n)) :
    flatCoefficients (flatLaplacian (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        0 (Nat.zero_le _) (scalarForm f)) x (0 : Fin 0 → EuclideanSpace ℝ (Fin n)) =
      -(∑ i : Fin n, fderiv ℝ
        (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) := by
  cases n with
  | zero =>
    simp only [flatLaplacian,show ¬ 1 ≤ (0 : ℕ) by decide, dite_false, Finset.univ_eq_empty,
      Finset.sum_empty, neg_zero]
    rfl
  | succ d =>
    simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using
      flatLaplacian_scalar_eval (EuclideanSpace.basisFun (Fin (d+1)) ℝ).toBasis f hf x

#print axioms euclidean_flatLaplacian_scalar_eval

end CannasHarness.Smooth.Ch17HodgeCovector
