import CannasHarness.CodexAIGCUnnumbered17HodgeCovector

/-! Cannas da Silva §17.1, PDF106:b007 (printed 98), second exercise:
the literal flat real Laplacian commutes with the Hodge star in every degree. -/
set_option autoImplicit false
noncomputable section
open Module
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch17HodgeLaplacianStar

open Ch17HodgeCovector
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n k l : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem flatD_smul (a : ℝ) (A : Form E E k) : flatD (a • A) = a • flatD A := by
  funext x
  change extDeriv (a • flatCoefficients A) x = a • extDeriv (flatCoefficients A) x
  exact extDeriv_smul _ _

private theorem flatStar_smul (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (a : ℝ) (A : Form E E k) :
    flatStar b h (a • A) = a • flatStar b h A := by
  funext x
  exact map_smul (starCAM b h) a (flatCoefficients A x)

private theorem flatStar_add (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (A B : Form E E k) : flatStar b h (A+B) = flatStar b h A + flatStar b h B := by
  funext x
  exact map_add (starCAM b h) (flatCoefficients A x) (flatCoefficients B x)

private theorem flatStar_zero (b : Basis (Fin n) ℝ E) (h : k+l=n) :
    flatStar b h (0 : Form E E k) = 0 := by
  funext x
  exact map_zero (starCAM b h)

theorem flatStar_square (b : Basis (Fin n) ℝ E) (h : k+l=n) (A : Form E E k) :
    flatStar b ((Nat.add_comm l k).trans h) (flatStar b h A) =
      ((-1 : ℝ)^(k*l)) • A := by
  funext x
  exact starCAM_square b h (flatCoefficients A x)

private theorem flatCodifferential_complement (b : Basis (Fin n) ℝ E) (h : k+(l+1)=n)
    (A : Form E E (l+1)) :
    flatCodifferential b (by omega) A =
      ((-1 : ℝ)^(n*(l+2)+1)) •
        flatStar b (show (k+1)+l=n by omega)
          (flatD (flatStar b (show (l+1)+k=n by omega) A)) := by
  have hk : n-(l+1)=k := by omega
  subst k
  rfl

private theorem flatCodifferential_smul (b : Basis (Fin n) ℝ E) (hk : k+1≤n)
    (a : ℝ) (A : Form E E (k+1)) :
    flatCodifferential b hk (a • A) = a • flatCodifferential b hk A := by
  unfold flatCodifferential
  rw [flatStar_smul,flatD_smul,flatStar_smul,smul_smul,smul_smul,mul_comm]

private theorem sign_codifferential_star (k l : ℕ) :
    (-1 : ℝ)^((k+(l+1))*(l+2)+1+k*(l+1)) = (-1 : ℝ)^(k+1) := by
  have h : (k+(l+1))*(l+2)+1+k*(l+1) =
      (k+1)+(2*(k*(l+1))+(l+1)*(l+2)) := by ring
  have he : Even (2*(k*(l+1))+(l+1)*(l+2)) :=
    ((show Even (2 : ℕ) from by decide).mul_right _).add (Nat.even_mul_succ_self (l+1))
  rw [h,pow_add,he.neg_one_pow,mul_one]

private theorem sign_d_star (k l : ℕ) :
    (-1 : ℝ)^(((k+1)+l)*(k+2)+1+(l+1)*k) = (-1 : ℝ)^(k+1) := by
  have h : ((k+1)+l)*(k+2)+1+(l+1)*k =
      (k+1)+((k+1)*(k+2)+2*(l*(k+1))) := by ring
  have he : Even ((k+1)*(k+2)+2*(l*(k+1))) :=
    (Nat.even_mul_succ_self (k+1)).add ((show Even (2 : ℕ) from by decide).mul_right _)
  rw [h,pow_add,he.neg_one_pow,mul_one]

private theorem double_sign (j : ℕ) : (-1 : ℝ)^j * (-1 : ℝ)^j = 1 := by
  rw [← sq, ← pow_mul, Nat.mul_comm j 2, pow_mul, neg_one_sq, one_pow]

/-- First adjacent-degree identity in the actual flat continuous form complex:
δ applied after star is (-1)^(k+1) times star applied after d. -/
theorem flatCodifferential_star (b : Basis (Fin n) ℝ E) (h : k+(l+1)=n) (A : Form E E k) :
    flatCodifferential b (by omega) (flatStar b h A) =
      ((-1 : ℝ)^(k+1)) • flatStar b (show (k+1)+l=n by omega) (flatD A) := by
  rw [flatCodifferential_complement b h,
    show flatStar b (show (l+1)+k=n by omega) (flatStar b h A) =
      ((-1 : ℝ)^(k*(l+1))) • A from flatStar_square b h A,
    flatD_smul, flatStar_smul, smul_smul, ← pow_add]
  subst n
  rw [sign_codifferential_star]

/-- Second adjacent-degree identity in the actual flat continuous form complex:
d applied after star is (-1)^(k+1) times star applied after δ on degree k+1. -/
theorem flatD_star (b : Basis (Fin n) ℝ E) (h : (k+1)+l=n) (A : Form E E (k+1)) :
    flatD (flatStar b h A) =
      ((-1 : ℝ)^(k+1)) •
        flatStar b (show k+(l+1)=n by omega) (flatCodifferential b (by omega) A) := by
  have hh : flatStar b (show k+(l+1)=n by omega) (flatCodifferential b (by omega) A) =
      ((-1 : ℝ)^(k+1)) • flatD (flatStar b h A) := by
    rw [flatCodifferential_complement b (show l+(k+1)=n by omega), flatStar_smul,
      show flatStar b (show k+(l+1)=n by omega)
          (flatStar b (show (l+1)+k=n by omega) (flatD (flatStar b h A))) =
        ((-1 : ℝ)^((l+1)*k)) • flatD (flatStar b h A) from
        flatStar_square b (show (l+1)+k=n by omega) _,
      smul_smul, ← pow_add]
    subst n
    rw [sign_d_star]
  rw [hh,smul_smul,double_sign,one_smul]

private theorem flatD_flatCodifferential_star (b : Basis (Fin n) ℝ E)
    (h : k+(l+1)=n) (A : Form E E k) :
    flatD (flatCodifferential b (by omega) (flatStar b h A)) =
      flatStar b h (flatCodifferential b (by omega) (flatD A)) := by
  rw [flatCodifferential_star b h, flatD_smul,
    flatD_star b (show (k+1)+l=n by omega), smul_smul,double_sign,one_smul]

private theorem flatCodifferential_flatD_star (b : Basis (Fin n) ℝ E)
    (h : (k+1)+l=n) (A : Form E E (k+1)) :
    flatCodifferential b (by omega) (flatD (flatStar b h A)) =
      flatStar b h (flatD (flatCodifferential b (by omega) A)) := by
  rw [flatD_star b h, flatCodifferential_smul,
    flatCodifferential_star b (show k+(l+1)=n by omega), smul_smul,double_sign,one_smul]

/-- The second exercise: the actual flat Laplacian commutes with the actual
Hodge star on real differential form sections, including degrees 0 and n.
At these endpoints the absent term is the one omitted by V58's definition. -/
theorem flatLaplacian_star (b : Basis (Fin n) ℝ E) (h : k+l=n) (A : Form E E k) :
    flatLaplacian b l (by omega) (flatStar b h A) =
      flatStar b h (flatLaplacian b k (by omega) A) := by
  cases k with
  | zero =>
    cases l with
    | zero =>
      have hn : n = 0 := by omega
      subst n
      simp only [flatLaplacian, show ¬ 1 ≤ (0 : ℕ) by decide, dite_false, flatStar_zero]
    | succ l =>
      have h1 : 1 ≤ n := by omega
      have h2 : ¬ l+2 ≤ n := by omega
      rw [flatLaplacian_zero_eq b h1]
      simp only [flatLaplacian, h2, dite_false, add_zero]
      exact flatD_flatCodifferential_star b h A
  | succ k =>
    cases l with
    | zero =>
      have h1 : 1 ≤ n := by omega
      have h2 : ¬ k+2 ≤ n := by omega
      rw [flatLaplacian_zero_eq b h1]
      simp only [flatLaplacian,h2,dite_false,add_zero]
      exact flatCodifferential_flatD_star b h A
    | succ l =>
      rw [flatLaplacian_positive_eq b (k := l) (by omega),
        flatLaplacian_positive_eq b (k := k) (by omega), flatStar_add,
        flatD_flatCodifferential_star b h, flatCodifferential_flatD_star b h]
      exact add_comm _ _

/-- Canonical Euclidean chart formulation of the same operator identity. -/
theorem euclidean_flatLaplacian_star (h : k+l=n)
    (A : Form (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) k) :
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    flatLaplacian b l (by omega) (flatStar b h A) =
      flatStar b h (flatLaplacian b k (by omega) A) :=
  flatLaplacian_star _ h A

#print axioms flatStar_square
#print axioms flatCodifferential_star
#print axioms flatD_star
#print axioms flatLaplacian_star
#print axioms euclidean_flatLaplacian_star


/-- A smoothly varying genuine real alternating form on the flat model. -/
abbrev SmoothFlatForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  {A : Form E E k // Form.IsSmooth A}

omit [FiniteDimensional ℝ E] in
private theorem flatZero_isSmooth : Form.IsSmooth (0 : Form E E k) := by
  rw [isSmooth_flatForm_iff]
  exact (contDiff_const : ContDiff ℝ ∞ (fun _ : E => (0 : AlternatingFiber E k)))

omit [FiniteDimensional ℝ E] in
private theorem flatAdd_isSmooth (A B : Form E E k) (hA : Form.IsSmooth A) (hB : Form.IsSmooth B) :
    Form.IsSmooth (A+B) := by
  rw [isSmooth_flatForm_iff] at hA hB ⊢
  exact hA.add hB

/-- No extra regularity assumption is needed for Δ to act on the smooth
form space; its two actual differentiations preserve smoothness. -/
theorem flatLaplacian_isSmooth (b : Basis (Fin n) ℝ E) (hk : k≤n)
    (A : Form E E k) (hA : Form.IsSmooth A) : Form.IsSmooth (flatLaplacian b k hk A) := by
  cases k with
  | zero =>
    by_cases h : 1≤n
    · rw [flatLaplacian_zero_eq b h]
      exact flatCodifferential_isSmooth b _ _ (flatD_isSmooth _ hA)
    · simp only [flatLaplacian,h,dite_false]
      exact flatZero_isSmooth
  | succ k =>
    by_cases h : k+2≤n
    · rw [flatLaplacian_positive_eq b h]
      exact flatAdd_isSmooth _ _ (flatD_isSmooth _ (flatCodifferential_isSmooth b hk _ hA))
        (flatCodifferential_isSmooth b h _ (flatD_isSmooth _ hA))
    · simp only [flatLaplacian,h,dite_false,add_zero]
      exact flatD_isSmooth _ (flatCodifferential_isSmooth b hk _ hA)

def smoothFlatStar (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (A : SmoothFlatForm E k) : SmoothFlatForm E l :=
  ⟨flatStar b h A.1,flatStar_isSmooth b h A.1 A.2⟩

def smoothFlatLaplacian (b : Basis (Fin n) ℝ E) (hk : k≤n)
    (A : SmoothFlatForm E k) : SmoothFlatForm E k :=
  ⟨flatLaplacian b k hk A.1,flatLaplacian_isSmooth b hk A.1 A.2⟩

/-- The operator equality literally on the smooth spaces
Ωᵏ(ℝⁿ) → Ωⁿ⁻ᵏ(ℝⁿ), without assuming closure under either operator. -/
theorem smooth_euclidean_flatLaplacian_star (h : k+l=n) :
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (smoothFlatLaplacian b (show l≤n by omega)) ∘ smoothFlatStar b h =
      smoothFlatStar b h ∘ smoothFlatLaplacian b (show k≤n by omega) := by
  funext A
  apply Subtype.ext
  exact euclidean_flatLaplacian_star h A.1

#print axioms flatLaplacian_isSmooth
#print axioms smooth_euclidean_flatLaplacian_star

end CannasHarness.Smooth.Ch17HodgeLaplacianStar
