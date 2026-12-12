import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualRealDiagonalInverseRoot

variable {ι E:Type} [AddCommGroup E] [Module ℝ E]

/-- An explicit real diagonal functional operator in an actual
eigenbasis. All the formulas are on the unchanged vector space. -/
def actualRealDiagonalOperator (b:Basis ι ℝ E) (r:ι→ℝ) (f:ℝ→ℝ) : E→ₗ[ℝ]E :=
  b.constr ℝ (fun i↦f (r i) • b i)

theorem actualRealDiagonalOperator_basis (b:Basis ι ℝ E) (r:ι→ℝ) (f:ℝ→ℝ) (i:ι) :
    actualRealDiagonalOperator b r f (b i)=f (r i) • b i :=
  b.constr_basis ℝ _ i

theorem actualRealDiagonalOperator_coord (b:Basis ι ℝ E) (r:ι→ℝ) (f:ℝ→ℝ) (x:E) (i:ι) :
    b.repr (actualRealDiagonalOperator b r f x) i=f (r i)*b.repr x i := by
  classical
  let T := actualRealDiagonalOperator b r f
  have h : (b.coord i).comp T=f (r i) • b.coord i := by
    apply b.ext
    intro j
    change b.repr (T (b j)) i=f (r i)*b.repr (b j) i
    rw [actualRealDiagonalOperator_basis,map_smul,Finsupp.smul_apply,smul_eq_mul,b.repr_self_apply]
    by_cases he:j=i
    · subst j
      rfl
    · rw [if_neg he,mul_zero,mul_zero]
  exact DFunLike.congr_fun h x

/-- The diagonal function acts correctly on EVERY vector of an
actual eigenspace, including all repeated occurrences of a weight
in the chosen basis. -/
theorem actualRealDiagonalOperator_eigen (b:Basis ι ℝ E) (r:ι→ℝ) (T:E→ₗ[ℝ]E)
    (hT:∀i:ι,T (b i)=r i • b i) (f:ℝ→ℝ) (x:E) (a₀:ℝ) (hx:T x=a₀ • x) :
    actualRealDiagonalOperator b r f x=f a₀ • x := by
  have he : actualRealDiagonalOperator b r id=T := b.ext (fun i↦
    (actualRealDiagonalOperator_basis b r id i).trans (hT i).symm)
  apply b.ext_elem
  intro i
  have h := actualRealDiagonalOperator_coord b r id x i
  rw [he,hx,map_smul,Finsupp.smul_apply,smul_eq_mul] at h
  change a₀*b.repr x i=r i*b.repr x i at h
  rw [actualRealDiagonalOperator_coord,map_smul,Finsupp.smul_apply,smul_eq_mul]
  by_cases hi:r i=a₀
  · rw [hi]
  · have hz : (r i-a₀)*b.repr x i=0 := by rw [sub_mul,←h,sub_self]
    rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hi),mul_zero,mul_zero]

/-- A linear map commuting with T preserves each of its true
eigenspaces, hence commutes with the explicit diagonal function
without any choice independence assumption for the basis. -/
theorem actualRealDiagonalOperator_commutes (b:Basis ι ℝ E) (r:ι→ℝ) (T R:E→ₗ[ℝ]E)
    (hT:∀i:ι,T (b i)=r i • b i) (hR:∀x:E,T (R x)=R (T x)) (f:ℝ→ℝ) (x:E) :
    actualRealDiagonalOperator b r f (R x)=R (actualRealDiagonalOperator b r f x) := by
  let Q := actualRealDiagonalOperator b r f
  have he : Q.comp R=R.comp Q := by
    apply b.ext
    intro i
    have hi : T (R (b i))=r i • R (b i) := by rw [hR,hT,map_smul]
    change Q (R (b i))=R (Q (b i))
    rw [actualRealDiagonalOperator_eigen b r T hT f (R (b i)) (r i) hi,
      actualRealDiagonalOperator_basis,map_smul]
  exact DFunLike.congr_fun he x

theorem actualRealDiagonalOperator_selfAdjoint (g:BilinForm ℝ E) (b:Basis ι ℝ E)
    (r:ι→ℝ) (T:E→ₗ[ℝ]E) (hT:∀i:ι,T (b i)=r i • b i)
    (hS:∀x y:E,g (T x) y=g x (T y)) (f:ℝ→ℝ) (x y:E) :
    g (actualRealDiagonalOperator b r f x) y=g x (actualRealDiagonalOperator b r f y) := by
  let Q := actualRealDiagonalOperator b r f
  have he : g.comp Q LinearMap.id=g.comp LinearMap.id Q := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change g (Q (b i)) (b j)=g (b i) (Q (b j))
    rw [actualRealDiagonalOperator_basis,actualRealDiagonalOperator_basis,map_smul,LinearMap.smul_apply,map_smul]
    change f (r i)*g (b i) (b j)=f (r j)*g (b i) (b j)
    by_cases hij:r i=r j
    · rw [hij]
    · have hh := hS (b i) (b j)
      rw [hT i,hT j,map_smul,LinearMap.smul_apply,map_smul] at hh
      change r i*g (b i) (b j)=r j*g (b i) (b j) at hh
      have hz : (r i-r j)*g (b i) (b j)=0 := by rw [sub_mul,hh,sub_self]
      rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hij),mul_zero,mul_zero]
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

theorem actualRealDiagonalOperator_injective (b:Basis ι ℝ E) (r:ι→ℝ) (f:ℝ→ℝ)
    (hf:∀i:ι,f (r i)≠0) : Injective (actualRealDiagonalOperator b r f) := by
  intro x y he
  apply b.ext_elem
  intro i
  have h := congrArg (fun z:E↦b.repr z i) he
  rw [actualRealDiagonalOperator_coord,actualRealDiagonalOperator_coord] at h
  exact mul_left_cancel₀ (hf i) h

/-- An actual positive inverse square root, using square roots of
the attained positive real eigenvalues only. It is symmetric for
the original metric and commutes with every map commuting with T.
The auxiliary fourth-root operator proves strict positivity
without any assumption that the chosen basis was orthonormal. -/
theorem exists_actualRealPositiveInverseRoot_of_basis (g:BilinForm ℝ E)
    (b:Basis ι ℝ E) (r:ι→ℝ) (T:E→ₗ[ℝ]E) (hT:∀i:ι,T (b i)=r i • b i)
    (hS:∀x y:E,g (T x) y=g x (T y)) (hPos:∀x:E,x≠0→0<g x x) (hr:∀i:ι,0<r i) :
    ∃K:E→ₗ[ℝ]E,(∀x y:E,g (K x) y=g x (K y)) ∧
      (∀x:E,x≠0→0<g (K x) x) ∧ (∀x:E,K (K (T x))=x) ∧
      ∀(R:E→ₗ[ℝ]E), (∀x:E,T (R x)=R (T x))→∀x:E,K (R x)=R (K x) := by
  let f (a:ℝ) := (Real.sqrt a)⁻¹
  let q (a:ℝ) := Real.sqrt (f a)
  let K := actualRealDiagonalOperator b r f
  let Q := actualRealDiagonalOperator b r q
  have hf (i:ι) : 0<f (r i) := inv_pos.mpr (Real.sqrt_pos.2 (hr i))
  have hq (i:ι) : 0<q (r i) := Real.sqrt_pos.2 (hf i)
  have hQ : Injective Q := actualRealDiagonalOperator_injective b r q (fun i↦(hq i).ne')
  have hSq : Q.comp Q=K := by
    apply b.ext
    intro i
    change Q (Q (b i))=K (b i)
    rw [actualRealDiagonalOperator_basis,map_smul,actualRealDiagonalOperator_basis,
      actualRealDiagonalOperator_basis,smul_smul,Real.mul_self_sqrt (hf i).le]
  have hInverse : K.comp (K.comp T)=LinearMap.id := by
    apply b.ext
    intro i
    change K (K (T (b i)))=b i
    rw [hT,map_smul,map_smul,actualRealDiagonalOperator_basis,map_smul,
      actualRealDiagonalOperator_basis,smul_smul,smul_smul]
    have hr' : r i*f (r i)*f (r i)=1 := by
      have hsn : Real.sqrt (r i)≠0 := (Real.sqrt_pos.2 (hr i)).ne'
      dsimp only [f]
      field_simp [hsn]
      exact (Real.sq_sqrt (hr i).le).symm
    rw [hr',one_smul]
  refine ⟨K,actualRealDiagonalOperator_selfAdjoint g b r T hT hS f,?_,
    fun x↦DFunLike.congr_fun hInverse x,?_⟩
  · intro x hx
    have hxq : Q x≠0 := fun h↦hx (hQ (h.trans Q.map_zero.symm))
    calc
      0<g (Q x) (Q x) := hPos _ hxq
      _=g (K x) x := by
        rw [←hSq]
        exact (actualRealDiagonalOperator_selfAdjoint g b r T hT hS q (Q x) x).symm
  · intro R hR x
    exact actualRealDiagonalOperator_commutes b r T R hT hR f x

#print axioms actualRealDiagonalOperator_eigen
#print axioms actualRealDiagonalOperator_commutes
#print axioms exists_actualRealPositiveInverseRoot_of_basis
end CannasHarness.Chapter28ActualRealDiagonalInverseRoot
