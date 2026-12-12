import CannasHarness.Chapter28ActualPositiveMetricRayleigh
import CannasHarness.Chapter28ActualOrbitSymplecticSubspace
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualPositiveMetricEigenbasis
open CannasHarness.Chapter28ActualPositiveMetricRayleigh
open CannasHarness.Chapter28ActualSymplecticMetricSkew
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U

/-- Work with the actual eigenvectors of the same real operator,
not a supplied diagonal model or pre-existing spectrum. -/
def actualRealEigenvectors (T:E→ₗ[ℝ]E) : Set E := {x|∃r:ℝ,T x=r • x}

/-- Their span is the entire finite-dimensional space: if there
were a nonzero metric-orthogonal complement, restrict the actual
symmetric operator there and obtain another actual eigenvector
by the compact Rayleigh construction. -/
theorem actualPositiveMetric_eigenvectors_span (g:BilinForm ℝ E) (T:E→ₗ[ℝ]E)
    (hSym:∀x y:E,g x y=g y x) (hPos:∀x:E,x≠0→0<g x x)
    (hT:∀x y:E,g (T x) y=g x (T y)) :
    Submodule.span ℝ (actualRealEigenvectors T)=⊤ := by
  let S := Submodule.span ℝ (actualRealEigenvectors T)
  let V := Sᵒ[g]
  have hG : g.IsRefl := fun x y hh↦(hSym y x).trans hh
  have hSpos (x:S) (hx:x≠0) : 0<(g.restrict S) x x :=
    hPos x.val (fun h↦hx (Subtype.ext h))
  have hS : (g.restrict S).Nondegenerate := actualPositiveMetric_nondegenerate (g.restrict S) hSpos
  have hSV : IsCompl S V := actualSymplecticSummand_isCompl_ortho g hG S hS
  have hTS (x:E) (hx:x∈S) : T x∈S := by
    refine Submodule.span_induction (p:=fun x _↦T x∈S) ?_ ?_ ?_ ?_ hx
    · intro y hy
      obtain ⟨r,hr⟩ := hy
      rw [hr]
      exact S.smul_mem r (Submodule.subset_span (show y∈actualRealEigenvectors T from ⟨r,hr⟩))
    · rw [map_zero]
      exact S.zero_mem
    · intro u v _ _ hu hv
      rw [map_add]
      exact S.add_mem hu hv
    · intro a u _ hu
      rw [map_smul]
      exact S.smul_mem a hu
  have hTV (x:V) : T x.val∈V := by
    intro y hy
    change g y (T x.val)=0
    rw [←hT]
    exact x.property (T y) (hTS y hy)
  let Tv : V→ₗ[ℝ]V := (T.comp V.subtype).codRestrict V hTV
  have hVP (x:V) (hx:x≠0) : 0<(g.restrict V) x x :=
    hPos x.val (fun h↦hx (Subtype.ext h))
  change S=⊤
  by_contra hTop
  have hV : V≠⊥ := by
    intro hd
    have h := hSV.sup_eq_top
    rw [hd,sup_bot_eq] at h
    exact hTop h
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hne' : (⟨v,hv⟩:V)≠0 := fun h↦hne (congrArg Subtype.val h)
  obtain ⟨x,r,hx,hEq⟩ := exists_actualPositiveMetric_eigenvector (g.restrict V) Tv
    (fun a b↦hSym a.val b.val) hVP (fun a b↦hT a.val b.val) hne'
  have he : T x.val=r • x.val := congrArg (fun x:V↦x.val) hEq
  have hIn : x.val∈S := Submodule.subset_span (show x.val∈actualRealEigenvectors T from ⟨r,he⟩)
  exact hx (Subtype.ext (Submodule.disjoint_def.mp hSV.disjoint x.val hIn x.property))

/-- An actual finite eigenbasis of the same real positive symmetric
operator. Strict positivity of every actual eigenvalue is derived,
including repeated values as separate basis vectors. -/
theorem exists_actualPositiveMetric_eigenbasis (g:BilinForm ℝ E) (T:E→ₗ[ℝ]E)
    (hSym:∀x y:E,g x y=g y x) (hPos:∀x:E,x≠0→0<g x x)
    (hT:∀x y:E,g (T x) y=g x (T y)) (hPosT:∀x:E,x≠0→0<g (T x) x) :
    ∃(ι:Type)(b:Basis ι ℝ E),Finite ι ∧
      ∃r:ι→ℝ,(∀i:ι,0<r i) ∧ ∀i:ι,T (b i)=r i • b i := by
  have hS : (⊤:Submodule ℝ E)≤Submodule.span ℝ (actualRealEigenvectors T) :=
    (actualPositiveMetric_eigenvectors_span g T hSym hPos hT).ge
  let b := Basis.ofSpan hS
  have hb (i) : b i∈actualRealEigenvectors T := Basis.ofSpan_subset hS ⟨i,rfl⟩
  choose r hr using hb
  refine ⟨_,b,Module.Finite.finite_basis b,r,?_,hr⟩
  intro i
  have hp := hPosT (b i) (b.ne_zero i)
  rw [hr i,map_smul,LinearMap.smul_apply,smul_eq_mul] at hp
  exact (mul_pos_iff_of_pos_right (hPos _ (b.ne_zero i))).mp hp

#print axioms actualPositiveMetric_eigenvectors_span
#print axioms exists_actualPositiveMetric_eigenbasis
end CannasHarness.Chapter28ActualPositiveMetricEigenbasis
