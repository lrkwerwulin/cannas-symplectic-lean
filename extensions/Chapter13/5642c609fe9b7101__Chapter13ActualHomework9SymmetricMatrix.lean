import CannasHarness.Chapter13ActualHomework9LagrangianGraph
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Basis

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6700000
noncomputable section

open Set Function Module
namespace CannasHarness.Smooth.HW09ActualPsi

universe u w
variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Use the perfect cross-pairing, with the order of the book's graph formula:
the form of a slope is (u,v) ↦ Ω(Su,v). -/
def bookSlopeToForm (Ω : LinearMap.BilinForm ℝ V)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) :
    (R.1→ₗ[ℝ]L₀) ≃ LinearMap.BilinForm ℝ R.1 := by
  let e := bookLagrangianCrossPairingEquiv Ω R.1 L₀ hR hL₀ R.2.disjoint.symm
  refine ⟨fun S => -(e.toLinearMap.comp S),fun B => -(e.symm.toLinearMap.comp B),?_,?_⟩
  · intro S
    apply LinearMap.ext
    intro u
    change -(e.symm (-(e (S u))))=S u
    rw [map_neg,neg_neg,e.symm_apply_apply]
  · intro B
    apply LinearMap.ext
    intro u
    change -(e (-(e.symm (B u))))=B u
    rw [map_neg,neg_neg,e.apply_symm_apply]

theorem bookSlopeToForm_apply (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1)
    (S : R.1→ₗ[ℝ]L₀) (u v : R.1) :
    bookSlopeToForm Ω L₀ hL₀ R hR S u v=Ω (S u) v := by
  change -(Ω (v : V) (S u : V))=_
  exact alt.neg_eq (v : V) (S u : V)

section Matrices

variable {ι : Type w} [Fintype ι] [DecidableEq ι]
variable {E : Type u} [AddCommGroup E] [Module ℝ E]

theorem bookFormMatrixEntry (b : Basis ι ℝ E) (B : LinearMap.BilinForm ℝ E) (i j : ι) :
    LinearMap.toMatrix b b.dualBasis B i j=B (b j) (b i) := by
  rw [LinearMap.toMatrix_apply,b.dualBasis_repr]

def BookSymmetricMatrices (ι : Type w) :=
  {A : Matrix ι ι ℝ // ∀ i j, A i j=A j i}

theorem bookFormMatrix_symmetric_iff (b : Basis ι ℝ E) (B : LinearMap.BilinForm ℝ E) :
    (∀ i j, LinearMap.toMatrix b b.dualBasis B i j=LinearMap.toMatrix b b.dualBasis B j i) ↔
      ∀ u v, B u v=B v u := by
  constructor
  · intro h
    have hf : B=B.flip := by
      apply b.ext
      intro i
      apply b.ext
      intro j
      change B (b i) (b j)=B (b j) (b i)
      simpa only [bookFormMatrixEntry] using h j i
    intro u v
    exact congrArg (fun f : LinearMap.BilinForm ℝ E => f u v) hf
  · intro h i j
    simpa only [bookFormMatrixEntry] using h (b j) (b i)

def bookSlopeMatrix (Ω : LinearMap.BilinForm ℝ V)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1) :
    (R.1→ₗ[ℝ]L₀) ≃ Matrix ι ι ℝ :=
  (bookSlopeToForm Ω L₀ hL₀ R hR).trans (LinearMap.toMatrix b b.dualBasis).toEquiv

theorem bookSlopeMatrix_apply (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1)
    (S : R.1→ₗ[ℝ]L₀) (i j : ι) :
    bookSlopeMatrix Ω L₀ hL₀ R hR b S i j=Ω (S (b j)) (b i) := by
  change LinearMap.toMatrix b b.dualBasis (bookSlopeToForm Ω L₀ hL₀ R hR S) i j=_
  rw [bookFormMatrixEntry,bookSlopeToForm_apply Ω alt]

theorem bookSlopeMatrix_symmetric_iff (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1)
    (S : R.1→ₗ[ℝ]L₀) :
    (∀ i j, bookSlopeMatrix Ω L₀ hL₀ R hR b S i j=
      bookSlopeMatrix Ω L₀ hL₀ R hR b S j i) ↔ ∀ u v : R.1, Ω (S u) v=Ω (S v) u := by
  simpa only [bookSlopeMatrix_apply Ω alt,bookFormMatrixEntry,bookSlopeToForm_apply Ω alt] using
    bookFormMatrix_symmetric_iff b (bookSlopeToForm Ω L₀ hL₀ R hR S)

def bookSymmetricGraphSlopes_matrixEquiv (Ω : LinearMap.BilinForm ℝ V) (alt : Ω.IsAlt)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1) :
    BookSymmetricGraphSlopes Ω L₀ R ≃ BookSymmetricMatrices ι := by
  let e := bookSlopeMatrix Ω L₀ hL₀ R hR b
  let q := bookSlopeMatrix_symmetric_iff Ω alt L₀ hL₀ R hR b
  refine ⟨fun S => ⟨e S.1,(q S.1).mpr S.2⟩,
    fun A => ⟨e.symm A.1,(q (e.symm A.1)).mp ?_⟩,?_ ,?_⟩
  · have he := e.apply_symm_apply A.1
    change ∀ i j, e (e.symm A.1) i j=e (e.symm A.1) j i
    rw [he]
    exact A.2
  · intro S
    apply Subtype.ext
    exact e.symm_apply_apply S.1
  · intro A
    apply Subtype.ext
    exact e.apply_symm_apply A.1

/-- Actual graph coordinates of all the transverse Lagrangians, as genuine
symmetric square real matrices in any basis of the reference complement. -/
def bookLagrangianGraphMatrixEquiv (Ω : LinearMap.BilinForm ℝ V)
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1) :
    BookTransverseLagrangians Ω L₀ ≃ BookSymmetricMatrices ι :=
  (bookLagrangianGraphEquiv Ω alt hN L₀ hL₀ R hR).symm.trans
    (bookSymmetricGraphSlopes_matrixEquiv Ω alt L₀ hL₀ R hR b)

theorem bookLagrangianGraphMatrixEquiv_actual_graph (Ω : LinearMap.BilinForm ℝ V)
    (alt : Ω.IsAlt) (hN : Ω.Nondegenerate)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) (b : Basis ι ℝ R.1)
    (L : BookTransverseLagrangians Ω L₀) :
    ∃ S : R.1→ₗ[ℝ]L₀,
      (∀ v : V, v∈L.1 ↔ ∃ u : R.1, (S u : V)+(u : V)=v) ∧
      ∀ i j, (bookLagrangianGraphMatrixEquiv Ω alt hN L₀ hL₀ R hR b L).1 i j=
        Ω (S (b j)) (b i) := by
  let e := bookLagrangianGraphEquiv Ω alt hN L₀ hL₀ R hR
  let S := e.symm L
  refine ⟨S.1,?_ ,?_⟩
  · intro v
    have h := congrArg Subtype.val (e.apply_symm_apply L)
    change bookGraphSubmodule L₀ R S.1=L.1 at h
    rw [←h]
    rfl
  · intro i j
    exact bookSlopeMatrix_apply Ω alt L₀ hL₀ R hR b S.1 i j

end Matrices

theorem bookReferenceComplement_finrank (Ω : LinearMap.BilinForm ℝ V)
    (L₀ : Submodule ℝ V) (hL₀ : BookLagrangian Ω L₀)
    (R : BookComplements L₀) (hR : BookLagrangian Ω R.1) :
    finrank ℝ R.1=finrank ℝ L₀ := by
  simpa only [Subspace.dual_finrank_eq] using
    (bookLagrangianCrossPairingEquiv Ω L₀ R.1 hL₀ hR R.2.disjoint).finrank_eq

#print axioms bookSlopeToForm_apply
#print axioms bookFormMatrix_symmetric_iff
#print axioms bookLagrangianGraphMatrixEquiv
#print axioms bookLagrangianGraphMatrixEquiv_actual_graph
#print axioms bookReferenceComplement_finrank
end CannasHarness.Smooth.HW09ActualPsi
