import CannasHarness.Chapter29FiniteFacetSupportPolar
import CannasHarness.Chapter28PositiveIntegralBasisTransition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter29FiniteFacetPrimitiveBasis
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28PositiveIntegralBasisTransition

variable {Z E I J : Type} [AddCommGroup Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I] [Fintype J]
variable (lift : Z→ₗ[ℤ] E)

omit [FiniteDimensional ℝ E] in
/-- Read the actual integer coordinate after extending the basis to
real coordinates. The signed integer coefficient is retained exactly. -/
theorem actualIntegralBasis_realCoordinate
    (B : Basis I ℤ Z) (R : Basis I ℝ E) (hR : ∀ i, lift (B i)=R i)
    (z : Z) (i : I) :
    R.coord i (lift z)=(B.repr z i:ℝ) := by
  classical
  calc
    R.coord i (lift z) =
        R.coord i (lift (∑j:I,B.repr z j • B j)) :=
      congrArg (fun w:Z↦R.coord i (lift w)) (B.sum_repr z).symm
    _ = ∑j:I,(B.repr z j:ℝ) * R.coord i (R j) := by
      simp only [map_sum,map_zsmul,hR]
      apply Finset.sum_congr rfl
      intro j _
      rw [←Int.cast_smul_eq_zsmul ℝ,smul_eq_mul]
    _ = (B.repr z i:ℝ) := by
      rw [Finset.sum_eq_single i]
      · simp [Basis.coord_apply,Basis.repr_self]
      · intro j _ hj
        simp [Basis.coord_apply,Basis.repr_self,Ne.symm hj]
      · simp

omit [FiniteDimensional ℝ E] in
/-- Completely matched genuine integral primitive bases from their
positive real cone readouts, not just positive proportional rays. -/
theorem actualSupportedIntegralBases_match
    (B : Basis I ℤ Z) (C : Basis J ℤ Z) (RB : Basis I ℝ E) (RC : Basis J ℝ E)
    (hB:∀i,lift (B i)=RB i) (hC:∀j,lift (C j)=RC j)
    (support : E→Prop)
    (hSB : ∀i,support (lift (B i))) (hSC : ∀j,support (lift (C j)))
    (hReadB : ∀z:E,support z→∀i,0≤RB.coord i z)
    (hReadC : ∀z:E,support z→∀j,0≤RC.coord j z) :
    ∃e:J≃I,∀j,C j=B (e j) := by
  apply positiveIntegralBasis_exact_reindex B C
  · intro i j
    have h := hReadB (lift (C j)) (hSC j) i
    rw [actualIntegralBasis_realCoordinate lift B RB hB] at h
    exact_mod_cast h
  · intro j i
    have h := hReadC (lift (B i)) (hSB i) j
    rw [actualIntegralBasis_realCoordinate lift C RC hC] at h
    exact_mod_cast h

variable {K L : Type*}

/-- Two literal finite halfspace presentations of the SAME polytope,
at one actual vertex: both active basis lists represent the SAME
ambient integral lattice. All genuine active rows are covered, and
all chosen basis rows are active. The exact integral bases coincide
up to permutation, without an assumed correspondence or scaling. -/
theorem actualFiniteFacetPrimitiveBases_match
    (B : Basis I ℤ Z) (C : Basis J ℤ Z) (RB : Basis I ℝ E) (RC : Basis J ℝ E)
    (hB : ∀i,lift (B i)=RB i) (hC : ∀j,lift (C j)=RC j)
    (normalB : K→E) (boundB : K→ℝ) (sB : Finset K)
    (normalC : L→E) (boundC : L→ℝ) (sC : Finset L)
    (iB : I→K) (iC : J→L)
    (hIB : ∀i,iB i∈sB) (hIC : ∀j,iC j∈sC)
    (hRowB : ∀i,RB i=normalB (iB i)) (hRowC : ∀j,RC j=normalC (iC j))
    (x : E→L[ℝ]ℝ)
    (hx : x∈finiteHalfspacePolytope normalB boundB sB)
    (hP : finiteHalfspacePolytope normalB boundB sB=finiteHalfspacePolytope normalC boundC sC)
    (hAB : ∀ i,x (normalB (iB i))=boundB (iB i))
    (hAC : ∀ j,x (normalC (iC j))=boundC (iC j))
    (hCoverB : ∀k∈sB,x (normalB k)=boundB k→k∈range iB)
    (hCoverC : ∀l∈sC,x (normalC l)=boundC l→l∈range iC) :
    ∃e:J≃I,∀j,C j=B (e j) := by
  let support : E→Prop := fun v↦∀y∈finiteHalfspacePolytope normalB boundB sB,y v≤x v
  have hsB (i:I) : support (lift (B i)) := by
    intro y hy
    rw [hB,hRowB,hAB]
    exact hy (iB i) (hIB i)
  have hsC (j:J) : support (lift (C j)) := by
    intro y hy
    have hy' : y∈finiteHalfspacePolytope normalC boundC sC := hP ▸ hy
    rw [hC,hRowC,hAC]
    exact hy' (iC j) (hIC j)
  refine actualSupportedIntegralBases_match lift B C RB RC hB hC support hsB hsC ?_ ?_
  · intro v hv
    exact ((nativeFinite_support_iff_active_basis normalB boundB sB RB iB hIB hRowB
      x hx v hCoverB).mp hv).1
  · intro v hv
    have hv' : ∀y∈finiteHalfspacePolytope normalC boundC sC,y v≤x v :=
      fun y hy↦hv y (hP.symm ▸ hy)
    exact ((nativeFinite_support_iff_active_basis normalC boundC sC RC iC hIC hRowC
      x (hP ▸ hx) v hCoverC).mp hv').1

end CannasHarness.Chapter29FiniteFacetPrimitiveBasis
