import CannasHarness.CodexAIGCChapter30NativeCartanComplexGrading

/-! Genuine homogeneous complex polynomial tensor cohomology, computed
by scalar-extending the graded deformation retraction. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
noncomputable section
open scoped Polynomial TensorProduct
open TensorProduct

namespace CannasHarness.Smooth.Ch30CartanPrincipal

section Transport

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem complexCartanTensor_square_zero (d ins : V →ₗ[ℝ] V)
    (h : ∀ x, realPolynomialCartanD d ins (realPolynomialCartanD d ins x) = 0)
    (p : Polynomial ℂ ⊗[ℝ] V) :
    actualComplexCartanTensorD d ins (actualComplexCartanTensorD d ins p) = 0 := by
  let L := complexCartanBaseChangeEquiv (V := V)
  obtain ⟨q,rfl⟩ := L.surjective p
  have hh (q' : ℂ ⊗[ℝ] PolyCoeff V) :
      actualComplexCartanTensorD d ins (L q') = L ((realPolynomialCartanD d ins).baseChange ℂ q') :=
    complexCartanBaseChange_chain d ins q'
  rw [hh,hh,baseChange_square_zero (realPolynomialCartanD d ins) h,map_zero]

theorem actualComplexCartanTensor_raises (h : ℤ → Submodule ℝ V)
    (d ins : V →ₗ[ℝ] V) (hd : DDegree (polyGrade h) (realPolynomialCartanD d ins)) :
    DDegree (complexTensorGrade h) (actualComplexCartanTensorD d ins) := by
  intro j p hp
  let L := complexCartanBaseChangeEquiv (V := V)
  obtain ⟨q,rfl⟩ := L.surjective p
  have hq : q ∈ (polyGrade h j).baseChange ℂ := (complexTensorGrade_baseChange_iff h j q).mp hp
  have he : actualComplexCartanTensorD d ins (L q) = L ((realPolynomialCartanD d ins).baseChange ℂ q) :=
    complexCartanBaseChange_chain d ins q
  rw [he]
  exact (complexTensorGrade_baseChange_iff h (j+1) _).mpr
    (baseChange_DDgree (S := ℂ) (polyGrade h) (realPolynomialCartanD d ins) hd j q hq)

end Transport

section Cohomology

variable {A V : Type*}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup V] [Module ℝ V]

variable {g : ℤ → Submodule ℝ A} {h : ℤ → Submodule ℝ V}
  {d : A →ₗ[ℝ] A} {D ins : V →ₗ[ℝ] V}
  (L : NativeGradeRetract g (polyGrade h) d (realPolynomialCartanD D ins))

/-- Actual complex de Rham to polynomial-Cartan cochain comparison. -/
def complexCartanIncl :
    (ℂ ⊗[ℝ] A) →ₗ[ℂ] (Polynomial ℂ ⊗[ℝ] V) :=
  (complexCartanBaseChangeEquiv (V := V)).toLinearMap.comp (L.inc.baseChange ℂ)

theorem complexCartanIncl_chain (x : ℂ ⊗[ℝ] A) :
    actualComplexCartanTensorD D ins (complexCartanIncl L x) =
      complexCartanIncl L (d.baseChange ℂ x) := by
  let P := complexCartanBaseChangeEquiv (V := V)
  change actualComplexCartanTensorD D ins (P (L.inc.baseChange ℂ x)) =
    P (L.inc.baseChange ℂ (d.baseChange ℂ x))
  rw [complexCartanBaseChange_chain]
  exact congrArg P ((L.baseChange (S := ℂ)).inc_chain x)

theorem complexCartanIncl_grade (j : ℤ) (x : ℂ ⊗[ℝ] A)
    (hx : x ∈ (g j).baseChange ℂ) : complexCartanIncl L x ∈ complexTensorGrade h j :=
  (complexTensorGrade_baseChange_iff h j _).mpr ((L.baseChange (S := ℂ)).inc_grade j x hx)

/-- Transport the actual scalar-extended contraction through the
complex polynomial tensor, not only an isomorphism of abstract modules. -/
def complexCartanRetraction :
    NativeGradeRetract (fun i => (g i).baseChange ℂ) (complexTensorGrade h)
      (d.baseChange ℂ) (actualComplexCartanTensorD D ins) := by
  let T := complexCartanBaseChangeEquiv (V := V)
  let B := L.baseChange (S := ℂ)
  let c := actualComplexCartanTensorD D ins
  let e := (realPolynomialCartanD D ins).baseChange ℂ
  have hT (x : ℂ ⊗[ℝ] PolyCoeff V) : c (T x) = T (e x) :=
    complexCartanBaseChange_chain D ins x
  refine ⟨complexCartanIncl L, B.ret.comp T.symm.toLinearMap,
    T.toLinearMap.comp (B.hom.comp T.symm.toLinearMap), complexCartanIncl_chain L,
    ?_, ?_, ?_, complexCartanIncl_grade L, ?_, ?_⟩
  · intro u
    obtain ⟨x,rfl⟩ := T.surjective u
    change d.baseChange ℂ (B.ret (T.symm (T x))) = B.ret (T.symm (c (T x)))
    rw [hT,T.symm_apply_apply,T.symm_apply_apply]
    exact B.ret_chain x
  · intro u
    change B.ret (T.symm (T (B.inc u))) = u
    rw [T.symm_apply_apply]
    exact B.ret_inc u
  · intro u
    obtain ⟨x,rfl⟩ := T.surjective u
    change c (T (B.hom (T.symm (T x)))) + T (B.hom (T.symm (c (T x)))) =
      T x - T (B.inc (B.ret (T.symm (T x))))
    rw [T.symm_apply_apply,hT (B.hom x),hT x,T.symm_apply_apply,← map_add,← map_sub]
    exact congrArg T (B.hom_eq x)
  · intro j u hu
    obtain ⟨x,rfl⟩ := T.surjective u
    change B.ret (T.symm (T x)) ∈ (g j).baseChange ℂ
    rw [T.symm_apply_apply]
    exact B.ret_grade j x ((complexTensorGrade_baseChange_iff h j x).mp hu)
  · intro j u hu
    obtain ⟨x,rfl⟩ := T.surjective u
    change T (B.hom (T.symm (T x))) ∈ complexTensorGrade h (j-1)
    rw [T.symm_apply_apply]
    exact (complexTensorGrade_baseChange_iff h (j-1) _).mpr
      (B.hom_grade j x ((complexTensorGrade_baseChange_iff h j x).mp hu))

variable (hd : ∀ x, d (d x) = 0)
    (hc : ∀ x, realPolynomialCartanD D ins (realPolynomialCartanD D ins x) = 0)
    (gd : DDegree g d) (gc : DDegree (polyGrade h) (realPolynomialCartanD D ins))

/-- Actual complex-linear graded cohomology comparison; both sides are
the genuine kernel/range quotients of their genuine differentials. -/
def complexCartanCohomEquiv (j : ℤ) :
    actualDegreeH (fun i => (g i).baseChange ℂ) (d.baseChange ℂ)
      (baseChange_square_zero d hd) (baseChange_DDgree g d gd) j ≃ₗ[ℂ]
    actualDegreeH (complexTensorGrade h) (actualComplexCartanTensorD D ins)
      (complexCartanTensor_square_zero D ins hc) (actualComplexCartanTensor_raises h D ins gc) j :=
  (complexCartanRetraction L).cohomEquiv
    (baseChange_square_zero d hd) (complexCartanTensor_square_zero D ins hc)
    (baseChange_DDgree g d gd) (actualComplexCartanTensor_raises h D ins gc) j

theorem complexCartanCohomEquiv_mk (j : ℤ)
    (x : degreeCycles (fun i => (g i).baseChange ℂ) (d.baseChange ℂ) j) :
    complexCartanCohomEquiv L hd hc gd gc j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (mapDegreeCycles (fun i => (g i).baseChange ℂ) (complexTensorGrade h) _
        (actualComplexCartanTensorD D ins) (complexCartanIncl L)
        (complexCartanIncl_chain L) (complexCartanIncl_grade L) j x) := rfl

end Cohomology

end CannasHarness.Smooth.Ch30CartanPrincipal
