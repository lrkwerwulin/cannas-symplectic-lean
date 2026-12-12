import CannasHarness.Chapter28ActualSymplecticMetricSkew

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualSymplecticPositivePolarComplex
open CannasHarness.Chapter28ActualSymplecticMetricSkew

variable {E:Type} [AddCommGroup E] [Module ℝ E]

/-- The real linear complex map using the actual raised skew
operator and the inverse square root of its actual negative square. -/
def actualSymplecticPolarJ (A K:E→ₗ[ℝ]E) : E→ₗ[ℝ]E := A.comp K

/-- Once the actual positive inverse root is verified, the precise
sign convention B(x,y)=g(Ax,y) makes J=A K compatible. No assertion
of a root's existence belongs to this isolated algebraic implication. -/
theorem actualSymplecticPolarJ_properties (g B:BilinForm ℝ E) (A K:E→ₗ[ℝ]E)
    (hG:∀x y:E,g x y=g y x) (hB:∀x y:E,g (A x) y=B x y)
    (hAi:Injective A) (hA:∀x y:E,g (A x) y= -g x (A y))
    (hKS:∀x y:E,g (K x) y=g x (K y)) (hKP:∀x:E,x≠0→0<g (K x) x)
    (hInv:∀x:E,K (K (actualSkewPositiveSquare A x))=x)
    (hKA:∀x:E,K (A x)=A (K x)) (hKT:∀x:E,K (actualSkewPositiveSquare A x)=actualSkewPositiveSquare A (K x)) :
    let J := actualSymplecticPolarJ A K
    (∀x:E,J (J x)= -x) ∧
    (∀x y:E,g (J x) (J y)=g x y) ∧ (∀x y:E,B (J x) (J y)=B x y) ∧
    (∀x y:E,B x (J y)=B y (J x)) ∧ ∀x:E,x≠0→0<B x (J x) := by
  let J := actualSymplecticPolarJ A K
  let T := actualSkewPositiveSquare A
  have hKTK (x:E) : K (T (K x))=x :=
    (congrArg K (hKT x).symm).trans (hInv x)
  have hAJ (x:E) : A (J x)=J (A x) := (congrArg A (hKA x)).symm
  have hJ (x:E) : J (J x)= -x := by
    change A (K (A (K x)))= -x
    calc
      A (K (A (K x)))=A (A (K (K x))) := congrArg A (hKA (K x))
      _= -T (K (K x)) := (neg_neg _).symm
      _= -x := by rw [←hKT (K x),hKTK]
  have hJO (x y:E) : g (J x) (J y)=g x y := by
    calc
      g (J x) (J y)=g (A (K x)) (A (K y)) := rfl
      _=g (T (K x)) (K y) := (actualSkewPositiveSquare_pair g A hA (K x) (K y)).symm
      _=g (K (T (K x))) y := (hKS (T (K x)) y).symm
      _=g x y := by rw [hKTK]
  have hJB (x y:E) : B (J x) (J y)=B x y := by
    rw [←hB,←hB,hAJ,hJO]
  have hEval (x y:E) : B x (J y)=g (K (A x)) (A y) := by
    rw [←hB]
    change g (A x) (A (K y))=g (K (A x)) (A y)
    rw [←hKA,hKS]
  refine ⟨hJ,hJO,hJB,?_,?_⟩
  · intro x y
    rw [hEval,hEval,hKS (A x) (A y),hG (A x) (K (A y))]
  · intro x hx
    rw [hEval]
    exact hKP _ (fun h↦hx (hAi (h.trans A.map_zero.symm)))

/-- If both constructed factors commute with an actual linear
symmetry, so does the compatible complex structure itself. -/
theorem actualSymplecticPolarJ_commutes (A K R:E→ₗ[ℝ]E)
    (hA:∀x:E,A (R x)=R (A x)) (hK:∀x:E,K (R x)=R (K x)) (x:E) :
    actualSymplecticPolarJ A K (R x)=R (actualSymplecticPolarJ A K x) := by
  change A (K (R x))=R (A (K x))
  rw [hK,hA]

#print axioms actualSymplecticPolarJ_properties
#print axioms actualSymplecticPolarJ_commutes
end CannasHarness.Chapter28ActualSymplecticPositivePolarComplex
