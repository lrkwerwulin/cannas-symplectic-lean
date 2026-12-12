import CannasHarness.Chapter28IntegerTorusKernel
import CannasHarness.Chapter29NativePivotPhaseSmoothness
import Mathlib.Geometry.Manifold.LocalDiffeomorph
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29IntegralBasisCircleMarking
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29NativePivotPhaseSmoothness

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {m n : ℕ}
  (Gamma : AddSubgroup D) (A : Basis (Fin m) ℤ Gamma) (B : Basis (Fin n) ℤ Gamma)
  (RA : Basis (Fin m) ℝ D) (RB : Basis (Fin n) ℝ D)
  (hA : ∀i,RA i=(A i).val) (hB : ∀i,RB i=(B i).val)

/-- A literal finite monomial map from the circle product marked by one
ORIGINAL lattice basis to the product marked by another. -/
def integralBasisCircleMap : (Fin m→Circle)→*(Fin n→Circle) :=
  literalIntegerTorusMap (fun i j↦B.repr (A i) j)

local notation "rho" => integralBasisCircleMap Gamma A B

/-- Exact native angular product for a direction in the original real
vector space in a stated frame. c=2pi is the textbook period-one scale. -/
def basedNativeCircleExp (c : ℝ) (v : D) : Fin m→Circle :=
  nativeProductExp (fun k↦c*RA.coord k v)

include hA hB in
theorem integralBasisCircleMap_real_column (i : Fin m) (j : Fin n) :
    (B.repr (A i) j : ℝ)=RB.coord j (RA i) := by
  have hh := congrArg (fun z : Gamma↦Gamma.subtype z) (B.sum_repr (A i))
  have h : RA i=∑k : Fin n,(B.repr (A i) k : ℝ)•RB k := by
    simpa only [map_sum,map_zsmul,AddSubgroup.subtype_apply,←Int.cast_smul_eq_zsmul ℝ,hA,hB] using hh.symm
  simpa [map_sum,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] using
    (congrArg (RB.coord j) h).symm

include hA hB in
/-- No renaming of the angular group: the literal monomial map sends
the exponential of the SAME original direction to the other marking,
including the exact common 2pi normalization when c=2pi. -/
theorem integralBasisCircleMap_exp (c : ℝ) (v : D) :
    rho (basedNativeCircleExp RA c v)=basedNativeCircleExp RB c v := by
  let a : Fin m→ℝ := fun k↦c*RA.coord k v
  change literalIntegerTorusMap (fun i j↦B.repr (A i) j) (nativeProductExp a)=_
  rw [literalIntegerTorusMap_exp]
  funext j
  change Circle.exp (∑i : Fin m,(B.repr (A i) j : ℝ)*a i)=Circle.exp (c*RB.coord j v)
  congr 1
  have h := congrArg (RB.coord j) (RA.sum_repr v)
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  rw [←h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integralBasisCircleMap_real_column Gamma A B RA RB hA hB]
  dsimp only [a]
  simp only [Basis.coord_apply]
  ring

/-- Actual simultaneous surjectivity on the entire product, not a
pointwise choice of a continuous logarithm or an unproved chart. -/
theorem basedNativeCircleExp_surjective (c : ℝ) (hc : c≠0) :
    Function.Surjective (basedNativeCircleExp RA c) := by
  classical
  intro t
  choose a ha using fun i : Fin m↦Circle.exp_surjective (t i)
  let v := ∑i : Fin m,(a i/c)•RA i
  refine ⟨v,?_⟩
  funext i
  have h : RA.coord i v=a i/c := by
    dsimp only [v]
    rw [map_sum]
    simp [map_smul,smul_eq_mul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  change Circle.exp (c*RA.coord i v)=t i
  rw [h,mul_comm c (a i/c),div_mul_cancel₀ _ hc,ha]

include hA hB in
/-- Exact group equivalence of actual Circle products, both maps fixed
as genuine signed monomials. All angular values are covered by the
previous genuine product exponential result. -/
def integralBasisCircleEquiv : (Fin m→Circle)≃*(Fin n→Circle) where
  toFun := rho
  invFun := integralBasisCircleMap Gamma B A
  map_mul' := (rho).map_mul
  left_inv t := by
    obtain ⟨v,rfl⟩ := basedNativeCircleExp_surjective RA 1 one_ne_zero t
    rw [integralBasisCircleMap_exp Gamma A B RA RB hA hB,
      integralBasisCircleMap_exp Gamma B A RB RA hB hA]
  right_inv t := by
    obtain ⟨v,rfl⟩ := basedNativeCircleExp_surjective RB 1 one_ne_zero t
    rw [integralBasisCircleMap_exp Gamma B A RB RA hB hA,
      integralBasisCircleMap_exp Gamma A B RA RB hA hB]

omit [NormedSpace ℝ D] in
theorem integralBasisCircleMap_contMDiff :
    letI := standardCircleProductChartedSpace (Fin m)
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,CircleProductModel (Fin m)) 𝓘(ℝ,CircleProductModel (Fin n)) ∞ rho := by
  letI := standardCircleProductChartedSpace (Fin m)
  letI := standardCircleProductChartedSpace (Fin n)
  apply standardCircleProduct_contMDiff_of_coords (Fin n)
  intro j
  exact nativeCircleProduct_monomial_contMDiff (Fin m) (fun i↦B.repr (A i) j)

def integralBasisCircleTopologicalEquiv : (Fin m→Circle)≃ₜ*(Fin n→Circle) := by
  letI := standardCircleProductChartedSpace (Fin m)
  letI := standardCircleProductChartedSpace (Fin n)
  exact ⟨integralBasisCircleEquiv Gamma A B RA RB hA hB,
    (integralBasisCircleMap_contMDiff Gamma A B).continuous,
    (integralBasisCircleMap_contMDiff Gamma B A).continuous⟩
/-- SAME actual multiplicative equivalence, both directions native
smooth in the respective stock product Circle atlases. -/
def integralBasisCircleDiffeomorph :
    letI := standardCircleProductChartedSpace (Fin m)
    letI := standardCircleProductChartedSpace (Fin n)
    (Fin m→Circle)≃ₘ⟮𝓘(ℝ,CircleProductModel (Fin m)),𝓘(ℝ,CircleProductModel (Fin n))⟯(Fin n→Circle) := by
  letI := standardCircleProductChartedSpace (Fin m)
  letI := standardCircleProductChartedSpace (Fin n)
  exact ⟨(integralBasisCircleEquiv Gamma A B RA RB hA hB).toEquiv,
    integralBasisCircleMap_contMDiff Gamma A B,integralBasisCircleMap_contMDiff Gamma B A⟩

/-- The actual native identity derivative is an isomorphism, not a
continuous-group-isomorphism to Lie-isomorphism inference. -/
def integralBasisCircleLieEquiv : CircleProductModel (Fin m)≃L[ℝ]CircleProductModel (Fin n) := by
  letI := standardCircleProductChartedSpace (Fin m)
  letI := standardCircleProductChartedSpace (Fin n)
  exact (integralBasisCircleDiffeomorph Gamma A B RA RB hA hB).mfderivToContinuousLinearEquiv
    (by simp) (1 : Fin m→Circle)

theorem integralBasisCircleLieEquiv_actual_derivative :
    letI := standardCircleProductChartedSpace (Fin m)
    letI := standardCircleProductChartedSpace (Fin n)
    (integralBasisCircleLieEquiv Gamma A B RA RB hA hB :
      CircleProductModel (Fin m)→L[ℝ]CircleProductModel (Fin n))=
      mfderiv 𝓘(ℝ,CircleProductModel (Fin m)) 𝓘(ℝ,CircleProductModel (Fin n)) rho 1 := by
  letI := standardCircleProductChartedSpace (Fin m)
  letI := standardCircleProductChartedSpace (Fin n)
  exact (integralBasisCircleDiffeomorph Gamma A B RA RB hA hB).mfderivToContinuousLinearEquiv_coe (x := (1 : Fin m→Circle))
    (by simp)

end CannasHarness.Chapter29IntegralBasisCircleMarking
