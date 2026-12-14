import CannasHarness.HW23ExteriorContraction
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! Local Euclidean comparison for the actual alternating derivative
of a one-form, as an actual degree-two element of the same cotangent
exterior algebra. No chart-independence or global closure is claimed here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open ExteriorAlgebra ContinuousAlternatingMap
open scoped BigOperators

namespace CannasHarness.HW23
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type*} [Fintype J]

def evalVector (v : E) : Module.Dual ℝ (Module.Dual ℝ E) where
  toFun w := w v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evaluateTwo (u v : E) : EA (Module.Dual ℝ E) →ₗ[ℝ] ℝ :=
  algebraMapInv.toLinearMap.comp ((fibreInsert (evalVector v)).comp (fibreInsert (evalVector u)))

theorem evaluateTwo_wedge (u v : E) (a b : Module.Dual ℝ E) :
    evaluateTwo u v (ι ℝ a * ι ℝ b) = a u * b v - a v * b u := by
  change algebraMapInv (fibreInsert (evalVector v) (fibreInsert (evalVector u) (ι ℝ a * ι ℝ b))) = _
  rw [fibreInsert_mul, fibreInsert_gen, fibreInsert_gen, parity_ι, neg_mul, ← sub_eq_add_neg,
    ← Algebra.commutes (evalVector u b), ← Algebra.smul_def, ← Algebra.smul_def,
    map_sub, map_smul, map_smul, fibreInsert_gen, fibreInsert_gen, map_sub, map_smul, map_smul]
  simp only [algebraMap_leftInverse _ _,evalVector,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul]
  rw [mul_comm (b u) (a v)]

def localOneD (frame : J → E) (coframe : J → E →L[ℝ] ℝ)
    (w : E → E →L[ℝ] ℝ) (p : E) : EA (Module.Dual ℝ E) :=
  ∑ i, ι ℝ (coframe i).toLinearMap * ι ℝ (fderiv ℝ w p (frame i)).toLinearMap

theorem localOneD_degree (frame : J → E) (coframe : J → E →L[ℝ] ℝ)
    (w : E → E →L[ℝ] ℝ) (p : E) :
    localOneD frame coframe w p ∈ ⋀[ℝ]^2 (Module.Dual ℝ E) := by
  have g (a : Module.Dual ℝ E) : ι ℝ a ∈ ⋀[ℝ]^1 (Module.Dual ℝ E) := by
    unfold exteriorPower
    rw [pow_one]
    exact ⟨a,rfl⟩
  exact Submodule.sum_mem _ fun i _ => fibre_wedge (g _) (g _)

theorem localOneD_eval (frame : J → E) (coframe : J → E →L[ℝ] ℝ)
    (dual : ∀ v : E, ∑ i, (coframe i v) • frame i = v)
    (w : E → E →L[ℝ] ℝ) (p u v : E) :
    evaluateTwo u v (localOneD frame coframe w p) = fderiv ℝ w p u v - fderiv ℝ w p v u := by
  have tmp (u v : E) : ∑ i, coframe i u * fderiv ℝ w p (frame i) v = fderiv ℝ w p u v := by
    let L : E →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).toLinearMap.comp (fderiv ℝ w p).toLinearMap
    calc
      _ = ∑ i, L (coframe i u • frame i) := by
          simp [L]
      _ = _ := by rw [← _root_.map_sum, dual]; rfl
  unfold localOneD
  rw [_root_.map_sum]
  simp only [evaluateTwo_wedge,ContinuousLinearMap.coe_coe,Finset.sum_sub_distrib]
  rw [tmp,tmp]

theorem localOneD_matches_extDeriv (frame : J → E) (coframe : J → E →L[ℝ] ℝ)
    (dual : ∀ v : E, ∑ i, (coframe i v) • frame i = v)
    (w : E → E →L[ℝ] ℝ) (p : E) (hw : DifferentiableAt ℝ w p) (u : Fin 2 → E) :
    evaluateTwo (u 0) (u 1) (localOneD frame coframe w p) =
      extDeriv (fun q : E => ofSubsingleton ℝ E ℝ (0 : Fin 1) (w q)) p u := by
  let L := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have hw' : DifferentiableAt ℝ (fun q : E => ofSubsingleton ℝ E ℝ (0 : Fin 1) (w q)) p :=
    L.toContinuousLinearEquiv.differentiableAt.comp p hw
  rw [localOneD_eval frame coframe dual,extDeriv_apply hw',Fin.sum_univ_two]
  have h (a : E) : fderiv ℝ (fun q : E => w q a) p =
      (ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ w p) := by
    exact ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp p hw.hasFDerivAt).fderiv
  simp [Fin.removeNth,h,Fin.succAbove,Fin.tail,sub_eq_add_neg]

theorem localOneD_leibniz (frame : J → E) (coframe : J → E →L[ℝ] ℝ)
    (dual : ∀ v : E, ∑ i, (coframe i v) • frame i = v)
    (f : E → ℝ) (w : E → E →L[ℝ] ℝ) (p : E)
    (hf : DifferentiableAt ℝ f p) (hw : DifferentiableAt ℝ w p) :
    localOneD frame coframe (fun q => f q • w q) p =
      ι ℝ (fderiv ℝ f p).toLinearMap * ι ℝ (w p).toLinearMap +
        f p • localOneD frame coframe w p := by
  let c (i : J) := (coframe i).toLinearMap
  let z := (w p).toLinearMap
  let D := (fderiv ℝ f p).toLinearMap
  have hz : ∑ i, D (frame i) • c i = D := by
    ext v
    calc
      _ = ∑ i, D (coframe i v • frame i) := by
        simp only [LinearMap.sum_apply,LinearMap.smul_apply, map_smul,smul_eq_mul,c,
          ContinuousLinearMap.coe_coe]
        simp only [mul_comm (D _)]
      _ = _ := by rw [← _root_.map_sum, dual]
  have hD (i : J) :
      (fderiv ℝ (fun q => f q • w q) p (frame i)).toLinearMap =
        f p • (fderiv ℝ w p (frame i)).toLinearMap + D (frame i) • z := by
    rw [fderiv_fun_smul hf hw]
    rfl
  unfold localOneD
  simp only [hD, map_add, map_smul, mul_add, mul_smul_comm, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  have hh :
      ∑ i, D (frame i) • (ι ℝ (c i) * ι ℝ z) = ι ℝ D * ι ℝ z := by
    simp_rw [← smul_mul_assoc, ← map_smul]
    rw [← Finset.sum_mul, ← _root_.map_sum, hz]
  change f p • (∑ i, ι ℝ (c i) * ι ℝ (fderiv ℝ w p (frame i)).toLinearMap) +
      (∑ i, D (frame i) • (ι ℝ (c i) * ι ℝ z)) =
        ι ℝ D * ι ℝ z +
          f p • (∑ i, ι ℝ (c i) * ι ℝ (fderiv ℝ w p (frame i)).toLinearMap)
  rw [hh,add_comm]

#print axioms evaluateTwo_wedge
#print axioms localOneD_degree
#print axioms localOneD_eval
#print axioms localOneD_matches_extDeriv
#print axioms localOneD_leibniz

end CannasHarness.HW23
