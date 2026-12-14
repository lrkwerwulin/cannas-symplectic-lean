import CannasHarness.Chapter17ActualKahlerChartSignedCovectors
import CannasHarness.Chapter14ActualDeterminantWedgeConjugation

/-! The formula in §17.1 is the unique alternating complexification
of the actual chartwise real Kähler tensor. Each summand is a wedge of
the genuine +i and −i covectors on the original tensor complexification. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

noncomputable section
open Set Function
open scoped TensorProduct Manifold ContDiff Topology ComplexConjugate BigOperators

namespace CannasHarness.Ch17ActualKahlerChart
open Ch17ActualKahlerProduct Chapter14ActualComplexification

theorem actualAltTwo_ext_of_realLifts {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f g : ActualAltTwo (Cx V)}
    (h : ∀ u v : V, altTwoEval f (realLift V u) (realLift V v) =
      altTwoEval g (realLift V u) (realLift V v)) : f = g := by
  apply altTwo_ext
  intro x y
  let x' := realLift V (realCoeff V x) + Complex.I • realLift V (imagCoeff V x)
  let y' := realLift V (realCoeff V y) + Complex.I • realLift V (imagCoeff V y)
  have hx : x = x' := by
    dsimp only [x']
    rw [cx_I_smul_real_lift]
    exact (cx_reconstruct V x).symm
  have hy : y = y' := by
    dsimp only [y']
    rw [cx_I_smul_real_lift]
    exact (cx_reconstruct V y).symm
  calc
    altTwoEval f x y = altTwoEval f x' y' := congrArg₂ (altTwoEval f) hx hy
    _ = altTwoEval g x' y' := by
      simp only [x',y',altTwo_eval_add_left,altTwo_eval_add_right,altTwo_eval_smul_left,
        altTwo_eval_smul_right,h]
    _ = altTwoEval g x y := congrArg₂ (altTwoEval g) hx.symm hy.symm

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
local notation "V" => KahlerCoord n
local notation "J" => modelJ V

/-- The printed ordered dz_j wedge dbar z_k formula on the actual
complexified tangent, with the printed factor i/2. -/
def nativeBookKahlerComplexification (K : NativeKahlerTensor V M) (a : M) (z : V) :
    ActualAltTwo (Cx V) :=
  (Complex.I / 2) • ∑ j, ∑ k, nativeBookHermitian K a z j k • nativeKahlerCoordinateWedge j k

theorem nativeBookKahlerComplexification_type11 (K : NativeKahlerTensor V M) (a : M) (z : V) :
    nativeBookKahlerComplexification K a z ∈ cxNativeWedgeSpan V J Complex.I (-Complex.I) := by
  unfold nativeBookKahlerComplexification
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  exact cx_native_wedge_in_span V J Complex.I (-Complex.I) (nativeKahlerDz j) (nativeKahlerDzbar k)

theorem nativeBookKahlerComplexification_actualForm (K : NativeKahlerTensor V M) (a : M) (z : V)
    (hz : z ∈ (chartAt V a).target) (u v : V) :
    altTwoEval (nativeBookKahlerComplexification K a z) (realLift V u) (realLift V v) =
      (nativeChartPairing K.omega a z u v : ℂ) := by
  simp only [nativeBookKahlerComplexification,altTwo_eval_form_smul,altTwo_eval_sum,
    nativeKahlerCoordinateWedge_realValue]
  exact nativeBookHermitian_formula K a z hz u v

theorem nativeBookKahlerComplexification_unique (K : NativeKahlerTensor V M) (a : M) (z : V)
    (hz : z ∈ (chartAt V a).target) (f : ActualAltTwo (Cx V))
    (hf : ∀ u v : V, altTwoEval f (realLift V u) (realLift V v) =
      (nativeChartPairing K.omega a z u v : ℂ)) :
    f = nativeBookKahlerComplexification K a z := by
  apply actualAltTwo_ext_of_realLifts
  intro u v
  rw [hf,nativeBookKahlerComplexification_actualForm K a z hz]

theorem nativeBookKahlerComplexification_real (K : NativeKahlerTensor V M) (a : M) (z : V)
    (hz : z ∈ (chartAt V a).target) :
    cxConjAlt V (nativeBookKahlerComplexification K a z) = nativeBookKahlerComplexification K a z := by
  apply nativeBookKahlerComplexification_unique K a z hz
  intro u v
  let F := nativeBookKahlerComplexification K a z
  let x := realLift V u
  let y := realLift V v
  have hxy : (fun j => cxTensorConj V (altTwoArgs x y j)) =
      altTwoArgs (cxTensorConj V x) (cxTensorConj V y) := by
    funext j
    fin_cases j <;> rfl
  change cxConjAlt V F (altTwoArgs x y) = (nativeChartPairing K.omega a z u v : ℂ)
  rw [cx_conj_alt_apply,hxy]
  have hfix (w : V) : cxTensorConj V (realLift V w) = realLift V w := by
    rw [cx_real_lift_apply,cx_tensor_conj_tmul,map_one]
  change conj (altTwoEval F (cxTensorConj V (realLift V u)) (cxTensorConj V (realLift V v))) = _
  rw [hfix,hfix]
  exact (congrArg (starRingEnd ℂ)
    (nativeBookKahlerComplexification_actualForm K a z hz u v)).trans (Complex.conj_ofReal _)

#print axioms actualAltTwo_ext_of_realLifts
#print axioms nativeBookKahlerComplexification_type11
#print axioms nativeBookKahlerComplexification_actualForm
#print axioms nativeBookKahlerComplexification_unique
#print axioms nativeBookKahlerComplexification_real

end CannasHarness.Ch17ActualKahlerChart
