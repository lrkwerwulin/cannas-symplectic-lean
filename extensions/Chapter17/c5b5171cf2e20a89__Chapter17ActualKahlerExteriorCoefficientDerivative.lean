import CannasHarness.Chapter17ActualKahlerWirtingerDerivative

/-! True coefficient differentiation of the original Kähler two-form:
the actual continuous bilinear coefficient in the chart is differentiated
first and only then identified with the ordered coordinate sum. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1550000

noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology ComplexConjugate BigOperators

namespace CannasHarness.Ch17KahlerSeparate
open Ch17ActualKahlerProduct Ch17ActualKahlerChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
local notation "V" => KahlerCoord n

def kahlerActualCoefficientDerivative (K : NativeKahlerTensor V M) (a : M) (z : V)
    (j k : Fin n) : V →L[ℝ] ℂ :=
  fderiv ℝ (fun x => nativeBookHermitian K a x j k) z

def kahlerWedgeCoordinateValue (j k : Fin n) (v w : V) : ℂ :=
  v j * conj (w k) - w j * conj (v k)

theorem kahlerActualCoefficientDerivative_eval (K : NativeKahlerTensor V M) (a : M) (z : V)
    (hz : z ∈ (chartAt V a).target) (u v w : V) :
    (fderiv ℝ (nativeChartPairing K.omega a) z u v w : ℂ) =
      (Complex.I / 2) * ∑ j, ∑ k, kahlerActualCoefficientDerivative K a z j k u *
        kahlerWedgeCoordinateValue j k v w := by
  let B := nativeChartPairing K.omega a
  let Q : RealPairing V →L[ℝ] ℂ := Complex.ofRealCLM.comp (nativeChartBilinearReadout v w)
  let D : V →L[ℝ] RealPairing V := fderiv ℝ B z
  let c := fun j k => kahlerWedgeCoordinateValue j k v w
  let H := fun (y : V) (j k : Fin n) => nativeBookHermitian K a y j k
  let d := kahlerActualCoefficientDerivative K a z
  have hU := (chartAt V a).open_target.mem_nhds hz
  have hD : HasFDerivAt B D z :=
    (((K.smooth a) z hz).contDiffAt hU).differentiableAt (by simp) |>.hasFDerivAt
  have hQ : HasFDerivAt (Q : RealPairing V → ℂ) Q (B z) :=
    ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=RealPairing V) (F:=ℂ) Q
  have hReal : HasFDerivAt (Q ∘ B) (Q.comp D) z :=
    HasFDerivAt.comp (𝕜:=ℝ) (E:=V) (F:=RealPairing V) (G:=ℂ)
      (f:=B) (f':=D) (g:=(Q : RealPairing V → ℂ)) (g':=Q) z hQ hD
  have hh (j k : Fin n) : HasFDerivAt (fun y => H y j k) (d j k) z :=
    (((nativeBookHermitian_smooth K a j k) z hz).contDiffAt hU)
      |>.differentiableAt (by simp) |>.hasFDerivAt
  have hTerm (j k : Fin n) :
      HasFDerivAt (fun y => H y j k * c j k) (c j k • d j k) z :=
    (hh j k).mul_const (c j k)
  have hInner (j : Fin n) :
      HasFDerivAt (fun y => ∑ k, H y j k * c j k) (∑ k, c j k • d j k) z :=
    HasFDerivAt.fun_sum (u:=Finset.univ) (fun k _ => hTerm j k)
  have hOuter :
      HasFDerivAt (fun y => ∑ j, ∑ k, H y j k * c j k) (∑ j, ∑ k, c j k • d j k) z :=
    HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _ => hInner j)
  have hLiteral :
      (fun y => (Complex.I / 2) * ∑ j, ∑ k, H y j k * c j k) =ᶠ[𝓝 z] (Q ∘ B) :=
    (Filter.eventually_of_mem hU fun y hy => nativeBookHermitian_formula K a y hy v w)
  let P : V →L[ℝ] ℂ := (Complex.I / 2) • ∑ j, ∑ k, c j k • d j k
  have hOther : HasFDerivAt (Q ∘ B) P z := hLiteral.hasFDerivAt_iff.mp
    (hOuter.const_mul (Complex.I / 2))
  have hEq := congrArg (fun L : V →L[ℝ] ℂ => L u) (hReal.unique hOther)
  change (fderiv ℝ (nativeChartPairing K.omega a) z u v w : ℂ) = P u at hEq
  rw [hEq]
  unfold P
  simp only [smul_apply,sum_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem kahlerActual_chartExterior_coefficient_formula (K : NativeKahlerTensor V M) (a : M)
    (z : V) (hz : z ∈ (chartAt V a).target) (u v w : V) :
    (chartCyclicExterior (nativeChartPairing K.omega a) z u v w : ℂ) =
      (Complex.I / 2) * ∑ j, ∑ k,
        (kahlerActualCoefficientDerivative K a z j k u * kahlerWedgeCoordinateValue j k v w -
         kahlerActualCoefficientDerivative K a z j k v * kahlerWedgeCoordinateValue j k u w +
         kahlerActualCoefficientDerivative K a z j k w * kahlerWedgeCoordinateValue j k u v) := by
  unfold chartCyclicExterior
  simp only [Complex.ofReal_add,Complex.ofReal_sub]
  rw [kahlerActualCoefficientDerivative_eval K a z hz u v w,
    kahlerActualCoefficientDerivative_eval K a z hz v u w,
    kahlerActualCoefficientDerivative_eval K a z hz w u v]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_add,mul_sub]

#print axioms kahlerActualCoefficientDerivative_eval
#print axioms kahlerActual_chartExterior_coefficient_formula

end CannasHarness.Ch17KahlerSeparate
