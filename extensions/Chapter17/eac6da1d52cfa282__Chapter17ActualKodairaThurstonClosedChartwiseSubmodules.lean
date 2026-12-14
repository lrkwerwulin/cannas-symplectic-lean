import CannasHarness.Chapter17ActualKodairaThurstonGlobalAtlasPeriodsAndExactness
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Ordinary real submodules on the same original Kodaira–Thurston atlas.
No change of tangent fields, charts, or closedness predicate is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

theorem ktChartwiseCoefficient_zero (x : Phase) (w : KTComplex) :
    ktActualChartFormCoefficients (0 : KTNativeOneForm) x w = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  simp [ktActualChartFormCoefficients]

theorem ktChartwiseCoefficient_add (α β : KTNativeOneForm) (x : Phase) (w : KTComplex) :
    ktActualChartFormCoefficients (α + β) x w =
      ktActualChartFormCoefficients α x w + ktActualChartFormCoefficients β x w := by
  apply ContinuousLinearMap.ext
  intro u
  simp [ktActualChartFormCoefficients]

theorem ktChartwiseCoefficient_smul (a : ℝ) (α : KTNativeOneForm) (x : Phase) (w : KTComplex) :
    ktActualChartFormCoefficients (a • α) x w = a • ktActualChartFormCoefficients α x w := by
  apply ContinuousLinearMap.ext
  intro u
  simp [ktActualChartFormCoefficients]

/-- Literal smooth and closed true tangent covectors on every actual chart. -/
def ktClosedChartwiseSubmodule : Submodule ℝ KTNativeOneForm where
  carrier := {α | KTAtlasOneFormSmooth α ∧ KTAtlasOneFormClosed α}
  zero_mem' := by
    have hz (x : Phase) : ktActualChartFormCoefficients (0 : KTNativeOneForm) x = 0 :=
      funext (ktChartwiseCoefficient_zero x)
    refine ⟨?_,?_⟩
    · intro x
      rw [hz]
      exact contDiffOn_const
    · intro x w _ u v
      unfold ktActualChartExteriorDerivative
      rw [hz]
      simp
  add_mem' := by
    intro α β hα hβ
    have he (x : Phase) : ktActualChartFormCoefficients (α + β) x =
        ktActualChartFormCoefficients α x + ktActualChartFormCoefficients β x :=
      funext (ktChartwiseCoefficient_add α β x)
    refine ⟨?_,?_⟩
    · intro x
      rw [he]
      exact (hα.1 x).add (hβ.1 x)
    · intro x w hw u v
      have hn : (∞ : ℕ∞ω) ≠ 0 := by decide
      have ha := ((hα.1 x).contDiffAt ((ktComplexChart x).open_target.mem_nhds hw)).differentiableAt hn
      have hb := ((hβ.1 x).contDiffAt ((ktComplexChart x).open_target.mem_nhds hw)).differentiableAt hn
      have eα := sub_eq_zero.mp (hα.2 x w hw u v)
      have eβ := sub_eq_zero.mp (hβ.2 x w hw u v)
      unfold ktActualChartExteriorDerivative
      rw [he,fderiv_add ha hb]
      simp only [add_apply,eα,eβ,sub_self]
  smul_mem' := by
    intro a α hα
    have he (x : Phase) : ktActualChartFormCoefficients (a • α) x =
        a • ktActualChartFormCoefficients α x :=
      funext (ktChartwiseCoefficient_smul a α x)
    refine ⟨?_,?_⟩
    · intro x
      rw [he]
      exact (hα.1 x).const_smul a
    · intro x w hw u v
      have hn : (∞ : ℕ∞ω) ≠ 0 := by decide
      have ha := ((hα.1 x).contDiffAt ((ktComplexChart x).open_target.mem_nhds hw)).differentiableAt hn
      have eα := sub_eq_zero.mp (hα.2 x w hw u v)
      unfold ktActualChartExteriorDerivative
      rw [he,fderiv_const_smul ha a]
      simp only [smul_apply,eα,sub_self]

abbrev KTClosedChartwiseOneForm := ↥ktClosedChartwiseSubmodule

theorem ktClosedChartwiseOneForm_smooth (α : KTClosedChartwiseOneForm) :
    KTAtlasOneFormSmooth (α : KTNativeOneForm) := α.2.1

theorem ktClosedChartwiseOneForm_closed (α : KTClosedChartwiseOneForm) :
    KTAtlasOneFormClosed (α : KTNativeOneForm) := α.2.2

/-- Globally defined functions tested on every actual original inverse chart.
Below this is shown equivalent to native smoothness on the same manifold. -/
def ktChartwiseSmoothFunctionSubmodule : Submodule ℝ (ActualKTQuotient → ℝ) where
  carrier := {f | ∀ x : Phase,
    ContDiffOn ℝ ∞ (f ∘ (ktComplexChart x).symm) (ktComplexChart x).target}
  zero_mem' := fun _ => contDiffOn_const
  add_mem' := fun hf hg x => (hf x).add (hg x)
  smul_mem' := fun a _ hf x => (hf x).const_smul a

abbrev KTChartwiseSmoothFunction := ↥ktChartwiseSmoothFunctionSubmodule

theorem ktChartwiseSmoothFunction_mem_iff_native (f : ActualKTQuotient → ℝ) :
    f ∈ ktChartwiseSmoothFunctionSubmodule ↔
      ContMDiff KTRealAtlasModel KTRealScalarModel ∞ f := by
  constructor
  · intro hf q
    obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
    let C := ktComplexChart x
    have hq : q ∈ C.source := ⟨x,ktLocalCube_self x,hx⟩
    have hu : C q ∈ C.target := C.map_source hq
    have hF : ContDiffOn ℝ ∞ (f ∘ C.symm) C.target := hf x
    have h1 : ContMDiffAt KTRealAtlasModel KTRealScalarModel ∞ (f ∘ C.symm) (C q) :=
      (hF.contDiffAt (C.open_target.mem_nhds hu)).contMDiffAt
    have h2 : ContMDiffAt KTRealAtlasModel KTRealAtlasModel ∞ C q :=
      (ktActualRealChart_contMDiffAt x hq).of_le le_top
    apply (h1.comp q h2).congr_of_eventuallyEq
    filter_upwards [C.open_source.mem_nhds hq] with y hy
    change f y = f (C.symm (C y))
    rw [C.left_inv hy]
  · intro hf x w hw
    have hC : ContMDiffAt KTRealAtlasModel KTRealAtlasModel ∞ (ktComplexChart x).symm w :=
      (ktActualRealChart_symm_contMDiffAt x hw).of_le le_top
    exact (hf.contMDiffAt.comp w hC).contDiffAt.contDiffWithinAt

theorem ktChartwiseSmoothFunction_contMDiff (f : KTChartwiseSmoothFunction) :
    ContMDiff KTRealAtlasModel KTRealScalarModel ∞ f.1 :=
  (ktChartwiseSmoothFunction_mem_iff_native f.1).mp f.2

#print axioms ktChartwiseCoefficient_zero
#print axioms ktChartwiseCoefficient_add
#print axioms ktChartwiseCoefficient_smul
#print axioms ktClosedChartwiseSubmodule
#print axioms ktChartwiseSmoothFunctionSubmodule
#print axioms ktChartwiseSmoothFunction_mem_iff_native

end CannasHarness.Ch17ActualKodairaThurston
