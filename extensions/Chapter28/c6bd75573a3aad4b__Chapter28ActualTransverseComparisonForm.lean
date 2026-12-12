import CannasHarness.Chapter28ActualMixedComparisonTensorDescends

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualTransverseComparisonForm
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ActualPullback
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualLocalNativeComparisonClosed

variable {Y E F M N:Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "Iᵧ" => 𝓘(ℝ,Y)
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
variable {k:ℕ}

/-- Literal transverse difference of the two actual native
pullbacks by the original section and its actual comparison. -/
def actualTransverseComparisonForm
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M k) (B:Form F N k)
    (j:Y→M) : Form Y Y k :=
  Form.pullback (E:=Y) ((C:M→N) ∘ j) B-Form.pullback (E:=Y) j A

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- Actual composition chain rule on a genuine open domain.
This identifies the transverse pullback of the physical native
comparison difference with the independently constructed form. -/
theorem actualTransverseComparisonForm_eq_pullback_at
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M k) (B:Form F N k) (j:Y→M)
    (U:Set Y) (hU:IsOpen U) (hj:ContMDiffOn Iᵧ I₀ ∞ j U) (hMap:MapsTo j U C.source)
    (y:Y) (hy:y∈U) :
    Form.pullback (E:=Y) j (Form.pullback (C:M→N) B-A) y=actualTransverseComparisonForm C A B j y := by
  let D : Y→L[ℝ]E := mfderiv Iᵧ I₀ j y
  let T : E→L[ℝ]F := mfderiv I₀ I₁ (C:M→N) (j y)
  let R : Y→L[ℝ]F := mfderiv Iᵧ I₁ ((C:M→N) ∘ j) y
  have hR : R=T.comp D :=
    mfderiv_comp y (C.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) (hMap hy))
      (((hj y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
  apply ContinuousAlternatingMap.ext
  intro v
  change B (C (j y)) (fun i↦T (D (v i)))-A (j y) (fun i↦D (v i))=
    B (C (j y)) (fun i↦R (v i))-A (j y) (fun i↦D (v i))
  have h : (fun i:Fin k↦T (D (v i)))=(fun i:Fin k↦R (v i)) := by
    funext i
    exact (congrArg (fun q:Y→L[ℝ]F↦q (v i)) hR).symm
  exact congrArg (fun t:Fin k→F↦B (C (j y)) t-A (j y) (fun i↦D (v i))) h

variable [FiniteDimensional ℝ Y]

/-- The actual transverse form, on its open vector domain,
has genuine smooth coefficients and actual exterior derivative
zero. This is the ordinary Euclidean de Rham statement for the
literal original comparison pullback, not a new assumed form. -/
theorem actualTransverseComparisonForm_smooth_closed
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:Form E M k) (B:Form F N k)
    (hA:A.IsSmooth) (hA':A.IsClosed) (hB:B.IsSmooth) (hB':B.IsClosed)
    (j:Y→M) (U:Set Y) (hU:IsOpen U) (hj:ContMDiffOn Iᵧ I₀ ∞ j U) (hMap:MapsTo j U C.source) :
    let ξ : Y→Y [⋀^Fin k]→L[ℝ]ℝ := actualTransverseComparisonForm C A B j
    ContDiffOn ℝ ∞ ξ U ∧ ∀y∈U,extDeriv ξ y=0 := by
  let f := (C:M→N) ∘ j
  let P : Form Y Y k := Form.pullback (E:=Y) f B
  let Q : Form Y Y k := Form.pullback (E:=Y) j A
  let p : Y→Y [⋀^Fin k]→L[ℝ]ℝ := P
  let q : Y→Y [⋀^Fin k]→L[ℝ]ℝ := Q
  have hf : ContMDiffOn Iᵧ I₁ ∞ f U := C.contMDiffOn_toFun.comp hj hMap
  have hP : ContDiffOn ℝ ∞ p U := by
    intro y hy
    have h : ContDiffAt ℝ ∞ p y := actual_local_pullback_contDiffAt B hB f hU hf y hy
    exact h.contDiffWithinAt
  have hQ : ContDiffOn ℝ ∞ q U := by
    intro y hy
    have h : ContDiffAt ℝ ∞ q y := actual_local_pullback_contDiffAt A hA j hU hj y hy
    exact h.contDiffWithinAt
  refine ⟨hP.sub hQ,?_⟩
  intro y hy
  have hp : DifferentiableWithinAt ℝ (Form.inChart P y) (chartAt Y y).target ((chartAt Y y) y) := by
    rw [inChart_model,chartAt_self_eq]
    exact ((hP y hy).contDiffAt (hU.mem_nhds hy) |>.differentiableAt (by simp)).differentiableWithinAt
  have hq : DifferentiableWithinAt ℝ (Form.inChart Q y) (chartAt Y y).target ((chartAt Y y) y) := by
    rw [inChart_model,chartAt_self_eq]
    exact ((hQ y hy).contDiffAt (hU.mem_nhds hy) |>.differentiableAt (by simp)).differentiableWithinAt
  have hDP : Form.exteriorDerivative P y=0 := by
    have h := exteriorDerivative_pullback_onOpen f hU hf B hB y hy
    exact h.trans (by rw [actualNativeExterior_eq_zero_of_closed B hB']; rfl)
  have hDQ : Form.exteriorDerivative Q y=0 := by
    have h := exteriorDerivative_pullback_onOpen j hU hj A hA y hy
    exact h.trans (by rw [actualNativeExterior_eq_zero_of_closed A hA']; rfl)
  have h := actualNativeExterior_sub_at P Q y hp hq
  rw [hDP,hDQ,sub_zero,exteriorDerivative_model] at h
  exact h

end CannasHarness.Chapter28ActualTransverseComparisonForm
