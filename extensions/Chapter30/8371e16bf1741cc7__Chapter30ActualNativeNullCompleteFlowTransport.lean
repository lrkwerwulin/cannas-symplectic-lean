import CannasHarness.Chapter30ActualNativeNullHomotopyTransport
import CannasHarness.Chapter27ActualNativeCompactCompleteFlow

/-! Whole-spacetime transport by an actual smooth complete flow.
The full null-space hypothesis is used at every actual orbit
point; there is no choice of local swept sets or trajectory stays. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR

theorem actual_native_complete_flow_joint_time_jet
    {V : SmoothVectorField E M} (Φ : ActualNativeCompleteFlow V)
    (hΦ : ContMDiff IP IE ∞ Φ.eval) (q : M) (s : ℝ) :
    (show (E×ℝ)→L[ℝ]E from mfderiv IP IE Φ.eval (q,s)) (0,1)=
      (show E from V.atPoint (Φ.eval (q,s))) := by
  let T : (E×ℝ)→L[ℝ]E := mfderiv IP IE Φ.eval (q,s)
  let J := ContinuousLinearMap.inr ℝ E ℝ
  have hJ : HasMFDerivAt IR IP (fun r : ℝ => (q,r)) s J :=
    (hasMFDerivAt_const (I:=IR) (I':=IE) q s).prodMk (hasMFDerivAt_id (I:=IR) s)
  have hD : HasMFDerivAt IP IE Φ.eval (q,s) T :=
    (hΦ.mdifferentiableAt (by simp)).hasMFDerivAt
  have hA := hD.comp s hJ
  have hB := Φ.derivative q s
  have hEq := congrArg (fun D : ℝ→L[ℝ]E => D 1) (hA.mfderiv.symm.trans hB.mfderiv)
  let v : E := V.atPoint (Φ.eval (q,s))
  change T (0,1)=(1:ℝ) • v at hEq
  exact hEq.trans (one_smul ℝ v)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem actual_native_complete_clock_zero_pullback₂
    (f : M→M) (hf : f=id) (A : Form E M 2) :
    (Form.pullback f A : Form E M 2)=A := by
  subst f
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change A p (fun i => (show E→L[ℝ]E from mfderiv IE IE id p) (v i))=A p v
  rw [mfderiv_id]
  rfl

variable [FiniteDimensional ℝ E]

/-- The true time-one map preserves the given closed two-form if
the actual complete vector field lies in its kernel globally. -/
theorem actual_native_complete_null_flow_time_one_preserves
    {V : SmoothVectorField E M} (Φ : ActualNativeCompleteFlow V)
    (hΦ : ContMDiff IP IE ∞ Φ.eval) (A : Form E M 2)
    (hA : A.IsSmooth) (hAc : A.IsClosed)
    (hNull : ∀ (q : M) (v : E),
      Form.eval₂ A q (show E from V.atPoint q) v=0) :
    (Form.pullback (fun q : M => Φ.eval (q,1)) A : Form E M 2)=A := by
  have hK (q : M) (s : ℝ) (v : E) :
      Form.eval₂ A (Φ.eval (q,s))
        ((show (E×ℝ)→L[ℝ]E from mfderiv IP IE Φ.eval (q,s)) (0,1)) v=0 := by
    rw [actual_native_complete_flow_joint_time_jet Φ hΦ]
    exact hNull _ _
  exact (actual_native_closed_two_form_null_homotopy_transport Φ.eval hΦ A hA hAc hK).trans
    (actual_native_complete_clock_zero_pullback₂ _ (funext Φ.zero) A)

#print axioms actual_native_complete_flow_joint_time_jet
#print axioms actual_native_complete_null_flow_time_one_preserves
end CannasHarness.Smooth.Ch30ActualCircleCoupling
