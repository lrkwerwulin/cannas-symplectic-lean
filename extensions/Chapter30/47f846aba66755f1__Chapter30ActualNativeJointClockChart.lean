import CannasHarness.Chapter30ActualNativeBasicFixedClock

/-! Actual joint moving-clock slice coefficients in the original
product chart. The horizontal jet in the formula is calculated
from the native derivative of the very same slice map, not supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualJointPencil
open Ch30NativeChern Ch30ActualBasicBand

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,E×ℝ)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => M×Clock(r)

def actualClockHorizontalJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E→L[ℝ](E×ℝ) := (ContinuousLinearMap.id ℝ E).prod 0

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actual_native_clock_product_target {r : ℝ} (p : M) (τ : Clock(r)) :
    (chartAt (E×ℝ) (p,τ)).target=(chartAt E p).target ×ˢ (chartAt ℝ τ).target := rfl

theorem actual_native_joint_clock_chart_coefficient {r : ℝ} {k : ℕ}
    (Γ : Form (E×ℝ) (Band(r)) k) (p : M) (τ : Clock(r)) (y : E) (u : ℝ)
    (hy : y ∈ (chartAt E p).target) (hu : u ∈ (chartAt ℝ τ).target) :
    Form.inChart (Form.pullback (E:=E) (actualNativeClockSection ((chartAt ℝ τ).symm u)) Γ) p y =
      (Form.inChart Γ (p,τ) (y,u)).compContinuousLinearMap (actualClockHorizontalJet E) := by
  let c := chartAt E p
  let d := chartAt ℝ τ
  let e := chartAt (E×ℝ) (p,τ)
  let t := d.symm u
  let j := actualNativeClockSection (P:=M) t
  let L := actualClockHorizontalJet E
  let a : E→E×ℝ := fun z => (z,u)
  have hEq : j ∘ c.symm = e.symm ∘ a := rfl
  have hN : (∞ : ℕ∞ω)≠0 := by simp
  have hs : MDifferentiableAt IE IE c.symm y :=
    ((contMDiffOn_chart_symm (I:=IE)).contMDiffAt
      (c.open_target.mem_nhds hy)).mdifferentiableAt hN
  have hj : ContMDiff IE IC ∞ j := actual_native_clock_section_smooth t
  have hd1 := mfderiv_comp y (hj.mdifferentiableAt hN (x:=c.symm y)) hs
  have ha : HasFDerivAt a L y := (hasFDerivAt_id y).prodMk (hasFDerivAt_const u y)
  have haM : MDifferentiableAt IE IC a y := ha.differentiableAt.mdifferentiableAt
  have hEy : (y,u) ∈ e.target := ⟨hy,hu⟩
  have he : MDifferentiableAt IC IC e.symm (a y) :=
    ((contMDiffOn_chart_symm (I:=IC)).contMDiffAt
      (e.open_target.mem_nhds hEy)).mdifferentiableAt hN
  have hd2 := mfderiv_comp y he haM
  rw [mfderiv_eq_fderiv,ha.fderiv] at hd2
  rw [hEq,hd2] at hd1
  have hp : e.symm (a y)=j (c.symm y) := rfl
  ext v
  change Γ (j (c.symm y)) (mfderiv IE IC j (c.symm y) ∘ (mfderiv IE IE c.symm y ∘ v))=
    Γ (e.symm (a y)) (mfderiv IC IC e.symm (a y) ∘ (L ∘ v))
  rw [hp]
  exact congrArg (fun D : E→L[ℝ](E×ℝ) => Γ (j (c.symm y)) (D ∘ v)) hd1.symm

theorem actual_native_joint_clock_chart_smooth {r : ℝ} {k : ℕ}
    (Γ : Form (E×ℝ) (Band(r)) k) (hΓ : Γ.IsSmooth) (p : M) (τ : Clock(r)) :
    ContDiffOn ℝ ∞
      (fun z : E×ℝ =>
        Form.inChart (Form.pullback (E:=E) (actualNativeClockSection ((chartAt ℝ τ).symm z.2)) Γ) p z.1)
      ((chartAt E p).target ×ˢ (chartAt ℝ τ).target) := by
  let C := ContinuousAlternatingMap.compContinuousLinearMapCLM (ι:=Fin k) (F:=ℝ)
    (actualClockHorizontalJet E)
  have h := C.contDiff.comp_contDiffOn (hΓ (p,τ))
  rw [actual_native_clock_product_target] at h
  exact h.congr (fun ⟨y,u⟩ hz=>actual_native_joint_clock_chart_coefficient Γ p τ y u hz.1 hz.2)

theorem actual_native_clock_chart_value_smooth {r : ℝ} (τ : Clock(r)) :
    ContDiffOn ℝ ∞ (fun u => ((chartAt ℝ τ).symm u).val) (chartAt ℝ τ).target := by
  have h : ContMDiff IR IR ∞ (Subtype.val : Clock(r)→ℝ) :=
    contMDiff_subtype_val (I:=IR) (U:=BookNativeMomentClock r)
  have hs : ContMDiffOn IR IR ∞ (chartAt ℝ τ).symm (chartAt ℝ τ).target :=
    contMDiffOn_chart_symm
  exact (h.comp_contMDiffOn hs).contDiffOn

#print axioms actual_native_joint_clock_chart_coefficient
#print axioms actual_native_joint_clock_chart_smooth
#print axioms actual_native_clock_chart_value_smooth
end CannasHarness.Smooth.Ch30ActualJointPencil
