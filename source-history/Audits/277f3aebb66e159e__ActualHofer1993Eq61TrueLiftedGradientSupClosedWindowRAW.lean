import CannasHarness.Chapter11HoferNative61ActualGradientSupContinuous

/-! The actual supremum is directly over the physical round closed
disk and of the literal contact-metric height/projected derivatives
after the actual rational Cartesian map, for an actual smooth lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000
noncomputable section
open Set Complex Function Manifold Bundle
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBubble
private abbrev RawP := ℝ×ℝ
private abbrev rawK : Set RawP := {z | z.1^2+z.2^2≤(1:ℝ)^2}
local notation "CE" => Complex.equivRealProdCLM
local notation "IP" => 𝓘(ℝ,RawP)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

private def rawPhi (p : ℂ × ℂ) (z : RawP) : RawP :=
  CE (p.2*((Complex.equivRealProdCLM.symm z-p.1)/(1-star p.1*Complex.equivRealProdCLM.symm z)))

private def rawLiftedLengthSq (α : Form E M 1) (R : SmoothVectorField E M)
    (J : M→E→L[ℝ]E) (u : RawP→M) (a : RawP→ℝ) (z v : RawP) : ℝ :=
  let Y : E := mfderiv IP IE u z v
  let c := Form.eval₁ α (u z) Y
  let H : E := Y-c • (show E from R.atPoint (u z))
  (fderiv ℝ a z v)^2+c^2+Form.eval₂ (Form.exteriorDerivative α) (u z) H (J (u z) H)

private def rawSup (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (u : RawP→M) (a : RawP→ℝ) (p : ℂ × ℂ) : ℝ :=
  sSup ((fun z=>Real.sqrt (rawLiftedLengthSq α R J (u∘rawPhi p) (a∘rawPhi p) z (1,0)+
    rawLiftedLengthSq α R J (u∘rawPhi p) (a∘rawPhi p) z (0,1))) '' rawK)

theorem rawHoferEq61LiteralLiftedGradientSupOverTheWholeOriginalDiskIsContinuous
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (J : M→E→L[ℝ]E) (hJ : Continuous fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB))
    (u : RawP→M) (a : RawP→ℝ) {W : Set RawP} (hW : IsOpen W) (hWK : rawK⊆W)
    (hu : ContMDiffOn IP IE ∞ u W) (ha : ContDiffOn ℝ ∞ a W) {r : ℝ} (hr : r<1) :
    ContinuousOn (rawSup α R J u a) {p : ℂ × ℂ | ‖p.1‖≤r ∧ ‖p.2‖=1} := by
  have h := native_hofer_61_original_true_lifted_gradient_sup_continuous_on_closed_parameter_window
    α hα R J hJ u a hW hWK hu ha hr
  refine h.congr ?_
  intro p _
  unfold rawSup nativeHofer61ActualLiftedGradientSup
  have hPhi : rawPhi p=nativeHofer61CartesianMobius p.1 p.2 := rfl
  have hEq : (fun z=>Real.sqrt (rawLiftedLengthSq α R J (u∘rawPhi p) (a∘rawPhi p) z (1,0)+
      rawLiftedLengthSq α R J (u∘rawPhi p) (a∘rawPhi p) z (0,1)))=
    nativeHofer61ActualParametricLiftedGradient α R J u a p := by
    simp only [hPhi]
    funext z
    simp only [rawLiftedLengthSq,nativeHofer61ActualParametricLiftedGradient,
      nativeHofer61ActualLiftedGradient,nativeHofer61ActualLiftedGradientSq,nativeHofer61LiftedLengthSq,
      nativeHofer61ActualLiftedColumn,domainS,domainT,reebProjection_apply]
  exact congrArg (fun g : RawP→ℝ=>sSup (g '' rawK)) hEq

#print axioms rawHoferEq61LiteralLiftedGradientSupOverTheWholeOriginalDiskIsContinuous
#print axioms native_hofer_61_true_parametric_lifted_gradient_joint_continuous
