import CannasHarness.Chapter11HoferNative61ActualInteriorCoercivity

/-! Literal native Cartesian point, original contact form on the
differentiated target, and both physical lifted columns. The real
product norms used by earlier selection stages do not enter here. -/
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
local notation "IP" => 𝓘(ℝ,RawP)
local notation "CE" => Complex.equivRealProdCLM
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

private def rawLengthSq (α : Form E M 1) (R : SmoothVectorField E M)
    (J : M→E→L[ℝ]E) (p : M) (s : ℝ) (v : E) : ℝ :=
  let αv := Form.eval₁ α p v
  let w := v-αv • (show E from R.atPoint p)
  s^2+αv^2+Form.eval₂ (Form.exteriorDerivative α) p w (J p w)

private def rawLiftedGradient (α : Form E M 1) (R : SmoothVectorField E M)
    (J : M→E→L[ℝ]E) (u : RawP→M) (a : RawP→ℝ) (q : RawP) : ℝ :=
  Real.sqrt (rawLengthSq α R J (u q) (fderiv ℝ a q (1,0)) (mfderiv IP IE u q (1,0))+
    rawLengthSq α R J (u q) (fderiv ℝ a q (0,1)) (mfderiv IP IE u q (0,1)))

private theorem rawLiftedGradient_eq_native (α : Form E M 1) (R : SmoothVectorField E M)
    (J : M→E→L[ℝ]E) (u : RawP→M) (a : RawP→ℝ) (q : RawP) :
    rawLiftedGradient α R J u a q=nativeHofer61ActualLiftedGradient α R J u a q := by
  simp only [rawLiftedGradient,rawLengthSq,nativeHofer61ActualLiftedGradient,nativeHofer61ActualLiftedGradientSq,
    nativeHofer61LiftedLengthSq,nativeHofer61ActualLiftedColumn,domainS,domainT,reebProjection_apply]

theorem rawHoferEq61FixedInteriorPointOriginalLiftedGradientCoercivity
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E)
    (hPos : ∀ p w,Form.eval₁ α p w=0→w≠0→
       0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (u : RawP→M) (a : RawP→ℝ) (q : RawP) (hq : q.1^2+q.2^2<(1:ℝ)^2)
    (hu : MDifferentiableAt IP IE u q) (ha : DifferentiableAt ℝ a q) (hDu : mfderiv IP IE u q≠0) :
    let q₀ := Complex.equivRealProdCLM.symm q
    let c := (1-‖q₀‖)^2*rawLiftedGradient α R J u a q
    0<c ∧ ∀ b phase : ℂ,‖b‖<1→‖phase‖=1→
      let φ : RawP→RawP := fun x=>CE (phase*((Complex.equivRealProdCLM.symm x-b)/
        (1-star b*Complex.equivRealProdCLM.symm x)))
      let z := CE ((star phase*q₀+b)/(1+star b*(star phase*q₀)))
      z.1^2+z.2^2<(1:ℝ)^2 ∧ φ z=q ∧
      rawLiftedGradient α R J (u∘φ) (a∘φ) z=
        (‖1+star b*(star phase*q₀)‖^2/(1-‖b‖^2))*rawLiftedGradient α R J u a q ∧
      c/(1-‖b‖^2)≤rawLiftedGradient α R J (u∘φ) (a∘φ) z := by
  have hNative := actual_native_hofer_61_fixed_noncritical_interior_jet_coercivity α R hR J hPos u a hq hu ha hDu
  refine ⟨?_,?_⟩
  · simpa only [rawLiftedGradient_eq_native] using hNative.1
  intro b phase hb hPhase
  obtain ⟨hz,hzq,_,hEq,hLower⟩ := hNative.2 b phase hb hPhase
  obtain ⟨_,_,_,hD,_⟩ := native_hofer_61_preimage_of_actual_cartesian_interior_point hb hPhase hq
  rw [hD] at hEq
  have hZ : nativeHofer61CartesianMobiusPreimage b phase q=
      CE ((star phase*Complex.equivRealProdCLM.symm q+b)/(1+star b*(star phase*Complex.equivRealProdCLM.symm q))) := by
    simp only [nativeHofer61CartesianMobiusPreimage,nativeHofer61MobiusPreimage,nativeHofer61DiskShift,
      nativeHofer61DiskDen,star_neg,neg_mul,sub_neg_eq_add]
  refine ⟨?_,?_,?_,?_⟩
  · change (nativeHofer61CartesianMobiusPreimage b phase q).1^2+
       (nativeHofer61CartesianMobiusPreimage b phase q).2^2<(1:ℝ)^2 at hz
    rwa [hZ] at hz
  · rw [hZ] at hzq
    exact hzq
  · simp only [rawLiftedGradient_eq_native]
    rw [hZ,nativeHofer61CenterGap] at hEq
    exact hEq
  · simp only [rawLiftedGradient_eq_native]
    rw [hZ,nativeHofer61CenterGap] at hLower
    exact hLower

#print axioms rawHoferEq61FixedInteriorPointOriginalLiftedGradientCoercivity
#print axioms native_hofer_61_standard_mobius_derivative_at_true_preimage
