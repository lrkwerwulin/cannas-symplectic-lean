import CannasHarness.Chapter27DisconnectedSeparatePhaseAction
import CannasHarness.CodexAIGCMomentMaps

/-! Calculations for the original native two-torus model. No choice of
Lie algebra scale is required: use the actual derivative of phase at 1. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27DisconnectedRefutation
open CannasHarness.Chapter29StandardCircleProductManifold
local instance : ChartedSpace Real₂ Torus₂ := standardCircleProductChartedSpace (Fin 2)

def planeNormSqJet (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (2*z.re) • Complex.reCLM + (2*z.im) • Complex.imCLM

theorem planeNormSq_jet (z : ℂ) : HasFDerivAt Complex.normSq (planeNormSqJet z) z := by
  have hre : HasFDerivAt (fun u : ℂ ↦ u.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun u : ℂ ↦ u.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h := (hre.mul hre).add (him.mul him)
  change HasFDerivAt Complex.normSq _ z at h
  have he : ((z.re • Complex.reCLM + z.re • Complex.reCLM) +
      (z.im • Complex.imCLM + z.im • Complex.imCLM) : ℂ →L[ℝ] ℝ)=planeNormSqJet z := by
    ext v
    change (z.re*v.re+z.re*v.re)+(z.im*v.im+z.im*v.im) =
      (2*z.re)*v.re+(2*z.im)*v.im
    ring
  rw [← he]
  exact h

theorem planeNormSq_smooth : ContDiff ℝ ∞ Complex.normSq := by
  have hre : ContDiff ℝ ∞ (fun u : ℂ ↦ u.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun u : ℂ ↦ u.im) := Complex.imCLM.contDiff
  exact (hre.mul hre).add (him.mul him)

def phaseJet (i : Fin 2) : Real₂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ,Real₂) 𝓘(ℝ,ℂ) (phase i) 1

theorem phase_hasMFDerivAt (i : Fin 2) :
    HasMFDerivAt 𝓘(ℝ,Real₂) 𝓘(ℝ,ℂ) (phase i) 1 (phaseJet i) :=
  ((phase_smooth i).mdifferentiableAt (by simp)).hasMFDerivAt

theorem phase_normSq (i : Fin 2) (g : Torus₂) : Complex.normSq (phase i g)=1 :=
  Circle.normSq_coe (g i)

theorem phase_one (i : Fin 2) : phase i (1:Torus₂)=1 := by simp [phase]

def phaseAngular (i : Fin 2) : Real₂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (phaseJet i)

theorem phaseAngular_apply (i : Fin 2) (X : Real₂) :
    phaseAngular i X=(phaseJet i X).im := rfl

/-- Real part of the genuine group jet vanishes by differentiating
the literal unit-circle equation, with no guessed tangent coordinates. -/
theorem phaseJet_re_zero (i : Fin 2) (X : Real₂) : (phaseJet i X).re=0 := by
  have hc : Complex.normSq ∘ phase i = fun _ : Torus₂ ↦ (1:ℝ) := funext (phase_normSq i)
  have hd := ((planeNormSq_jet (phase i 1)).hasMFDerivAt.comp 1 (phase_hasMFDerivAt i)).mfderiv
  have h0 : (show Real₂ →L[ℝ] ℝ from
      mfderiv 𝓘(ℝ,Real₂) 𝓘(ℝ,ℝ) (Complex.normSq ∘ phase i) 1)=0 :=
    (congrArg (fun f : Torus₂ → ℝ ↦ (show Real₂ →L[ℝ] ℝ from
        mfderiv 𝓘(ℝ,Real₂) 𝓘(ℝ,ℝ) f 1)) hc).trans (mfderiv_const (c:=(1:ℝ)))
  have hR : (planeNormSqJet (phase i 1)).comp (phaseJet i)=0 := hd.symm.trans h0
  have hx := congrArg (fun L : Real₂ →L[ℝ] ℝ ↦ L X) hR
  simp [planeNormSqJet,phase_one] at hx
  exact hx

theorem phaseJet_imaginary (i : Fin 2) (X : Real₂) :
    phaseJet i X=(phaseAngular i X:ℂ)*Complex.I := by
  apply Complex.ext
  · simp [Complex.mul_re,phaseJet_re_zero]
  · simp [Complex.mul_im,phaseAngular_apply]

theorem planeOrbit_hasMFDerivAt (i : Fin 2) (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ,Real₂) 𝓘(ℝ,ℂ) (fun g : Torus₂ ↦ phase i g*z) 1
      (((ContinuousLinearMap.mul ℝ ℂ).flip z).comp (phaseJet i)) := by
  have h : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (fun u : ℂ ↦ u*z) (phase i 1)
      ((ContinuousLinearMap.mul ℝ ℂ).flip z) :=
    ((ContinuousLinearMap.mul ℝ ℂ).flip z).hasFDerivAt.hasMFDerivAt
  exact h.comp 1 (phase_hasMFDerivAt i)

theorem separatePhase_fundamental_inl (X : Real₂) (z : ℂ) :
    (show ℂ from separatePhaseAction.fundamental X (Sum.inl z)) =
      (phaseAngular 0 X:ℂ)*Complex.I*z := by
  have h : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Sum.inl : ℂ → Planes) (phase 0 1*z)
      (ContinuousLinearMap.id ℝ ℂ) := hasMFDerivAt_inl (p:=(Sum.inl z : Planes))
  have hd := (h.comp 1 (planeOrbit_hasMFDerivAt 0 z)).mfderiv
  have hx := congrArg (fun L : Real₂ →L[ℝ] ℂ ↦ L X) hd
  change (show ℂ from separatePhaseAction.fundamental X (Sum.inl z))=phaseJet 0 X*z at hx
  exact hx.trans (congrArg (fun u : ℂ ↦ u*z) (phaseJet_imaginary 0 X))

theorem separatePhase_fundamental_inr (X : Real₂) (z : ℂ) :
    (show ℂ from separatePhaseAction.fundamental X (Sum.inr z)) =
      (phaseAngular 1 X:ℂ)*Complex.I*z := by
  have h : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Sum.inr : ℂ → Planes) (phase 1 1*z)
      (ContinuousLinearMap.id ℝ ℂ) := hasMFDerivAt_inr (p:=(Sum.inr z : Planes))
  have hd := (h.comp 1 (planeOrbit_hasMFDerivAt 1 z)).mfderiv
  have hx := congrArg (fun L : Real₂ →L[ℝ] ℂ ↦ L X) hd
  change (show ℂ from separatePhaseAction.fundamental X (Sum.inr z))=phaseJet 1 X*z at hx
  exact hx.trans (congrArg (fun u : ℂ ↦ u*z) (phaseJet_imaginary 1 X))

def planeMoment (i : Fin 2) (z : ℂ) : Real₂ →L[ℝ] ℝ :=
  ((-1/2:ℝ)*Complex.normSq z) • phaseAngular i

theorem planeMoment_smooth (i : Fin 2) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Real₂ →L[ℝ] ℝ) ∞ (planeMoment i) :=
  ((contDiff_const.mul planeNormSq_smooth).smul contDiff_const).contMDiff

/-- Exact Hamiltonian sign for the native contraction dμ = ι_X ω. -/
theorem planeMomentScalar_jet (i : Fin 2) (X : Real₂) (z : ℂ) :
    HasFDerivAt (fun q : ℂ ↦ planeMoment i q X)
      ((-(phaseAngular i X * z.re)) • Complex.reCLM +
        (-(phaseAngular i X * z.im)) • Complex.imCLM) z := by
  have h := ((planeNormSq_jet z).const_mul (-1/2:ℝ)).mul_const (phaseAngular i X)
  change HasFDerivAt (fun q : ℂ ↦ planeMoment i q X) _ z at h
  have he : (phaseAngular i X) • (-1/2:ℝ) • planeNormSqJet z =
      ((-(phaseAngular i X * z.re)) • Complex.reCLM +
        (-(phaseAngular i X * z.im)) • Complex.imCLM : ℂ →L[ℝ] ℝ) := by
    ext v
    change phaseAngular i X*((-1/2)*((2*z.re)*v.re+(2*z.im)*v.im)) =
      -(phaseAngular i X*z.re)*v.re + -(phaseAngular i X*z.im)*v.im
    ring
  rw [← he]
  exact h

theorem planeMoment_area_formula (i : Fin 2) (X : Real₂) (z v : ℂ) :
    (((-(phaseAngular i X * z.re)) • Complex.reCLM +
        (-(phaseAngular i X * z.im)) • Complex.imCLM : ℂ →L[ℝ] ℝ) v) =
      planeAreaBilinear ((phaseAngular i X:ℂ)*Complex.I*z) v := by
  rw [planeAreaBilinear_eval]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem planeMoment_phase_invariant (i : Fin 2) (g : Torus₂) (z : ℂ) :
    planeMoment i (phase i g*z)=planeMoment i z := by
  simp [planeMoment,Complex.normSq_mul,phase_normSq]

#print axioms planeNormSq_jet
#print axioms phaseJet_re_zero
#print axioms separatePhase_fundamental_inl
#print axioms separatePhase_fundamental_inr
#print axioms planeMomentScalar_jet
#print axioms planeMoment_area_formula
#print axioms planeMoment_phase_invariant
end CannasHarness.Smooth.Ch27DisconnectedRefutation
