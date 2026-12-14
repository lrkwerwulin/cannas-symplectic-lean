import CannasHarness.Chapter25ActualHopfNativeSubmersion

/-! The vertical line of the very same original native round Hopf map.
Use the actual original diagonal rotation with its radian clock.
One unit of real time at zero differentiates to i times each original
complex coordinate. No independent circle atlas or general bundle
structure is assumed for the radian quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2900000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open Set Function
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (Radian circlePhase_cast)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeSubmersion
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Smooth.Ch11ActualS3Stereo

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IT" => 𝓘(ℝ,X3)
local notation "IW" => 𝓘(ℝ,ComplexPair)

def actualHopfRadianOrbit (z : HopfS3) (t : ℝ) : HopfS3 :=
  rotate (Multiplicative.ofAdd (t : Radian)) z

theorem actualHopfRadianOrbit_coordinate (z : HopfS3) (t : ℝ) (i : Fin 2) :
    (actualHopfRadianOrbit z t).val i = Complex.exp ((t : ℂ) * Complex.I) * z.val i := by
  rw [actualHopfRadianOrbit, rotate_coordinate]
  exact congrArg (fun u : ℂ => u * z.val i) (circlePhase_cast t)

theorem actualHopfRadianOrbit_zero (z : HopfS3) : actualHopfRadianOrbit z 0 = z := by
  apply Subtype.ext
  funext i
  rw [actualHopfRadianOrbit_coordinate]
  simp

theorem actualHopfRadianOrbit_contMDiff (z : HopfS3) :
    ContMDiff IR IT ∞ (actualHopfRadianOrbit z) := by
  have hφ : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hv : ContMDiff IR IW ∞ (fun t => (actualHopfRadianOrbit z t).val) := by
    apply contMDiff_pi_space.mpr
    intro i
    simp only [actualHopfRadianOrbit_coordinate]
    exact (hφ.mul contDiff_const).contMDiff
  have hc : Continuous (actualHopfRadianOrbit z) :=
    hv.continuous.subtype_mk (fun t => (actualHopfRadianOrbit z t).property)
  intro t
  exact hopfS3_contMDiffAt_of_val t hc.continuousAt hv.contMDiffAt

theorem actualHopfRadianOrbit_projects (z : HopfS3) (t : ℝ) :
    actualHopfRound (actualHopfRadianOrbit z t) = actualHopfRound z :=
  actualHopfRound_rotation (Multiplicative.ofAdd (t : Radian)) z

/-- The actual orbit tangent, differentiating in radians at the identity. -/
def actualHopfVerticalGenerator (z : HopfS3) : TangentSpace IT z :=
  mfderiv IR IT (actualHopfRadianOrbit z) 0 (1 : ℝ)

def actualHopfSlot (i : Fin 2) (z : HopfS3) : ℂ := z.val i

private theorem actualHopfSlot_contMDiff (i : Fin 2) :
    ContMDiff IT IB ∞ (actualHopfSlot i) :=
  (ContinuousLinearMap.proj i : ComplexPair →L[ℝ] ℂ).contMDiff.comp
    actualHopfS3_val_contMDiff

private theorem actualHopfRadianOrbit_slot_hasDerivAt (z : HopfS3) (i : Fin 2) :
    HasDerivAt (actualHopfSlot i ∘ actualHopfRadianOrbit z) (Complex.I * z.val i) 0 := by
  let A : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have h₀ : HasFDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) A 0 :=
    (Complex.ofRealCLM.hasFDerivAt (x := 0)).mul_const Complex.I
  have h₁ : HasFDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) A 0 := by
    simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] using h₀.cexp
  have he : A (1 : ℝ) = Complex.I := by simp [A]
  have h₂ : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      Complex.I 0 := he ▸ h₁.hasDerivAt
  have hF : actualHopfSlot i ∘ actualHopfRadianOrbit z =
      fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * z.val i :=
    funext (fun t => actualHopfRadianOrbit_coordinate z t i)
  rw [hF]
  exact h₂.mul_const (z.val i)

theorem actualHopfVerticalGenerator_coordinate (z : HopfS3) (i : Fin 2) :
    mfderiv IT IB (actualHopfSlot i) z (actualHopfVerticalGenerator z) = Complex.I * z.val i := by
  have hS : MDifferentiableAt IT IB (actualHopfSlot i) z :=
    (actualHopfSlot_contMDiff i).mdifferentiableAt (by simp)
  have hO : MDifferentiableAt IR IT (actualHopfRadianOrbit z) 0 :=
    (actualHopfRadianOrbit_contMDiff z).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (0 : ℝ) hS hO (actualHopfRadianOrbit_zero z)
    (1 : ℝ)
  change mfderiv IR IB (actualHopfSlot i ∘ actualHopfRadianOrbit z) 0 (1 : ℝ) =
    mfderiv IT IB (actualHopfSlot i) z (actualHopfVerticalGenerator z) at h
  have hflat :
      (fderiv ℝ (actualHopfSlot i ∘ actualHopfRadianOrbit z) 0) (1 : ℝ) =
        Complex.I * z.val i :=
    fderiv_apply_one_eq_deriv.trans (actualHopfRadianOrbit_slot_hasDerivAt z i).deriv
  exact h.symm.trans
    ((congrArg (fun A : ℝ →L[ℝ] ℂ => A (1 : ℝ)) mfderiv_eq_fderiv).trans hflat)

theorem actualHopfVerticalGenerator_nonzero (z : HopfS3) :
    actualHopfVerticalGenerator z ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, actualHopfRound z ∈ cap i := by
    rcases actualCaps_cover (actualHopfRound z) with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  have hn : z.val i ≠ 0 := (actualCapTotal_pivot_iff i z).1 hi
  intro h
  have hh := actualHopfVerticalGenerator_coordinate z i
  rw [h,map_zero] at hh
  exact (mul_ne_zero Complex.I_ne_zero hn) hh.symm

theorem actualHopfVerticalGenerator_in_kernel (z : HopfS3) :
    mfderiv IT IB actualHopfRound z (actualHopfVerticalGenerator z) = 0 := by
  have hQ : MDifferentiableAt IT IB actualHopfRound z :=
    actualHopfRound_contMDiff.mdifferentiableAt (by simp)
  have hO : MDifferentiableAt IR IT (actualHopfRadianOrbit z) 0 :=
    (actualHopfRadianOrbit_contMDiff z).mdifferentiableAt (by simp)
  have hh := mfderiv_comp_apply_of_eq (0 : ℝ) hQ hO (actualHopfRadianOrbit_zero z)
    (1 : ℝ)
  change mfderiv IR IB (actualHopfRound ∘ actualHopfRadianOrbit z) 0 (1 : ℝ) =
    mfderiv IT IB actualHopfRound z (actualHopfVerticalGenerator z) at hh
  have hp : actualHopfRound ∘ actualHopfRadianOrbit z = fun _ : ℝ => actualHopfRound z :=
    funext (actualHopfRadianOrbit_projects z)
  rw [hp,mfderiv_const,zero_apply] at hh
  exact hh.symm

private theorem actualComplexRealDimension : Module.finrank ℝ ℂ = 2 := by
  calc
    Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) :=
      Complex.equivRealProdCLM.toLinearEquiv.finrank_eq
    _ = 2 := by simp

/-- The true native differential has no other vertical dimensions.
This uses injectivity of the nonzero orbit line and the already verified
surjectivity of the same original round projection, not an abstract model. -/
theorem actualHopfRound_mfderiv_kernel (z : HopfS3) :
    (mfderiv IT IB actualHopfRound z).ker =
      Submodule.span ℝ {actualHopfVerticalGenerator z} := by
  let D : X3 →ₗ[ℝ] ℂ := (mfderiv IT IB actualHopfRound z).toLinearMap
  let V : X3 := actualHopfVerticalGenerator z
  change D.ker = Submodule.span ℝ {V}
  have hs : Surjective D := actualHopfRound_mfderiv_surjective z
  have hDim : Module.finrank ℝ D.ker = 1 := by
    have h := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, actualComplexRealDimension,
      Module.finrank_fin_fun] at h
    omega
  have hV : V ≠ 0 := actualHopfVerticalGenerator_nonzero z
  have hspan : Module.finrank ℝ (Submodule.span ℝ {V}) = 1 := finrank_span_singleton hV
  have hle : Submodule.span ℝ {V} ≤ D.ker := by
    apply Submodule.span_le.mpr
    intro v hv
    have hv' : v = V := Set.mem_singleton_iff.mp hv
    subst v
    exact LinearMap.mem_ker.mpr (actualHopfVerticalGenerator_in_kernel z)
  exact (Submodule.eq_of_le_of_finrank_le hle (by rw [hDim,hspan])).symm

#print axioms actualHopfRadianOrbit_coordinate
#print axioms actualHopfRadianOrbit_contMDiff
#print axioms actualHopfVerticalGenerator_coordinate
#print axioms actualHopfVerticalGenerator_nonzero
#print axioms actualHopfVerticalGenerator_in_kernel
#print axioms actualHopfRound_mfderiv_kernel
end CannasHarness.Chapter25ActualHopfNativeVerticalKernel
