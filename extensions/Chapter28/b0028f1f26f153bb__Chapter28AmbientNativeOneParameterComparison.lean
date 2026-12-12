import CannasHarness.Chapter28NativeOneParameterSameVelocity
import CannasHarness.Chapter28RawOriginalAmbientPeriodData

/-! Native period comparison on the SAME original D/G. Supplied data
below are exactly the previously constructed raw original-data output. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28AmbientNativeOneParameterComparison
open CannasHarness.Chapter28OriginalAmbientExponential
open CannasHarness.Chapter28NativeOneParameterSameVelocity
variable {D G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ID" => 𝓘(ℝ,D)
variable (A : NativeAmbientPeriodData D G)

def actualAmbientOneParameter (b : D) (t : ℝ) : G := A.exponential (t•b)

theorem actualAmbientOneParameter_zero (b : D) : actualAmbientOneParameter A b 0=1 := by
  change A.exponential ((0 : ℝ)•b)=1
  rw [zero_smul,A.zero]

theorem actualAmbientOneParameter_add (b : D) (t s : ℝ) :
    actualAmbientOneParameter A b (t+s)=actualAmbientOneParameter A b t*actualAmbientOneParameter A b s := by
  change A.exponential ((t+s)•b)=A.exponential (t•b)*A.exponential (s•b)
  rw [add_smul,A.add]

theorem actualAmbientOneParameter_smooth (b : D) : ContMDiff IR ID ∞ (actualAmbientOneParameter A b) := by
  have hs : ContDiff ℝ ∞ (fun t : ℝ ↦ t•b) := contDiff_id.smul contDiff_const
  exact A.smooth.comp hs.contMDiff

theorem actualAmbientOneParameter_native_velocity (b : D) :
    mfderiv IR ID (actualAmbientOneParameter A b) 0 (1 : ℝ)=b := by
  let L : ℝ→L[ℝ]D := ContinuousLinearMap.toSpanSingleton ℝ b
  have h0 : L 0=0 := map_zero L
  have hs : MDifferentiableAt ID ID A.exponential (L 0) := by
    rw [h0]
    exact (A.smooth 0).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (0 : ℝ) hs L.differentiableAt.mdifferentiableAt
  change (mfderiv IR ID (A.exponential ∘ L) 0 : ℝ→L[ℝ]D)=
    (mfderiv ID ID A.exponential (L 0) : D→L[ℝ]D).comp
      (mfderiv IR ID L 0 : ℝ→L[ℝ]D) at hc
  rw [h0,A.native_jet,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at hc
  have hFlat : actualNativeCurveInitialJet (D := D) (actualAmbientOneParameter A b)=
      (ContinuousLinearMap.id ℝ D).comp L := hc
  have he := congrArg (fun f : ℝ→L[ℝ]D ↦ f 1) hFlat
  exact he.trans (ContinuousLinearMap.toSpanSingleton_apply_one ℝ b)

variable [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- No canonical-exponential comparison is input. The native derivative
and actual one-parameter group laws construct it for every real time. -/
theorem actual_native_oneparameter_eq_ambient (b : D) (f : ℝ→G)
    (hf0 : f 0=1) (hfadd : ∀t s,f (t+s)=f t*f s)
    (hf : ContMDiff IR ID ∞ f) (hvel : mfderiv IR ID f 0 (1 : ℝ)=b) :
    f=actualAmbientOneParameter A b :=
  actual_native_oneparameter_eq_of_same_velocity f (actualAmbientOneParameter A b)
    hf0 (actualAmbientOneParameter_zero A b) hfadd (actualAmbientOneParameter_add A b)
    hf (actualAmbientOneParameter_smooth A b)
    (hvel.trans (actualAmbientOneParameter_native_velocity A b).symm)

/-- In particular the constructed ORIGINAL group exponential does not
depend on which original fixed point/faithful native slice chose it. -/
theorem actual_native_ambient_exponentials_agree (B : NativeAmbientPeriodData D G) :
    A.exponential=B.exponential := by
  funext b
  have h := actual_native_oneparameter_eq_ambient A b (actualAmbientOneParameter B b)
    (actualAmbientOneParameter_zero B b) (actualAmbientOneParameter_add B b)
    (actualAmbientOneParameter_smooth B b) (actualAmbientOneParameter_native_velocity B b)
  have he := congrFun h 1
  simpa only [actualAmbientOneParameter,one_smul] using he.symm

/-- Exact full period kernels agree, not merely their real spans. -/
theorem actual_native_ambient_period_lattices_agree (B : NativeAmbientPeriodData D G) :
    A.lattice=B.lattice := by
  ext b
  rw [A.lattice_iff,B.lattice_iff,actual_native_ambient_exponentials_agree A B]

end CannasHarness.Chapter28AmbientNativeOneParameterComparison
