import CannasHarness.Chapter28NativeKernelTopFixedPoint
import CannasHarness.Chapter28ActualStabilizerRetraction

/-! Native one-parameter uniqueness from the checked actual orbit
factorization, without assuming a Lie exponential comparison theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeOneParameterUniqueness
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28NativeKernelTopFixedPoint
open CannasHarness.Chapter28ActualStabilizerRetraction

/-- The unchanged real line, only its multiplication spelling is the
additive group law; native charts remain the identity real chart. -/
local instance realParameterChart : ChartedSpace ℝ (Multiplicative ℝ) :=
  inferInstanceAs (ChartedSpace ℝ ℝ)
local instance realParameterConnected : PreconnectedSpace (Multiplicative ℝ) :=
  inferInstanceAs (PreconnectedSpace ℝ)
local instance realParameterLie : LieGroup 𝓘(ℝ,ℝ) ∞ (Multiplicative ℝ) where
  toIsManifold := inferInstanceAs (IsManifold 𝓘(ℝ,ℝ) ∞ ℝ)
  contMDiff_mul := by
    change ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ×ℝ ↦ z.1+z.2)
    exact contMDiff_fst.add contMDiff_snd
  contMDiff_inv := by
    change ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ ↦ -t)
    exact contDiff_neg.contMDiff

variable {D G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ID" => 𝓘(ℝ,D)

/-- A genuinely smooth one-parameter group with zero ORIGINAL native
jet is the constant group identity for every real time. -/
theorem actual_native_oneparameter_zero_jet_trivial (h : ℝ→G)
    (h0 : h 0=1) (hadd : ∀t s,h (t+s)=h t*h s)
    (hs : ContMDiff IR ID ∞ h) (hj : mfderiv IR ID h 0=0) : ∀t : ℝ,h t=1 := by
  let act : SmoothAction ℝ (Multiplicative ℝ) D G :=
    {action := fun t g ↦ h t.toAdd*g
     one := by intro g; change h 0*g=g; rw [h0,one_mul]
     mul := by intro t s g; change h (t.toAdd+s.toAdd)*g=h t.toAdd*(h s.toAdd*g); rw [hadd,mul_assoc]
     smooth := by
       change ContMDiff ((IR).prod ID) ID ∞ (fun z : Multiplicative ℝ×G ↦ h z.1.toAdd*z.2)
       exact (hs.comp contMDiff_fst).mul contMDiff_snd}
  have hK : nativeOrbitKernel (ψ := act) (p := (1 : G))=⊤ := by
    change (mfderiv IR ID (fun t : Multiplicative ℝ ↦ h t.toAdd*1) 1).ker=⊤
    have he : (fun t : Multiplicative ℝ ↦ h t.toAdd*1)=(fun t : Multiplicative ℝ ↦ h t.toAdd) := funext (fun t ↦ mul_one _)
    rw [he]
    change (mfderiv IR ID h 0).ker=⊤
    rw [hj]
    exact LinearMap.ker_zero
  have hf := actual_fixed_point_of_native_kernel_top hK
  intro t
  have he := hf (Multiplicative.ofAdd t)
  change h t*1=1 at he
  simpa only [mul_one] using he

end CannasHarness.Chapter28NativeOneParameterUniqueness
