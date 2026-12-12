import CannasHarness.Chapter28NativeOneParameterUniqueness
import CannasHarness.Chapter28ActualStabilizerRetraction

/-! Compare actual ORIGINAL native one-parameter groups by their true
initial velocity. No Lie exponential uniqueness theorem is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeOneParameterSameVelocity
open CannasHarness.Chapter28NativeOneParameterUniqueness
open CannasHarness.Chapter28ActualStabilizerRetraction
variable {D G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ID" => 𝓘(ℝ,D)

/-- The literal original native jet, exposed with the flat model type
so operations never select incompatible point-dependent instances. -/
def actualNativeCurveInitialJet (f : ℝ→G) : ℝ→L[ℝ]D := mfderiv IR ID f 0

/-- True native first derivative of a product of curves through1. -/
theorem actual_native_curve_mul_initial_jet (f g : ℝ→G) (hf0 : f 0=1) (hg0 : g 0=1)
    (hf : ContMDiff IR ID ∞ f) (hg : ContMDiff IR ID ∞ g) :
    actualNativeCurveInitialJet (D := D) (fun t ↦ f t*g t)=
      actualNativeCurveInitialJet (D := D) f+actualNativeCurveInitialJet (D := D) g := by
  have hfD := (hf 0).mdifferentiableAt (by simp)
  have hgD := (hg 0).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt ((ID).prod ID) ID (fun z : G×G ↦ z.1*z.2) (f 0,g 0) :=
    (contMDiff_mul (I := ID) (n := ∞)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (0 : ℝ) hm (hfD.prodMk hgD)
  have hp := mfderiv_prodMk hfD hgD
  change (mfderiv IR ID ((fun z : G×G ↦ z.1*z.2) ∘ (fun t ↦ (f t,g t))) 0 : ℝ→L[ℝ]D)=
    (mfderiv ((ID).prod ID) ID (fun z : G×G ↦ z.1*z.2) (f 0,g 0) : (D×D)→L[ℝ]D).comp
      (mfderiv IR ((ID).prod ID) (fun t ↦ (f t,g t)) 0 : ℝ→L[ℝ](D×D)) at hc
  rw [hp,hf0,hg0] at hc
  have hcFlat : actualNativeCurveInitialJet (D := D) (fun t ↦ f t*g t)=
      (mfderiv ((ID).prod ID) ID (fun z : G×G ↦ z.1*z.2) (1,1) : (D×D)→L[ℝ]D).comp
        ((actualNativeCurveInitialJet (D := D) f).prod (actualNativeCurveInitialJet (D := D) g)) := hc
  rw [hcFlat]
  apply ContinuousLinearMap.ext
  intro t
  exact actual_group_mul_unit_jet _ _

/- Reverse real time has the negative original native initial jet. -/
omit [CommGroup G] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem actual_native_curve_neg_time_initial_jet (g : ℝ→G) (hg : ContMDiff IR ID ∞ g) :
    actualNativeCurveInitialJet (D := D) (fun t ↦ g (-t))= -actualNativeCurveInitialJet (D := D) g := by
  let L : ℝ→L[ℝ]ℝ := -ContinuousLinearMap.id ℝ ℝ
  have h0 : L 0=0 := map_zero L
  have hD : MDifferentiableAt IR ID g (L 0) := by rw [h0]; exact (hg 0).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (0 : ℝ) hD L.differentiableAt.mdifferentiableAt
  change (mfderiv IR ID (g ∘ L) 0 : ℝ→L[ℝ]D)=
    (mfderiv IR ID g (L 0) : ℝ→L[ℝ]D).comp (mfderiv IR IR L 0 : ℝ→L[ℝ]ℝ) at hc
  rw [h0,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at hc
  have hcFlat : actualNativeCurveInitialJet (D := D) (fun t ↦ g (-t))=
      (actualNativeCurveInitialJet (D := D) g).comp L := hc
  rw [hcFlat]
  apply ContinuousLinearMap.ext
  intro t
  exact (actualNativeCurveInitialJet (D := D) g).map_neg t

/- A native derivative on the genuine real line is determined by its
value at the literal tangent1. No dimension/rank witness is supplied. -/
omit [CommGroup G] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem actual_real_native_jet_eq_of_velocity_eq (f g : ℝ→G)
    (h : mfderiv IR ID f 0 (1 : ℝ)=mfderiv IR ID g 0 (1 : ℝ)) :
    actualNativeCurveInitialJet (D := D) f=actualNativeCurveInitialJet (D := D) g := by
  apply ContinuousLinearMap.ext
  intro t
  change actualNativeCurveInitialJet (D := D) f 1=actualNativeCurveInitialJet (D := D) g 1 at h
  have hf := (actualNativeCurveInitialJet (D := D) f).map_smul t (1 : ℝ)
  have hg := (actualNativeCurveInitialJet (D := D) g).map_smul t (1 : ℝ)
  calc
    actualNativeCurveInitialJet (D := D) f t=t•actualNativeCurveInitialJet (D := D) f 1 := by
      simpa only [smul_eq_mul,mul_one] using hf
    _=t•actualNativeCurveInitialJet (D := D) g 1 := congrArg (fun v : D ↦ t•v) h
    _=actualNativeCurveInitialJet (D := D) g t := by
      simpa only [smul_eq_mul,mul_one] using hg.symm


variable [FiniteDimensional ℝ D]

/-- Actual smooth one-parameter groups into the same ORIGINAL torus
with the same ORIGINAL native initial velocity agree at every time. -/
theorem actual_native_oneparameter_eq_of_same_velocity (f g : ℝ→G)
    (hf0 : f 0=1) (hg0 : g 0=1)
    (hfadd : ∀t s,f (t+s)=f t*f s) (hgadd : ∀t s,g (t+s)=g t*g s)
    (hf : ContMDiff IR ID ∞ f) (hg : ContMDiff IR ID ∞ g)
    (hvel : mfderiv IR ID f 0 (1 : ℝ)=mfderiv IR ID g 0 (1 : ℝ)) : f=g := by
  let h : ℝ→G := fun t ↦ f t*g (-t)
  have h0 : h 0=1 := by change f 0*g (-0)=1; rw [neg_zero,hf0,hg0,one_mul]
  have ha (t s : ℝ) : h (t+s)=h t*h s := by
    change f (t+s)*g (-(t+s))=(f t*g (-t))*(f s*g (-s))
    rw [hfadd,neg_add,hgadd]
    ac_rfl
  have hgs : ContMDiff IR ID ∞ (fun t ↦ g (-t)) := hg.comp contDiff_neg.contMDiff
  have hs : ContMDiff IR ID ∞ h := hf.mul hgs
  have hj : mfderiv IR ID h 0=0 := by
    have hzero : g (-0)=1 := by rw [neg_zero,hg0]
    have hp := actual_native_curve_mul_initial_jet f (fun t ↦ g (-t)) hf0 hzero hf hgs
    rw [actual_native_curve_neg_time_initial_jet g hg,
      actual_real_native_jet_eq_of_velocity_eq f g hvel,add_neg_cancel] at hp
    exact hp
  have hh := actual_native_oneparameter_zero_jet_trivial h h0 ha hs hj
  funext t
  have hinv : g (-t)=(g t)⁻¹ := by
    have he := hgadd t (-t)
    rw [add_neg_cancel,hg0] at he
    exact (eq_inv_iff_mul_eq_one).mpr (by simpa only [mul_comm] using he.symm)
  have he := hh t
  change f t*g (-t)=1 at he
  rw [hinv,mul_inv_eq_one] at he
  exact he

end CannasHarness.Chapter28NativeOneParameterSameVelocity
