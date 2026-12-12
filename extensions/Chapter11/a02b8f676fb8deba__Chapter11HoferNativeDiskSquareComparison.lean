import CannasHarness.Chapter11HoferNativeCircularMeanComparison
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Positive superharmonic native unit-disk estimate, tested on a
cartesian unit square. Uses the exact stock polar Jacobian with
actual product Lebesgue integrals, not an asserted Harnack estimate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000
noncomputable section
open scoped ContDiff Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "π" => Real.pi

def nativeUnitCoordinateDisk : Set P := {z | z.1^2+z.2^2≤1}

private theorem nativeUnitCoordinateDisk_measurable : MeasurableSet nativeUnitCoordinateDisk := by
  have hc : Continuous (fun z : P=>z.1^2+z.2^2) := by fun_prop
  exact (isClosed_le hc continuous_const).measurableSet

theorem nativeUnitCoordinateDisk_abs_fst_le {z : P} (hz : z∈nativeUnitCoordinateDisk) :
    |z.1|≤1 := by
  change z.1^2+z.2^2≤1 at hz
  have h : z.1^2≤(1:ℝ)^2 := by nlinarith [sq_nonneg z.2]
  simpa only [abs_one] using (sq_le_sq.mp h)

private theorem nativeUnitCoordinateDisk_abs_snd_le {z : P} (hz : z∈nativeUnitCoordinateDisk) :
    |z.2|≤1 := by
  change z.1^2+z.2^2≤1 at hz
  have h : z.2^2≤(1:ℝ)^2 := by nlinarith [sq_nonneg z.1]
  simpa only [abs_one] using (sq_le_sq.mp h)

private theorem actual_disk_shift_integrable (f : P→ℝ)
    (hf : ContinuousOn f hoferOpenHalfPlane) (s t : ℝ) (hs : 1<s) :
    IntegrableOn (fun z : P=>f (s+z.1,t+z.2)) nativeUnitCoordinateDisk (volume : Measure P) := by
  let K := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hp : Continuous (fun z : P=>(s+z.1,t+z.2)) := by fun_prop
  have hC : ContinuousOn (fun z : P=>f (s+z.1,t+z.2)) K :=
    hf.comp hp.continuousOn (fun z hz=>⟨by change 0<s+z.1; linarith [hz.1.1],mem_univ _⟩)
  apply (hC.integrableOn_compact hK).mono_set
  intro z hz
  exact ⟨abs_le.mp (nativeUnitCoordinateDisk_abs_fst_le hz),abs_le.mp (nativeUnitCoordinateDisk_abs_snd_le hz)⟩

theorem native_disk_integral_eq_radial_circle_integral
    (f : P→ℝ) (hf : ContinuousOn f hoferOpenHalfPlane) (s t : ℝ) (hs : 1<s) :
    (∫ z in nativeUnitCoordinateDisk,f (s+z.1,t+z.2) ∂(volume : Measure P)) =
      ∫ r in (0:ℝ)..1,r*nativePolarCircleIntegral f s t r := by
  let Q := nativeUnitCoordinateDisk
  let g := fun z : P=>f (s+z.1,t+z.2)
  let P₀ := Ioi (0:ℝ) ×ˢ Ioo (-π) π
  let P₁ := Ioc (0:ℝ) 1 ×ˢ Ioo (-π) π
  let v := fun z : P=>z.1*f (nativePolarPoint s t z.1 z.2)
  have h0M : MeasurableSet P₀ := measurableSet_Ioi.prod measurableSet_Ioo
  have h1M : MeasurableSet P₁ := measurableSet_Ioc.prod measurableSet_Ioo
  have hSub : P₁⊆P₀ := fun _ h=>⟨h.1.1,h.2⟩
  have hA : (∫ z in P₀,z.1 • Q.indicator g (polarCoord.symm z)) =
      ∫ z in Q,g z := by
    have h := integral_comp_polarCoord_symm (Q.indicator g)
    rwa [integral_indicator nativeUnitCoordinateDisk_measurable] at h
  have hB : (∫ z in P₀,z.1 • Q.indicator g (polarCoord.symm z)) =
      ∫ z in P₀,P₁.indicator v z := by
    apply setIntegral_congr_fun h0M
    intro z hz
    have hn : (polarCoord.symm z).1^2+(polarCoord.symm z).2^2=z.1^2 := by
      simp only [polarCoord_symm_apply]
      linear_combination z.1^2 * (Real.sin_sq_add_cos_sq z.2)
    have hPos : 0<z.1 := hz.1
    have hEv : polarCoord.symm z∈Q ↔ z∈P₁ := by
      change (polarCoord.symm z).1^2+(polarCoord.symm z).2^2≤1 ↔ z∈P₁
      rw [hn]
      constructor
      · intro hz2
        have hh : z.1≤1 := (sq_le_sq₀ hPos.le zero_le_one).mp (by simpa only [one_pow] using hz2)
        exact ⟨⟨hPos,hh⟩,hz.2⟩
      · intro hz1
        simpa only [one_pow] using (sq_le_sq₀ hPos.le zero_le_one).mpr hz1.1.2
    change z.1 • Q.indicator g (polarCoord.symm z)=P₁.indicator v z
    by_cases hP : z∈P₁
    · rw [indicator_of_mem (hEv.mpr hP),indicator_of_mem hP]
      simp only [v,g,polarCoord_symm_apply,nativePolarPoint,smul_eq_mul]
    · rw [indicator_of_notMem (fun h=>hP (hEv.mp h)),indicator_of_notMem hP,smul_zero]
  rw [setIntegral_indicator h1M,inter_eq_right.mpr hSub] at hB
  have hvC : ContinuousOn v (Icc (0:ℝ) 1 ×ˢ Icc (-π) π) := by
    apply continuous_fst.continuousOn.mul
    apply (native_polar_continuousOn_apply f hf s t).mono
    intro z hz
    exact ⟨⟨by linarith [hz.1.1],hz.1.2.trans_lt hs⟩,mem_univ z.2⟩
  have hvI : IntegrableOn v P₁ (volume : Measure P) :=
    (hvC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (fun _ h=>⟨Ioc_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩)
  have hπ : -π≤π := by linarith [Real.pi_pos]
  calc
    (∫ z in Q,g z) = ∫ z in P₁,v z := hA.symm.trans hB
    _ = ∫ r in Ioc (0:ℝ) 1,∫ θ in Ioo (-π) π,v (r,θ) := setIntegral_prod v hvI
    _ = ∫ r in (0:ℝ)..1,r*nativePolarCircleIntegral f s t r := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      change (∫ θ in Ioo (-π) π,v (r,θ)) = r*nativePolarCircleIntegral f s t r
      rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hπ]
      exact intervalIntegral.integral_const_mul _ _

theorem native_superharmonic_disk_integral_le_center
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hLap : ∀ z∈hoferOpenHalfPlane,nativeCylinderLaplacian f z≤0)
    (s t : ℝ) (hs : 1<s) :
    (∫ z in nativeUnitCoordinateDisk,f (s+z.1,t+z.2) ∂(volume : Measure P))≤π*f (s,t) := by
  rw [native_disk_integral_eq_radial_circle_integral f hf.continuousOn s t hs]
  have hπ : -π≤π := by linarith [Real.pi_pos]
  have hC : ContinuousOn (nativePolarCircleIntegral f s t) (Icc (0:ℝ) 1) := by
    intro r hr
    have hI : r∈Ioo (-s) s := ⟨by linarith [hr.1],hr.2.trans_lt hs⟩
    have h := native_open_compact_interval_integral_hasDerivAt (Ioo (-s) s) isOpen_Ioo _ _
      (native_polar_continuousOn_apply f hf.continuousOn s t)
      (native_polar_continuousOn_radialJet f hf s t)
      (fun q hq θ=>native_polar_radial_hasDerivAt f hf s t q θ (abs_lt.mpr hq)) (-π) π r hπ hI
    exact h.continuousAt.continuousWithinAt
  have h1 : IntervalIntegrable (fun r : ℝ=>r*nativePolarCircleIntegral f s t r) volume 0 1 :=
    (continuous_id.continuousOn.mul hC).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun r : ℝ=>r*((2*π)*f (s,t))) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on zero_le_one h1 h2
    (fun r hr=>mul_le_mul_of_nonneg_left (native_superharmonic_circle_integral_le_center f hf hLap s t hs r hr) hr.1)
  have hLast : (∫ r in (0:ℝ)..1,r*((2*π)*f (s,t)))=π*f (s,t) := by
    calc
      _=∫ r in (0:ℝ)..1,((2*π)*f (s,t))*r:=intervalIntegral.integral_congr (fun r _=>mul_comm _ _)
      _=_:=by rw [intervalIntegral.integral_const_mul,integral_id]; ring
  rwa [hLast] at hh

theorem native_nonnegative_superharmonic_unit_square_le_center
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hLap : ∀ z∈hoferOpenHalfPlane,nativeCylinderLaplacian f z≤0)
    (s t : ℝ) (hs : 1<s)
    (hNon : ∀ z∈nativeUnitCoordinateDisk,0≤f (s+z.1,t+z.2)) :
    (∫ x in (-1/2:ℝ)..(1/2:ℝ),∫ y in (-1/2:ℝ)..(1/2:ℝ), f (s+x,t+y))≤π*f (s,t) := by
  let I := Ioc (-1/2:ℝ) (1/2:ℝ)
  let g := fun z : P=>f (s+z.1,t+z.2)
  have hSub : I×ˢ I⊆nativeUnitCoordinateDisk := by
    intro z hz
    have hx : |z.1|≤(1/2:ℝ) := abs_le.mpr ⟨by linarith [hz.1.1],hz.1.2⟩
    have hy : |z.2|≤(1/2:ℝ) := abs_le.mpr ⟨by linarith [hz.2.1],hz.2.2⟩
    have h1 : z.1^2≤(1/2:ℝ)^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (show (0:ℝ)≤1/2 by norm_num)])
    have h2 : z.2^2≤(1/2:ℝ)^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (show (0:ℝ)≤1/2 by norm_num)])
    change z.1^2+z.2^2≤1
    linarith
  have hI := actual_disk_shift_integrable f hf.continuousOn s t hs
  have hF := (setIntegral_prod (μ:=volume) (ν:=volume) g (hI.mono_set hSub)).symm
  simp_rw [intervalIntegral.integral_of_le (show (-1/2:ℝ)≤1/2 by norm_num)]
  change (∫ x in I,∫ y in I,g (x,y))≤π*f (s,t)
  rw [hF]
  exact (setIntegral_mono_set hI ((ae_restrict_iff' nativeUnitCoordinateDisk_measurable).mpr
    (Eventually.of_forall hNon)) (hSub.eventuallyLE)).trans
      (native_superharmonic_disk_integral_le_center f hf hLap s t hs)

#print axioms native_disk_integral_eq_radial_circle_integral
#print axioms native_superharmonic_disk_integral_le_center
#print axioms native_nonnegative_superharmonic_unit_square_le_center
end CannasHarness.Smooth.Ch11HoferEnergy
