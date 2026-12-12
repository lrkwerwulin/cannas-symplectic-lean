import CannasHarness.Chapter11HoferNativeLogGreenGradient
import CannasHarness.Chapter11HoferNativeTranslatedSlabMass

/-! The exact local Poisson L¹→W¹,¹ inequality on a native
periodic cylinder slab, derived from the unit-disk Green gradient
and compact Fubini. No elliptic inequality is imported. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5600000
noncomputable section
open scoped ContDiff Topology ENNReal
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "π" => Real.pi

def nativeUnitAngularParameter : Set ℝ := Icc (-π) π
def nativeUnitPolarParameters : Set P := Icc (0:ℝ) 1 ×ˢ nativeUnitAngularParameter

private theorem native_firstMode_abs_le (g : P→ℝ) (hg : ContinuousOn g hoferOpenHalfPlane)
    (s t c d r : ℝ) (hr : |r|<s) :
    |nativePolarFirstMode g s t c d r|≤
      (|c|+|d|)*(∫ θ in nativeUnitAngularParameter,|g (nativePolarPoint s t r θ)|) := by
  let B := |c|+|d|
  let G := fun θ : ℝ=>g (nativePolarPoint s t r θ)
  let p := nativeFirstModeWeight c d
  have hπ : -π≤π := by linarith [Real.pi_pos]
  have hc : Continuous G := (native_polar_continuousOn_apply g hg s t).comp_continuous
    (continuous_const.prodMk continuous_id) (fun θ=>⟨abs_lt.mp hr,mem_univ θ⟩)
  have hp : Continuous p := native_firstModeWeight_continuous c d
  have hB (θ : ℝ) : |p θ|≤B := by
    change |c*Real.cos θ+d*Real.sin θ|≤_
    have hc1 := abs_le.mpr ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩
    have hs1 := abs_le.mpr ⟨Real.neg_one_le_sin θ,Real.sin_le_one θ⟩
    calc
      _≤|c*Real.cos θ|+|d*Real.sin θ|:=abs_add_le _ _
      _≤B := by
        rw [abs_mul,abs_mul]
        exact add_le_add
          (mul_le_of_le_one_right (abs_nonneg c) hc1)
          (mul_le_of_le_one_right (abs_nonneg d) hs1)
  have hmono := intervalIntegral.integral_mono_on (μ:=volume) hπ
    ((hp.mul hc).abs.intervalIntegrable _ _)
    ((hc.abs.const_mul B).intervalIntegrable _ _)
    (fun θ _=>by
      change |p θ*G θ|≤B*|G θ|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hB θ) (abs_nonneg _))
  rw [intervalIntegral.integral_const_mul] at hmono
  conv_rhs at hmono => rw [intervalIntegral.integral_of_le hπ,←integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.abs_integral_le_integral_abs hπ).trans hmono

private theorem native_polar_abs_parameter_integral (g : P→ℝ) (hg : ContinuousOn g hoferOpenHalfPlane)
    (s t : ℝ) (hs : 1<s) :
    let U := fun r : ℝ=>∫ θ in nativeUnitAngularParameter,|g (nativePolarPoint s t r θ)|
    IntervalIntegrable U volume 0 1 ∧
    (∫ r in (0:ℝ)..1,U r) =
      ∫ p in nativeUnitPolarParameters,|g (nativePolarPoint s t p.1 p.2)| ∂(volume : Measure P) := by
  let v := fun p : P=>|g (nativePolarPoint s t p.1 p.2)|
  let D := nativeUnitPolarParameters
  let U := fun r : ℝ=>∫ θ in nativeUnitAngularParameter,v (r,θ)
  have hC : ContinuousOn v D := ((native_polar_continuousOn_apply g hg s t).mono (fun p hp=>
    ⟨⟨by linarith [hp.1.1],hp.1.2.trans_lt hs⟩,mem_univ _⟩)).abs
  have hiv : IntegrableOn v D (volume : Measure P) :=
    hC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hivR : Integrable v (((volume : Measure ℝ).restrict (Icc (0:ℝ) 1)).prod
      ((volume : Measure ℝ).restrict nativeUnitAngularParameter)) := by
    rwa [Measure.prod_restrict]
  have hU : IntegrableOn U (Icc (0:ℝ) 1) volume := hivR.integral_prod_left
  change IntervalIntegrable U volume 0 1 ∧ (∫ r in (0:ℝ)..1,U r)=∫ p in D,v p
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hU.mono_set Ioc_subset_Icc_self),?_⟩
  calc
    _=∫ r in Icc (0:ℝ) 1,U r:=by rw [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
    _=_:=(setIntegral_prod v hiv).symm

theorem native_disk_log_green_absolute_direction_bound (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t c d : ℝ) (hs : 1<s) :
    let x := fun θ : ℝ=>|f (nativePolarPoint s t 1 θ)|
    let h := fun p : P=>|nativeCylinderLaplacian f (nativePolarPoint s t p.1 p.2)|
    π*|c*nativeCylinderPartial f domainS (s,t)+d*nativeCylinderPartial f domainT (s,t)| ≤
      (|c|+|d|)*((∫ θ in nativeUnitAngularParameter,x θ)+
        (∫ p in nativeUnitPolarParameters,h p ∂(volume : Measure P))/2) := by
  let H := nativeCylinderLaplacian f
  let G := nativePolarFirstMode H s t c d
  let B := |c|+|d|
  let U := fun r : ℝ=>∫ θ in nativeUnitAngularParameter,|H (nativePolarPoint s t r θ)|
  have hH := native_cylinder_laplacian_smoothOn f hf
  have hCc : ContinuousOn G (Icc (0:ℝ) 1) :=
    (native_polar_firstMode_continuousOn H hH s t c d).mono
      (fun r hr=>⟨by linarith [hr.1],hr.2.trans_lt hs⟩)
  obtain ⟨hUi,hU⟩ := native_polar_abs_parameter_integral H hH.continuousOn s t hs
  have hp : IntervalIntegrable (fun r : ℝ=>|(1-r^2)*G r|) volume 0 1 :=
    (((continuousOn_const.sub (continuous_id.pow 2).continuousOn).mul hCc).abs).intervalIntegrable_of_Icc zero_le_one
  have hLR := intervalIntegral.integral_mono_on zero_le_one hp (hUi.const_mul B) (fun r hr=>by
    have hr0 : 0≤1-r^2 := by nlinarith [hr.1,hr.2,mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
    have hr1 : 1-r^2≤1 := by nlinarith [sq_nonneg r]
    have hR : |r|<s := by
      rw [abs_of_nonneg hr.1]
      exact hr.2.trans_lt hs
    calc
      _≤|G r| := by
        rw [abs_mul,abs_of_nonneg hr0]
        exact mul_le_of_le_one_left (abs_nonneg _) hr1
      _≤_ := native_firstMode_abs_le H hH.continuousOn s t c d r hR)
  rw [intervalIntegral.integral_const_mul,hU] at hLR
  have hh := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans hLR
  have hOuter := native_firstMode_abs_le f hf.continuousOn s t c d 1 (by simpa only [abs_one] using hs)
  have hEq := native_disk_log_green_gradient_formula f hf s t c d hs
  rw [←abs_of_pos Real.pi_pos,←abs_mul,hEq]
  have hTri := abs_sub_le (nativePolarFirstMode f s t c d 1) (0:ℝ)
    ((∫ r in (0:ℝ)..1,(1-r^2)*G r)/2)
  rw [sub_zero,zero_sub,abs_neg,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)] at hTri
  refine hTri.trans ?_
  calc
    _≤B*(∫ θ in nativeUnitAngularParameter,|f (nativePolarPoint s t 1 θ)|)+
      (B*(∫ p in nativeUnitPolarParameters,|H (nativePolarPoint s t p.1 p.2)| ∂(volume : Measure P)))/2 :=
        add_le_add hOuter (div_le_div_of_nonneg_right hh (by norm_num))
    _=_:=by ring

private theorem native_angle_parameter_volume :
    (volume : Measure ℝ).real nativeUnitAngularParameter=2*π := by
  unfold nativeUnitAngularParameter Measure.real
  rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

private theorem native_polar_parameter_volume :
    (volume : Measure P).real nativeUnitPolarParameters=2*π := by
  change (volume.prod volume).real (Icc (0:ℝ) 1 ×ˢ nativeUnitAngularParameter)=_
  rw [Measure.real,Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Icc,show (1:ℝ)-0=1 by ring,
    ENNReal.ofReal_one,ENNReal.toReal_one,one_mul]
  exact native_angle_parameter_volume

/-- Genuine local L¹ gradient estimate on each periodic unit slab,
with only literal L¹ size of f and its Laplacian on a larger slab. -/
theorem native_periodic_poisson_slab_direction_L1 (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hP : ∀ x>0,Function.Periodic (fun t : ℝ=>f (x,t)) 1)
    (hHP : ∀ x>0,Function.Periodic (fun t : ℝ=>nativeCylinderLaplacian f (x,t)) 1)
    (s c d : ℝ) (hs : 1<s) :
    nativeCoordinateSlabIntegral (fun z=>|c*nativeCylinderPartial f domainS z+
      d*nativeCylinderPartial f domainT z|) s (s+1)≤
      (|c|+|d|)*(2*nativeCoordinateSlabIntegral (fun z=>|f z|) (s-1) (s+2)+
        nativeCoordinateSlabIntegral (fun z=>|nativeCylinderLaplacian f z|) (s-1) (s+2)) := by
  let S := nativeCoordinateSlab s (s+1)
  let H := nativeCylinderLaplacian f
  let F := fun z : P=>|f z|
  let G := fun z : P=>|H z|
  let J := fun z : P=>|c*nativeCylinderPartial f domainS z+d*nativeCylinderPartial f domainT z|
  let δ₁ := fun θ : ℝ=>(Real.cos θ,Real.sin θ)
  let δ₂ := fun p : P=>(p.1*Real.cos p.2,p.1*Real.sin p.2)
  let B := |c|+|d|
  let B1 := fun z : P=>∫ θ in nativeUnitAngularParameter,F (z+δ₁ θ)
  let B2 := fun z : P=>∫ p in nativeUnitPolarParameters,G (z+δ₂ p) ∂(volume : Measure P)
  have hpF (x : ℝ) (hx : 0<x) : Function.Periodic (fun t : ℝ=>F (x,t)) 1 :=
    fun t=>congrArg abs (hP x hx t)
  have hpG (x : ℝ) (hx : 0<x) : Function.Periodic (fun t : ℝ=>G (x,t)) 1 :=
    fun t=>congrArg abs (hHP x hx t)
  have hd1 : Continuous δ₁ := Real.continuous_cos.prodMk Real.continuous_sin
  have hd2 : Continuous δ₂ := by dsimp [δ₂]; fun_prop
  obtain ⟨hI1,hB1⟩ := native_coordinate_slab_kernel_positive_bound volume nativeUnitAngularParameter
    isCompact_Icc F hf.continuousOn.abs hpF (fun _ _=>abs_nonneg _) s hs δ₁ hd1.continuousOn
    (fun θ _=>abs_le.mpr ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩)
  obtain ⟨hI2,hB2⟩ := native_coordinate_slab_kernel_positive_bound volume nativeUnitPolarParameters
    (isCompact_Icc.prod isCompact_Icc) G (native_cylinder_laplacian_smoothOn f hf).continuousOn.abs hpG
    (fun _ _=>abs_nonneg _) s hs δ₂ hd2.continuousOn
    (fun p hp=>by
      change |p.1*Real.cos p.2|≤1
      rw [abs_mul,abs_of_nonneg hp.1.1]
      exact (mul_le_of_le_one_right hp.1.1 (abs_le.mpr ⟨Real.neg_one_le_cos p.2,Real.cos_le_one p.2⟩)).trans hp.1.2)
  have hJ : IntegrableOn J S (volume : Measure P) := by
    have hC : ContinuousOn J hoferOpenHalfPlane := by
      have hA := (nativeCylinderPartial_smoothOn_halfPlane f hf domainS).continuousOn
      have hB := (nativeCylinderPartial_smoothOn_halfPlane f hf domainT).continuousOn
      exact ((continuousOn_const.mul hA).add (continuousOn_const.mul hB)).abs
    exact (hC.mono (native_coordinate_slab_mem_halfPlane _ _ (by linarith))).integrableOn_compact
      (native_coordinate_slab_compact _ _)
  have hBI : IntegrableOn (fun z : P=>B2 z/2) S (volume : Measure P) := hI2.div_const 2
  have hLe : (∫ z in S,π*J z)≤∫ z in S,B*(B1 z+B2 z/2) := by
    apply setIntegral_mono_on (hJ.const_mul π) ((hI1.add hBI).const_mul B)
      (native_coordinate_slab_measurable _ _)
    rintro ⟨x,y⟩ hz
    change π*J (x,y)≤B*(B1 (x,y)+B2 (x,y)/2)
    have h₁ : B1 (x,y)=∫ θ in nativeUnitAngularParameter,|f (nativePolarPoint x y 1 θ)| := by
      simp [B1,F,δ₁,nativePolarPoint]
    have h₂ : B2 (x,y)=∫ p in nativeUnitPolarParameters,|H (nativePolarPoint x y p.1 p.2)| ∂(volume : Measure P) := rfl
    rw [h₁,h₂]
    exact native_disk_log_green_absolute_direction_bound f hf x y c d (hs.trans_le hz.1.1)
  rw [integral_const_mul,integral_const_mul,integral_add hI1 hBI,integral_div] at hLe
  rw [native_angle_parameter_volume] at hB1
  rw [native_polar_parameter_volume] at hB2
  have h1 := add_le_add hB1 (div_le_div_of_nonneg_right hB2 (by norm_num : (0:ℝ)≤2))
  have h2 := hLe.trans (mul_le_mul_of_nonneg_left h1 (by positivity : 0≤B))
  apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
  change π*(∫ z in S,J z)≤π*(B*(2*nativeCoordinateSlabIntegral F (s-1) (s+2)+
    nativeCoordinateSlabIntegral G (s-1) (s+2)))
  calc
    _≤B*((2*π)*nativeCoordinateSlabIntegral F (s-1) (s+2)+
        ((2*π)*nativeCoordinateSlabIntegral G (s-1) (s+2))/2):=h2
    _=_:=by ring

theorem native_periodic_poisson_slab_W11 (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hP : ∀ x>0,Function.Periodic (fun t : ℝ=>f (x,t)) 1)
    (hHP : ∀ x>0,Function.Periodic (fun t : ℝ=>nativeCylinderLaplacian f (x,t)) 1)
    (s : ℝ) (hs : 1<s) :
    nativeCoordinateSlabIntegral (fun z=>|nativeCylinderPartial f domainS z|) s (s+1)+
    nativeCoordinateSlabIntegral (fun z=>|nativeCylinderPartial f domainT z|) s (s+1)≤
      4*nativeCoordinateSlabIntegral (fun z=>|f z|) (s-1) (s+2)+
      2*nativeCoordinateSlabIntegral (fun z=>|nativeCylinderLaplacian f z|) (s-1) (s+2) := by
  have h1 := native_periodic_poisson_slab_direction_L1 f hf hP hHP s 1 0 hs
  have h2 := native_periodic_poisson_slab_direction_L1 f hf hP hHP s 0 1 hs
  simp only [abs_one,abs_zero,one_mul,zero_mul,add_zero,zero_add] at h1 h2
  linarith

#print axioms native_disk_log_green_absolute_direction_bound
#print axioms native_periodic_poisson_slab_direction_L1
#print axioms native_periodic_poisson_slab_W11
end CannasHarness.Smooth.Ch11HoferEnergy
