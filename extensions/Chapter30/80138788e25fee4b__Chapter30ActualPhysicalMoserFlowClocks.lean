import CannasHarness.Chapter30ActualPhysicalMoserPhaseFlow
import CannasHarness.Chapter30ActualTransverseCompleteFlow

/-! Actual complete narrow-band Moser flow. First the literal physical
clock is constant by uniqueness of the projected zero ODE. Only
then, on the unit physical mask, does the separate Moser parameter
satisfy the unmasked scalar time-bump ODE. The actual reference is
fixed by comparing the genuine autonomous trajectories. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Function Topology Manifold Metric
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand Ch30ActualCompactMoser
open Ch27NativeCompactFlow Ch30ActualCircleCoupling Ch30ActualTransverseTube
open CannasHarness.Chapter28ActualNativeMoserInverseField

variable {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "VM" => (F×ℝ)
local notation "VS" => (ℝ×VM)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,VM)
local notation "IS" => 𝓘(ℝ,VS)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => P×Clock(r)
local notation:max "Space(" r ")" => ℝ×Band(r)
variable {r : ℝ} {act : SmoothAction StockCircleModel Circle F P}
local notation "Data" => ActualNativeClockMoserData r act
local notation:max "V(" B ")" => actualNativeCompactPhysicalMoserSuspension B
local notation:max "Family(" B ")" => actualNativeAffineClockMoserPair (ActualNativeClockMoserData.endpoint (B:Data))
  (ActualNativeClockMoserData.primitive (B:Data))

theorem actual_native_physical_moser_flow_constant_clock
    (B : Data) (Φ : ActualNativeCompleteFlow (V(B))) (x : Space(r)) (t : ℝ) :
    (Φ.eval (x,t)).2.2.val=x.2.2.val := by
  let f (z : Space(r)) : ℝ := z.2.2.val
  let χ : ℝ→ℝ := fun _=>0
  have hJ (z : Space(r)) : actualTubeScalarDerivative (E:=VS) f z ((V(B)).atPoint z)=χ (f z) :=
    (actual_native_physical_moser_clock_jet z ((V(B)).atPoint z)).trans
      (actual_native_compact_physical_suspension_physical_zero B z)
  have hχ : ContMDiff IR (IR).tangent 1 (fun y : ℝ=>(⟨y,χ y⟩:TangentBundle IR ℝ)) := by
    intro y
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have hG := actual_tube_project_complete_flow_scalar_curve (V(B)) Φ f
    (actual_native_physical_moser_clock_smooth r) χ hJ x
  let c : ℝ→ℝ := fun _=>f x
  have hC : IsMIntegralCurve (I:=IR) c χ := by
    intro u
    change HasMFDerivAt IR IR c u ((1:ℝ→L[ℝ]ℝ).smulRight 0)
    rw [ContinuousLinearMap.smulRight_zero]
    exact hasMFDerivAt_const (I:=IR) (I':=IR) (f x) u
  have h0 : f (Φ.eval (x,0))=c 0 := congrArg f (Φ.zero x)
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hχ hG hC h0) t

/-- On the unit physical mask, the real Moser parameter follows the
usual time-bump equation on the whole actual trajectory. The mask
being 1 at every later point is a consequence of the first ODE. -/
theorem actual_native_physical_moser_parameter_integral_curve
    (B : Data) (Φ : ActualNativeCompleteFlow (V(B))) (x : Space(r))
    (hSmall : |x.2.2.val|≤r/4) :
    IsMIntegralCurve (I:=IR) (fun t=>(Φ.eval (x,t)).1-1/2) actualMoserClockBump := by
  let f (z : Space(r)) : ℝ := z.1-1/2
  have hF : ContMDiff IS IR ∞ f := by
    rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
    exact contMDiff_fst.sub contMDiff_const
  intro t
  let z := Φ.eval (x,t)
  let d : VS→L[ℝ]ℝ := mfderiv IS IR f z
  have hP : z.2.2.val=x.2.2.val := actual_native_physical_moser_flow_constant_clock B Φ x t
  have hK : actualNativeMoserPhysicalBump B.positive z.2.2.val=1 := by
    rw [hP]
    exact actual_native_moser_physical_bump_one B.positive x.2.2.val hSmall
  have hJet : d ((V(B)).atPoint z)=actualMoserClockBump (f z) := by
    change (show VS→L[ℝ]ℝ from mfderiv IS IR f z) ((V(B)).atPoint z)=_
    rw [actual_native_moser_parameter_clock_jet,actual_native_compact_physical_suspension_coefficients]
    change actualNativeMoserPhysicalBump B.positive z.2.2.val*actualMoserClockWeight z.1=_
    rw [hK,one_mul]
    rfl
  have he : d.comp ((1:ℝ→L[ℝ]ℝ).smulRight ((V(B)).atPoint z)) =
      (1:ℝ→L[ℝ]ℝ).smulRight (actualMoserClockBump (f z)) := by
    apply ContinuousLinearMap.ext
    intro u
    change d (u • (V(B)).atPoint z)=u • actualMoserClockBump (f z)
    rw [map_smul,hJet]
  have hD : HasMFDerivAt IS IR f z d := (hF.mdifferentiableAt (by simp)).hasMFDerivAt
  exact (hD.comp t (Φ.derivative x t)).congr_mfderiv he

theorem actual_native_physical_moser_flow_parameter
    (B : Data) (Φ : ActualNativeCompleteFlow (V(B))) (x : Space(r)) (t : ℝ)
    (hSmall : |x.2.2.val|≤r/4)
    (ha : x.1-1/2∈Ioo (-(3/4:ℝ)) (3/4))
    (hb : x.1+t-1/2∈Ioo (-(3/4:ℝ)) (3/4)) :
    (Φ.eval (x,t)).1=x.1+t := by
  let a := -(3/4:ℝ)-(x.1-1/2)
  let b := (3/4:ℝ)-(x.1-1/2)
  let l (u : ℝ) := x.1-1/2+u
  have h0 : (0:ℝ)∈Ioo a b := ⟨by dsimp [a]; linarith [ha.1],by dsimp [b]; linarith [ha.2]⟩
  have ht : t∈Ioo a b := ⟨by dsimp [a]; linarith [hb.1],by dsimp [b]; linarith [hb.2]⟩
  have hχ : ContMDiff IR (IR).tangent 1
      (fun y : ℝ=>(⟨y,actualMoserClockBump y⟩:TangentBundle IR ℝ)) := by
    intro y
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mpr actualMoserClockBump.contDiffAt
  have hL : IsMIntegralCurveOn (I:=IR) l actualMoserClockBump (Ioo a b) := by
    intro u hu
    have h1 : actualMoserClockBump (l u)=1 := by
      apply actualMoserClockBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
      change -(3/4:ℝ)≤x.1-1/2+u ∧ x.1-1/2+u≤3/4
      have hlu : a<u := hu.1
      have hru : u<b := hu.2
      dsimp [a] at hlu
      dsimp [b] at hru
      exact ⟨by linarith,by linarith⟩
    rw [h1]
    have hD : HasMFDerivAt IR IR l u (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_const (x.1-1/2) u).add (hasFDerivAt_id u) |>.congr_fderiv (by simp)).hasMFDerivAt
    exact (hD.congr_mfderiv (ContinuousLinearMap.ext (fun v=>by
      change v=v*1; exact (mul_one v).symm))).hasMFDerivWithinAt
  have hG := (actual_native_physical_moser_parameter_integral_curve B Φ x hSmall).isMIntegralCurveOn (Ioo a b)
  have hZ : (Φ.eval (x,0)).1-1/2=l 0 := by simp [Φ.zero,l]
  have h := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hχ hG hL hZ ht
  change (Φ.eval (x,t)).1-1/2=x.1-1/2+t at h
  linarith

theorem actual_native_physical_moser_flow_zero_reference [T2Space P]
    (B : Data) (Φ : ActualNativeCompleteFlow (V(B))) (p : P) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    Φ.eval (((0:ℝ),(p,bookNativeBandZero r B.positive)),s)=
      (s,p,bookNativeBandZero r B.positive) := by
  let q : Band(r) := (p,bookNativeBandZero r B.positive)
  let f (t : ℝ) : Space(r) := (t,q)
  let U := Ioo (-(1/4:ℝ)) (5/4)
  have hqv : q.2.val=0 := rfl
  have hF : ContMDiff IR IS ∞ f := by
    rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
    exact contMDiff_id.prodMk contMDiff_const
  have hC : IsMIntegralCurveOn (I:=IS) f (V(B)).atPoint U := by
    intro t ht
    have hWeight : actualMoserClockWeight t=1 := by
      apply actualMoserClockBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
      change -(3/4:ℝ)≤t-1/2 ∧ t-1/2≤3/4
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hMask : actualNativeMoserPhysicalBump B.positive q.2.val=1 :=
      actual_native_moser_physical_bump_one B.positive q.2.val (by rw [hqv,abs_zero]; linarith [B.positive])
    have hY : actualNativeMoserInverseField (Family(B)) B.primitive t q=0 :=
      actualNativeMoserInverseField_zero _ _ t q (B.primitiveFixedZero p)
    have hV : (V(B)).atPoint (f t)=(1,0) := by
      rw [actual_native_compact_physical_suspension_coefficients]
      change (actualNativeMoserPhysicalBump B.positive q.2.val*actualMoserClockWeight t,
        actualNativeMoserPhysicalBump B.positive q.2.val • (actualMoserClockWeight t •
          actualNativeMoserInverseField (Family(B)) B.primitive t q))=_
      rw [hMask,hWeight,hY,mul_one,smul_zero,smul_zero]
    rw [hV]
    have hD := (hF.mdifferentiableAt (by simp) (x:=t)).hasMFDerivAt
    have he : (show ℝ→L[ℝ]VS from mfderiv IR IS f t) = ContinuousLinearMap.inl ℝ ℝ VM := by
      rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
      exact mfderiv_prod_left
    have hEq : (ContinuousLinearMap.inl ℝ ℝ VM)=(1:ℝ→L[ℝ]ℝ).smulRight ((1:ℝ),(0:VM)) := by
      apply ContinuousLinearMap.ext
      intro v
      exact Prod.ext (by simp) (by simp)
    exact (hD.congr_mfderiv (he.trans hEq)).hasMFDerivWithinAt
  have h0 : (0:ℝ)∈U := by dsimp [U]; constructor <;> norm_num
  have ht : s∈U := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hG := (Φ.derivative (0,q)).isMIntegralCurveOn U
  exact actual_native_flow_eq_on_interval (V(B)) (fun t=>Φ.eval ((0,q),t))
    f (-(1/4:ℝ)) (5/4) 0 h0 hG hC (Φ.zero (0,q)) ht

/-- The genuine complete flow and its proved clocks and phase law in
the unchanged original narrow physical product. -/
structure ActualNativePhysicalMoserFlow (B : Data) where
  complete : ActualNativeCompleteFlow (V(B))
  smooth : ContMDiff (ModelWithCorners.prod IS IR) IS ∞ complete.eval
  physicalConstant : ∀ x : Space(r),∀ t : ℝ,(complete.eval (x,t)).2.2.val=x.2.2.val
  parameterTranslation : ∀ (x : Space(r)) (t : ℝ), |x.2.2.val|≤r/4 →
    x.1-1/2∈Ioo (-(3/4:ℝ)) (3/4) →
    x.1+t-1/2∈Ioo (-(3/4:ℝ)) (3/4) →
    (complete.eval (x,t)).1=x.1+t
  phaseEquivariant : ∀ (g : Circle) (x : Space(r)) (u : ℝ),
    complete.eval (actualNativePhysicalMoserPhase act r g x,u)=
      actualNativePhysicalMoserPhase act r g (complete.eval (x,u))
  referenceFixed : ∀ (p : P) (s : ℝ),s∈Icc (0:ℝ) 1 →
    complete.eval (((0:ℝ),(p,bookNativeBandZero r B.positive)),s)=
      (s,p,bookNativeBandZero r B.positive)

theorem exists_actual_native_physical_moser_flow [T2Space P] [CompactSpace P]
    (B : Data) : Nonempty (ActualNativePhysicalMoserFlow B) := by
  let V := V(B)
  letI : IsManifold IS ∞ (Space(r)) := by
    rw [modelWithCornersSelf_prod (E:=ℝ) (F:=VM)]
    exact IsManifold.prod (I:=IR) (I':=IJ) ℝ (Band(r))
  obtain ⟨Φ,hΦ⟩ := actual_native_smooth_compactly_supported_complete_flow V
    (actual_native_compact_physical_suspension_support B)
  exact ⟨⟨Φ,hΦ,actual_native_physical_moser_flow_constant_clock B Φ,
    actual_native_physical_moser_flow_parameter B Φ,
    actual_native_compact_physical_moser_flow_phase B Φ,
    actual_native_physical_moser_flow_zero_reference B Φ⟩⟩

#print axioms actual_native_physical_moser_flow_constant_clock
#print axioms actual_native_physical_moser_parameter_integral_curve
#print axioms actual_native_physical_moser_flow_parameter
#print axioms actual_native_physical_moser_flow_zero_reference
#print axioms exists_actual_native_physical_moser_flow
end CannasHarness.Smooth.Ch30ActualFullSignedBand
