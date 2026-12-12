import CannasHarness.Chapter11HoferNativeCRActualFamilySharedHessianMixedEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25300000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedCRCommonWindowHessianMixedRaw

local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def trueFamilyHessianCap (R : ℝ) (M N m s t : NNReal) : ℝ :=
  32*((m:ℝ)^2*((2*(3*R/4))^2*((M:ℝ)*(N:ℝ)^2)^2)+
    ((t:ℝ)+(s:ℝ)*(5/4:ℝ))^2*((2*(3*R/4))^2*(N:ℝ)^2))

def trueFamilyMixedCap (R : ℝ) (M N D₂ m₁ s₁ t₁ m₂ s₂ t₂ : NNReal) : ℝ :=
  let E := trueFamilyHessianCap R M N m₁ s₁ t₁
  let J := 3*((((D₂:ℝ)*(N:ℝ))*(N:ℝ)^2)^2*(2*((R/2)/4))^2+((M:ℝ)*(N:ℝ))^2*(E+E))
  let F := 2*J+2*((M:ℝ)*(N:ℝ))^2*E
  4*(32*((m₂:ℝ)^2*F+((t₂:ℝ)+(s₂:ℝ)*(5/4:ℝ))^2*E))

theorem actual_family_has_explicit_two_cutoff_Hessian_and_mixed_energy
    {I : Type*} (p : P) (hp₀ : p.1=0) (R : ℝ) (hR : 0<R)
    (C : I→W→O) (v : I→P→W) (H : I→Fin 2→Fin 2→P→W)
    {U : Set P} (hU : IsOpen U) (hRU : ball p R⊆U) (r : ℝ)
    (hC : ∀ k,ContDiffOn ℝ ∞ (C k) (ball (0:W) r))
    (hStd : ∀ k y,y∈ball (0:W) r→y.2=0→C k y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ k z,z∈U→z.1=0→(v k z).2=0)
    (hf : ∀ k,ContDiffOn ℝ 1 (nativeHoferEvenOddExtension (v k)) U)
    (hIm : ∀ k,MapsTo (nativeHoferEvenOddExtension (v k)) U (ball (0:W) r))
    (M N D₂ : NNReal) (hSize : (M:ℝ)*(N:ℝ)*R≤(1/4:ℝ))
    (hGrad : ∀ k z,z∈ball p R→‖fderiv ℝ (nativeHoferEvenOddExtension (v k)) z‖≤(N:ℝ))
    (hTarget : ∀ k (b : Bool) y,y∈ball (0:W) r→
      ‖fderiv ℝ (nativeHoferCRTargetSide (C k) b) y‖≤(M:ℝ) ∧
      ∀ w : W,‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide (C k) b)) y w‖≤(D₂:ℝ)*‖w‖)
    (hRaw : ∀ k,NativeHoferCRCommonOriginalHessian p R (C k) (v k) (H k)) :
    ∃ (χ₁ χ₂ : P→ℝ) (m₁ s₁ t₁ m₂ s₂ t₂ : NNReal),
      NativeHoferCRSharedCutoff p (R/2) (3*R/4) χ₁ m₁ s₁ t₁ ∧
      NativeHoferCRSharedCutoff p (R/32) (R/16) χ₂ m₂ s₂ t₂ ∧
      (∀ k i,(∫ z in ball p (R/2),‖H k i 0 z‖^2 ∂ν)+(∫ z in ball p (R/2),‖H k i 1 z‖^2 ∂ν)≤
        trueFamilyHessianCap R M N m₁ s₁ t₁) ∧
      ∃ G : I→Fin 2→Fin 2→P→W,
        (∀ k i j,MemLp (G k i j) 2 (Measure.restrict ν (ball p (R/32))) ∧
          (∫ z in ball p (R/32),‖G k i j z‖^2 ∂ν)≤trueFamilyMixedCap R M N D₂ m₁ s₁ t₁ m₂ s₂ t₂) ∧
        (∀ k (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p (R/32)→
          (∫ z in ball p (R/32),φ z • G k i j z ∂ν)=
            -(∫ z in ball p (R/32),fderiv ℝ φ z (0,1) • H k i j z ∂ν)) ∧
        ∀ k (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p (R/32)→
          (∫ z in ball p (R/32),φ z • G k i 0 z ∂ν)=
            -(∫ z in ball p (R/32),fderiv ℝ φ z (1,0) • H k i 1 z ∂ν) := by
  obtain ⟨χ₁,χ₂,m₁,s₁,t₁,m₂,s₂,t₂,h₁,h₂,hE⟩ :=
    actual_native_hofer_CR_common_target_caps_supply_family_energy p hp₀ R hR C v H hU hRU r
      hC hStd hTrace hf hIm M N D₂ hSize hGrad hTarget hRaw
  have ha : ((5/4:NNReal):ℝ)=(5/4:ℝ) := by norm_num
  have hH : nativeHoferCRSharedActualHessianCap R M N m₁ s₁ t₁=trueFamilyHessianCap R M N m₁ s₁ t₁ := by
    simp only [nativeHoferCRSharedActualHessianCap,trueFamilyHessianCap,nativeHoferCRSharedCutoffBudget,ha]
  have hG : nativeHoferCRSharedActualMixedCap R M N D₂ m₁ s₁ t₁ m₂ s₂ t₂=
      trueFamilyMixedCap R M N D₂ m₁ s₁ t₁ m₂ s₂ t₂ := by
    simp only [nativeHoferCRSharedActualMixedCap,nativeHoferCRSharedMixedDifferenceCap,
      nativeHoferCRSharedShiftedSourceCap,nativeHoferCRSharedBranchDifferenceCap,nativeHoferCRSharedCutoffBudget,
      trueFamilyMixedCap,ha,hH,NNReal.coe_mul]
  obtain ⟨G,hRep⟩ := hE.mixed
  refine ⟨χ₁,χ₂,m₁,s₁,t₁,m₂,s₂,t₂,h₁,h₂,?_,G,?_,?_,?_⟩
  · intro k i
    simpa only [nativeHoferCRSharedEnergy,hH] using hE.hessian k i
  · intro k i j
    exact ⟨(hRep k).l2 i j,by simpa only [nativeHoferCRSharedEnergy,hG] using (hRep k).energy i j⟩
  · exact fun k i j φ hc hs=>((hRep k).tangent_tests i j φ hc hs).2.2
  · exact fun k i φ hc hs=>((hRep k).mixed_tests i φ hc hs).2.2

#print axioms actual_family_has_explicit_two_cutoff_Hessian_and_mixed_energy
end ActualHoferReflectedCRCommonWindowHessianMixedRaw
