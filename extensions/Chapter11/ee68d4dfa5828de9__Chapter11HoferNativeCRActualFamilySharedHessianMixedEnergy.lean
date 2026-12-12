import CannasHarness.Chapter11HoferNativeCRSharedMixedRepresentatives
import CannasHarness.Chapter11HoferNativeCRFixedReflectedCoefficientCaps

/-! Two cutoffs are fixed before ranging over the actual reflected
family. No uniform Hessian or third-derivative energy is assumed.
The already tested original Hessians and their true linearized
equations on the common outer ball are explicit inputs. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24600000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

structure NativeHoferCRCommonOriginalHessian
    (p : P) (R : ℝ) (C : W→O) (v : P→W) (H : Fin 2→Fin 2→P→W) : Prop where
  l2 : ∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p R))
  tests : ∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p R→
    NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p R))
      (nativeHoferCRSharedFirstJet v i) (H i j) φ (nativeHoferCRWeakAxis j)
  original_residual : ∀ i,∀ᵐ z ∂(Measure.restrict ν (ball p R)),
    H i 1 z-nativeHoferCRSharedReflectedCoefficient C v z (H i 0 z)=nativeHoferCRSharedOriginalForcing C v i z

def nativeHoferCRSharedActualHessianCap (R : ℝ) (M N m s t : NNReal) : ℝ :=
  nativeHoferCRSharedCutoffBudget m s t (5/4)
    ((2*(3*R/4))^2*((M:ℝ)*(N:ℝ)^2)^2) ((2*(3*R/4))^2*(N:ℝ)^2)

def nativeHoferCRSharedActualMixedCap (R : ℝ) (M N D₂ m₁ s₁ t₁ m₂ s₂ t₂ : NNReal) : ℝ :=
  4*nativeHoferCRSharedMixedDifferenceCap (R/2) (M*N) M N (D₂*N) m₂ s₂ t₂ (5/4)
    (nativeHoferCRSharedActualHessianCap R M N m₁ s₁ t₁)

structure NativeHoferCRActualFamilyEnergy {I : Type*}
    (p : P) (R : ℝ) (H : I→Fin 2→Fin 2→P→W) (EH EG : ℝ) : Prop where
  hessian : ∀ k i,nativeHoferCRSharedEnergy p (R/2) (H k i 0)+nativeHoferCRSharedEnergy p (R/2) (H k i 1)≤EH
  mixed : ∃ G : I→Fin 2→Fin 2→P→W,
    ∀ k,NativeHoferCRSharedMixedRepresentatives p (R/32) (H k) (G k) EG

theorem actual_native_hofer_CR_two_fixed_cutoffs_bound_original_family
    {I : Type*} (p : P) (R : ℝ) (hR : 0<R) (C : I→W→O) (v : I→P→W)
    (H : I→Fin 2→Fin 2→P→W) (M N D₂ : NNReal)
    (hCaps : ∀ k,NativeHoferCRFixedReflectedCoefficientCaps p R (C k) (v k) M N D₂)
    (hRaw : ∀ k,NativeHoferCRCommonOriginalHessian p R (C k) (v k) (H k))
    (χ₁ χ₂ : P→ℝ) (m₁ s₁ t₁ m₂ s₂ t₂ : NNReal)
    (hχ₁ : NativeHoferCRSharedCutoff p (R/2) (3*R/4) χ₁ m₁ s₁ t₁)
    (hχ₂ : NativeHoferCRSharedCutoff p (R/32) (R/16) χ₂ m₂ s₂ t₂) :
    NativeHoferCRActualFamilyEnergy p R H
      (nativeHoferCRSharedActualHessianCap R M N m₁ s₁ t₁)
      (nativeHoferCRSharedActualMixedCap R M N D₂ m₁ s₁ t₁ m₂ s₂ t₂) := by
  let ε := R/2
  let b := 3*R/4
  let a : NNReal := 5/4
  let A := fun k=>nativeHoferCRSharedReflectedCoefficient (C k) (v k)
  let q := fun k=>nativeHoferCRSharedFirstJet (v k)
  let F := fun k=>nativeHoferCRSharedOriginalForcing (C k) (v k)
  let B := fun k=>nativeHoferCRSharedBranchJacobian (C k) (v k)
  let EH := nativeHoferCRSharedActualHessianCap R M N m₁ s₁ t₁
  have hRow (k : I) (i : Fin 2) : NativeHoferCRSharedWeakRow p R (A k) (q k i) (H k i) (F k i) :=
    ⟨(hCaps k).jet_mem i,(hRaw k).l2 i,(hCaps k).source_mem i,(hRaw k).tests i,(hRaw k).original_residual i⟩
  have hb : b<R := by dsimp [b]; linarith
  have hb₀ : 0≤b := by dsimp [b]; positivity
  have hClose : closedBall p b⊆ball p R := closedBall_subset_ball hb
  have hSE : ball p ε⊆ball p R := ball_subset_ball (half_lt_self hR).le
  have ha (k : I) (z : P) (hz : z∈ball p R) : ‖A k z‖≤(a:ℝ) := by
    simpa only [a,NNReal.coe_div,NNReal.coe_ofNat] using (hCaps k).op_norm z hz
  have hHE (k : I) (i : Fin 2) :
      nativeHoferCRSharedEnergy p ε (H k i 0)+nativeHoferCRSharedEnergy p ε (H k i 1)≤EH := by
    have hA := (hCaps k).op_lip.continuousOn
    have hPlate := native_hofer_CR_fixed_window_cutoff_row_energy p R ε b hb (A k) (q k i) (H k i) (F k i)
      (hRow k i) (hA.mono hClose) (fun z hz=>(hCaps k).op_near z (hClose hz))
      χ₁ m₁ s₁ t₁ a hχ₁ (fun z hz=>ha k z (hClose hz))
    have hSub := Measure.restrict_mono_set ν (ball_subset_ball (x:=p) hb.le)
    have hN := native_hofer_CR_shared_energy_le_of_uniform_norm p b N hb₀ (q k i)
      ((hRow k i).value_mem.mono_measure hSub) (fun z hz=>((hCaps k).source_bounds z (ball_subset_ball hb.le hz)).2 i)
    have hF := native_hofer_CR_shared_energy_le_of_uniform_norm p b ((M:ℝ)*(N:ℝ)^2) hb₀ (F k i)
      ((hRow k i).force_mem.mono_measure hSub) (fun z hz=>(hCaps k).source_norm i z (ball_subset_ball hb.le hz))
    exact hPlate.trans (native_hofer_CR_shared_cutoff_budget_mono m₁ s₁ t₁ a hF hN)
  have hEH : 0≤EH := by dsimp [EH,nativeHoferCRSharedActualHessianCap,nativeHoferCRSharedCutoffBudget]; positivity
  have hAll (k : I) : ∃ G : Fin 2→Fin 2→P→W,NativeHoferCRSharedMixedRepresentatives p (R/32) (H k) G
      (nativeHoferCRSharedActualMixedCap R M N D₂ m₁ s₁ t₁ m₂ s₂ t₂) :=
    native_hofer_CR_shared_hessian_energy_supplies_mixed p ε (R/32) (R/16) (half_pos hR) (by dsimp [ε]; linarith)
      (A k) (B k) (q k) (F k) (H k) (M*N) M N (D₂*N)
      ((hCaps k).op_lip.mono hSE) (fun z hz=>(hCaps k).op_near z (hSE hz))
      (fun z hz=>(hCaps k).source_bounds z (hSE hz))
      (fun x hx y hy=> (hCaps k).same_branch_lip x (hSE hx) y (hSE hy))
      (fun i z hz=>(hCaps k).source_value i z (hSE hz))
      (fun i=>(hRow k i).nested (half_lt_self hR).le) χ₂ m₂ s₂ t₂ a hχ₂
      (fun z hz=>ha k z (hSE hz)) EH hEH (hHE k)
  choose G hG using hAll
  exact ⟨hHE,G,hG⟩

theorem actual_native_hofer_CR_common_target_caps_supply_family_energy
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
      NativeHoferCRActualFamilyEnergy p R H
        (nativeHoferCRSharedActualHessianCap R M N m₁ s₁ t₁)
        (nativeHoferCRSharedActualMixedCap R M N D₂ m₁ s₁ t₁ m₂ s₂ t₂) := by
  obtain ⟨χ₁,m₁,s₁,t₁,h₁⟩ := native_hofer_CR_shared_cutoff_exists p (R/2) (3*R/4) (half_pos hR) (by linarith)
  obtain ⟨χ₂,m₂,s₂,t₂,h₂⟩ := native_hofer_CR_shared_cutoff_exists p (R/32) (R/16) (by positivity) (by linarith)
  have hCap (k : I) : NativeHoferCRFixedReflectedCoefficientCaps p R (C k) (v k) M N D₂ :=
    actual_native_hofer_CR_common_reflected_coefficient_bounds (C k) (v k) hU (hC k) (hStd k) (hTrace k)
      (hf k) (hIm k) p hp₀ R hR hRU M N D₂ hSize (hGrad k) (hTarget k)
  exact ⟨χ₁,χ₂,m₁,s₁,t₁,m₂,s₂,t₂,h₁,h₂,
    actual_native_hofer_CR_two_fixed_cutoffs_bound_original_family p R hR C v H M N D₂ hCap hRaw
      χ₁ χ₂ m₁ s₁ t₁ m₂ s₂ t₂ h₁ h₂⟩

#print axioms actual_native_hofer_CR_two_fixed_cutoffs_bound_original_family
#print axioms actual_native_hofer_CR_common_target_caps_supply_family_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
