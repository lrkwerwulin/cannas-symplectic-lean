import CannasHarness.Chapter11HoferNativeReflectedCRSameMapQuantitativeDefects
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17800000
set_option synthInstance.maxHeartbeats 970000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferSameReflectedMapDefectEllipticRaw
local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "O" => W→L[ℝ]W
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def axis : Fin 2→P := ![(1,0),(0,1)]

theorem actual_reflected_smoothed_map_and_both_jets_unit_defect_energy
    (M : NativeHoferCRMollifierSequence)
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z (0,1)=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z (1,0)))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
    let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v (axis i) z
      (fderiv ℝ f z (1,0))
    ∃ ε>0,ball p ε⊆U ∧ ∃ (H : Fin 2→Fin 2→P→W) (K : NNReal) (u : ℕ→P→W),
      (∀ n x,u n x=∫ y in ball p ε,M.kernel n (x-y) • f y ∂μ) ∧
      (∀ n,ContDiff ℝ ∞ (u n)) ∧
      ∀ᶠ n in atTop,
        let Ω := ball p (ε/2)
        let T := fun z=>fderiv ℝ (u n) z (0,1)-A z (fderiv ℝ (u n) z (1,0))
        let J := fun (i : Fin 2) z=>fderiv ℝ (u n) z (axis i)
        let S := fun (i : Fin 2) z=>∫ y in ball p ε,M.kernel n (z-y) • F i y ∂μ
        let R := fun (i : Fin 2) z=>fderiv ℝ (J i) z (0,1)-
          A z (fderiv ℝ (J i) z (1,0))-S i z
        (MemLp T 2 (Measure.restrict μ Ω) ∧
          (∫ z in Ω,‖T z‖^2 ∂μ)≤((K:ℝ)*M.radius n)^2*(∫ y in ball p ε,‖fderiv ℝ f y (1,0)‖^2 ∂μ)) ∧
        (∀ i,MemLp (R i) 2 (Measure.restrict μ Ω) ∧
          (∫ z in Ω,‖R i z‖^2 ∂μ)≤((K:ℝ)*M.radius n)^2*(∫ y in ball p ε,‖H i 0 y‖^2 ∂μ)) ∧
        ∀ (a b c d : ℝ),nativeHoferCRClosedRectangle a b c d⊆Ω→
          ∀ (χ : P→ℝ),ContDiff ℝ 1 χ→tsupport χ⊆Ioo a b×ˢIoo c d→
            ∀ i,NativeHoferCRInhomogeneousCutoffBound A (J i)
              (fun z=>S i z+(∫ y in ball p ε,M.kernel n (z-y) • (A y-A z) (H i 0 y) ∂μ))
              χ a b c d := by
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
  let F := fun (i : Fin 2) z=>nativeHoferReflectedCoefficientWeakPartial C v (axis i) z
      (fderiv ℝ f z (1,0))
  obtain ⟨ε,hε,hUε,H,K,h⟩ := actual_native_hofer_reflected_same_map_quantitative_CR_defects M
    C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  let u := fun n=>nativeHoferCRLocalSmoothKernel p ε f (M.kernel n)
  refine ⟨ε,hε,hUε,H,K,u,fun n x=>native_hofer_CR_kernel_eq_actual_restricted_integral p ε f _ x,
    h.approximation.smooth,?_⟩
  filter_upwards [h.tail] with n hn
  have hMass : (∫ y,‖M.kernel n y‖ ∂μ)=1 := by
    simp_rw [Real.norm_of_nonneg (M.nonneg n _)]
    exact M.unit_integral n
  have hBase := hn.1.base_bound
  refine ⟨⟨hBase.1,?_⟩,fun i=>?_,?_⟩
  · have hs := hBase.2
    rw [hMass,one_pow,mul_one] at hs
    exact hs
  · let R := nativeHoferCRSameMapJetDefect p ε A f F (M.kernel n) i
    have hR := hn.1.jet_bound i
    have hS : (fun z=>∫ y in ball p ε,M.kernel n (z-y) • F i y ∂μ)=
        nativeHoferCRLocalSmoothKernel p ε (F i) (M.kernel n) :=
      funext (fun x=>(native_hofer_CR_kernel_eq_actual_restricted_integral p ε (F i) _ x).symm)
    have hrs := hR.2
    rw [hMass,one_pow,mul_one] at hrs
    change MemLp (fun z=>fderiv ℝ (fun w=>fderiv ℝ (u n) w (axis i)) z (0,1)-
      A z (fderiv ℝ (fun w=>fderiv ℝ (u n) w (axis i)) z (1,0))-
      (fun x=>∫ y in ball p ε,M.kernel n (x-y) • F i y ∂μ) z) 2
        (Measure.restrict μ (ball p (ε/2))) ∧
        (∫ z in ball p (ε/2),‖fderiv ℝ (fun w=>fderiv ℝ (u n) w (axis i)) z (0,1)-
          A z (fderiv ℝ (fun w=>fderiv ℝ (u n) w (axis i)) z (1,0))-
          (fun x=>∫ y in ball p ε,M.kernel n (x-y) • F i y ∂μ) z‖^2 ∂μ)≤_
    rw [hS]
    exact ⟨hR.1,hrs⟩
  · intro a b c d hRect χ hχ hχS i
    have hS : (fun z=>∫ y in ball p ε,M.kernel n (z-y) • F i y ∂μ)=
        nativeHoferCRLocalSmoothKernel p ε (F i) (M.kernel n) :=
      funext (fun x=>(native_hofer_CR_kernel_eq_actual_restricted_integral p ε (F i) _ x).symm)
    change NativeHoferCRInhomogeneousCutoffBound A (nativeHoferCRWeakFirst (u n) i)
      (fun z=>(fun x=>∫ y in ball p ε,M.kernel n (x-y) • F i y ∂μ) z+
        nativeHoferCRLocalKernelCommutator p ε A (H i 0) (M.kernel n) z) χ a b c d
    rw [hS]
    exact (hn.2 a b c d hRect χ hχ hχS).2 i

#print axioms actual_reflected_smoothed_map_and_both_jets_unit_defect_energy
end ActualHoferSameReflectedMapDefectEllipticRaw
