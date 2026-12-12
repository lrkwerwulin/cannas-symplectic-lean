import CannasHarness.Chapter11HoferNativeReflectedCRSameSmoothedMapStrongTwo
import CannasHarness.Chapter11HoferNativeCRInteriorKernelResidualL2

/-! Quantitative defects of the same smoothed map, rather than
of independent mollifications of its first partials. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16200000
set_option synthInstance.maxHeartbeats 860000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def NativeHoferCRLocalSquareBound (B : Set P) (q : P→W) (b : ℝ) : Prop :=
  MemLp q 2 (Measure.restrict ν B) ∧ (∫ x in B,‖q x‖^2 ∂ν)≤b

theorem native_hofer_CR_local_square_bound_restrict_congr
    {S T : Set P} (hS : MeasurableSet S) (hST : S⊆T)
    (g d : P→W) (hEq : EqOn d g S) (c : ℝ)
    (hG : NativeHoferCRLocalSquareBound T g c) :
    NativeHoferCRLocalSquareBound S d c := by
  have hM : MemLp g 2 (Measure.restrict ν T) := hG.1
  have hm := Measure.restrict_mono_set ν hST
  have hAE : g=ᵐ[Measure.restrict ν S]d := by
    filter_upwards [ae_restrict_mem (μ:=ν) hS] with x hx
    exact (hEq hx).symm
  refine ⟨(memLp_congr_ae hAE).mp (hM.mono_measure hm),?_⟩
  calc
    _=∫ x in S,‖g x‖^2 ∂ν := setIntegral_congr_fun hS
      (fun _ hx=>congrArg (fun w : W=>‖w‖^2) (hEq hx))
    _≤∫ x in T,‖g x‖^2 ∂ν :=
      integral_mono_measure hm (ae_of_all _ (fun _=>sq_nonneg _))
        (MemLp.integrable_norm_pow (p:=2) hM (by decide))
    _≤_ := hG.2

def nativeHoferCRSameMapJetDefect
    (p : P) (ε : ℝ) (A : P→O) (f : P→W) (F : Fin 2→P→W)
    (η : P→ℝ) (i : Fin 2) (x : P) : W :=
  let u := nativeHoferCRLocalSmoothKernel p ε f η
  nativeHoferCRTestResidual A (nativeHoferCRWeakFirst u i) x-
    nativeHoferCRLocalSmoothKernel p ε (F i) η x

/-- The actual unforced base map and both genuinely inhomogeneous
first partials on the same fixed smaller ball. The coefficient is not
smoothed or changed. -/
structure NativeHoferCRSameMapDefectBounds
    (p : P) (ε δ : ℝ) (A : P→O) (f : P→W)
    (H : Fin 2→Fin 2→P→W) (F : Fin 2→P→W)
    (K : NNReal) (η : P→ℝ) (ρ : ℝ) : Prop where
  base_eq : EqOn (nativeHoferCRTestResidual A (nativeHoferCRLocalSmoothKernel p ε f η))
    (nativeHoferCRLocalKernelCommutator p ε A (nativeHoferCRWeakFirst f 0) η) (ball p δ)
  base_bound : NativeHoferCRLocalSquareBound (ball p δ)
    (nativeHoferCRTestResidual A (nativeHoferCRLocalSmoothKernel p ε f η))
    (((K:ℝ)*ρ)^2*(∫ y,‖η y‖ ∂ν)^2*(∫ y in ball p ε,‖nativeHoferCRWeakFirst f 0 y‖^2 ∂ν))
  jet_eq : ∀ i,EqOn (nativeHoferCRSameMapJetDefect p ε A f F η i)
    (nativeHoferCRLocalKernelCommutator p ε A (H i 0) η) (ball p δ)
  jet_bound : ∀ i,NativeHoferCRLocalSquareBound (ball p δ)
    (nativeHoferCRSameMapJetDefect p ε A f F η i)
    (((K:ℝ)*ρ)^2*(∫ y,‖η y‖ ∂ν)^2*(∫ y in ball p ε,‖H i 0 y‖^2 ∂ν))

private theorem native_hofer_CR_local_convolution_zero_data
    (p : P) (ε : ℝ) (η : P→ℝ) (x : P) :
    nativeHoferCRLocalSmoothKernel p ε (0:P→W) η x=0 := by
  rw [native_hofer_CR_kernel_eq_actual_restricted_integral]
  simp

theorem native_hofer_CR_actual_same_smoothed_map_defect_bounds
    (p : P) (ε δ : ℝ) (A : P→O) {K : NNReal} (hA : LipschitzOnWith K A (ball p ε))
    (f : P→W) (H : Fin 2→Fin 2→P→W) (F : Fin 2→P→W)
    (η : P→ℝ) (hη : ContDiff ℝ ∞ η) (ρ : ℝ) (hρ : 0≤ρ)
    (hηS : tsupport η⊆closedBall (0:P) ρ) (hBuffer : δ+ρ<ε) :
    let μ := Measure.restrict ν (ball p ε)
    let Q := nativeHoferCRWeakFirst f
    MemLp f 2 μ→(∀ i,MemLp (Q i) 2 μ)→(∀ i j,MemLp (H i j) 2 μ)→(∀ i,MemLp (F i) 2 μ)→
    (∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ f (Q i) φ (nativeHoferCRWeakAxis i))→
    (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j))→
    (∀ᵐ x ∂μ,Q 1 x-A x (Q 0 x)=(0:W))→
    (∀ i,∀ᵐ x ∂μ,H i 1 x-A x (H i 0 x)=F i x)→
    NativeHoferCRSameMapDefectBounds p ε δ A f H F K η ρ := by
  dsimp only
  intro hf hQ hH hF h1 h2 hB hJ
  let μ := Measure.restrict ν (ball p ε)
  let Q := nativeHoferCRWeakFirst f
  let u := nativeHoferCRLocalSmoothKernel p ε f η
  let D := nativeHoferCRTestResidual A u
  let R₀ := nativeHoferCRKernelResidualError p ε A f (0:P→W) η
  let R (i : Fin 2) := nativeHoferCRKernelResidualError p ε A (Q i) (F i) η
  let E (i : Fin 2) := nativeHoferCRSameMapJetDefect p ε A f F η i
  have hSub : ball p δ⊆ball p (ε-ρ) := ball_subset_ball (by linarith)
  have hMargin (x : P) (hx : x∈ball p δ) : dist x p+ρ<ε := by linarith [mem_ball.mp hx]
  have hη₁ : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hB0 : ∀ᵐ x ∂μ,Q 1 x-A x (Q 0 x)=(0:P→W) x := hB
  have hR₀ := native_hofer_CR_interior_same_coefficient_commutator_L2 p ε A hA f (Q 0) (Q 1) 0
    hf (hQ 0) (hQ 1) (by simp) (h1 0) (h1 1) hB0 η hη ρ hρ hηS
  have hR (i : Fin 2) := native_hofer_CR_interior_same_coefficient_commutator_L2 p ε A hA
    (Q i) (H i 0) (H i 1) (F i) (hQ i) (hH i 0) (hH i 1) (hF i)
    (h2 i 0) (h2 i 1) (hJ i) η hη ρ hρ hηS
  have hD0 : EqOn D R₀ (ball p δ) := by
    intro x _hx
    change D x=D x-nativeHoferCRLocalSmoothKernel p ε (0:P→W) η x
    rw [native_hofer_CR_local_convolution_zero_data,sub_zero]
  have hBases : EqOn D (nativeHoferCRLocalKernelCommutator p ε A (Q 0) η) (ball p δ) := by
    intro x hx
    exact (native_hofer_CR_interior_same_coefficient_kernel_residual p ε A hA f (Q 0) (Q 1)
      (0:P→W) hf (hQ 0) (hQ 1) (by simp) (h1 0) (h1 1) hB0 η hη₁ ρ hρ hηS x (hMargin x hx)).1.trans
      (by rw [native_hofer_CR_local_convolution_zero_data,zero_add])
  have hMatch := (native_hofer_CR_convolution_same_map_buffered_two_derivatives p ε δ f H η ρ
    hBuffer hη₁ hηS hf hQ h1 h2).1
  have hMatchD (i : Fin 2) (x : P) (hx : x∈ball p δ) :
      fderiv ℝ (nativeHoferCRWeakFirst u i) x=
        fderiv ℝ (nativeHoferCRLocalSmoothKernel p ε (Q i) η) x := by
    have hN : ∀ᶠ z in 𝓝 x,z∈ball p δ := isOpen_ball.mem_nhds hx
    have hh : nativeHoferCRWeakFirst u i=ᶠ[𝓝 x]nativeHoferCRLocalSmoothKernel p ε (Q i) η :=
      hN.mono fun _ hz=>hMatch i hz
    exact hh.fderiv_eq
  have hEq (i : Fin 2) : EqOn (E i) (R i) (ball p δ) := by
    intro x hx
    change fderiv ℝ (nativeHoferCRWeakFirst u i) x domainT-
      A x (fderiv ℝ (nativeHoferCRWeakFirst u i) x domainS)-
      nativeHoferCRLocalSmoothKernel p ε (F i) η x=R i x
    rw [hMatchD i x hx]
    rfl
  refine ⟨hBases,native_hofer_CR_local_square_bound_restrict_congr measurableSet_ball hSub R₀ D hD0 _
    ⟨hR₀.1,hR₀.2.1⟩,?_,fun i=>native_hofer_CR_local_square_bound_restrict_congr measurableSet_ball hSub
      (R i) (E i) (hEq i) _ ⟨(hR i).1,(hR i).2.1⟩⟩
  intro i x hx
  have hj := (native_hofer_CR_interior_same_coefficient_kernel_residual p ε A hA (Q i) (H i 0)
    (H i 1) (F i) (hQ i) (hH i 0) (hH i 1) (hF i) (h2 i 0) (h2 i 1)
    (hJ i) η hη₁ ρ hρ hηS x (hMargin x hx)).1
  change nativeHoferCRTestResidual A (nativeHoferCRLocalSmoothKernel p ε (Q i) η) x=
    nativeHoferCRLocalSmoothKernel p ε (F i) η x+nativeHoferCRLocalKernelCommutator p ε A (H i 0) η x at hj
  change E i x=_
  rw [hEq i hx]
  change nativeHoferCRTestResidual A (nativeHoferCRLocalSmoothKernel p ε (Q i) η) x-
    nativeHoferCRLocalSmoothKernel p ε (F i) η x=_
  rw [hj,add_sub_cancel_left]

#print axioms native_hofer_CR_actual_same_smoothed_map_defect_bounds
end CannasHarness.Smooth.Ch11HoferNativeBoundary
