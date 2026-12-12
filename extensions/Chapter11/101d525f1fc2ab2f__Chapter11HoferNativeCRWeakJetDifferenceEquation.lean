import CannasHarness.Chapter11HoferNativeCRRestrictedShiftTests

/-! Real difference quotients of one weak first-order CR system.
The coefficient-quotient term has a uniform bound; the literal
forcing difference is kept and is not assumed uniformly bounded. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21400000
set_option synthInstance.maxHeartbeats 1150000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRCoefficientDifference (A : P→O) (e : P) (h : ℝ) (z : P) : O :=
  h⁻¹ • (A (z+h • e)-A z)

def nativeHoferCRWeakDifferenceSource (A : P→O) (F Hs : P→W) (e : P) (h : ℝ) (z : P) : W :=
  nativeHoferCRVectorDifference F e h z+nativeHoferCRCoefficientDifference A e h z (Hs (z+h • e))

theorem native_hofer_CR_coefficient_difference_bound
    (A : P→O) {T : Set P} {K : NNReal} (hA : LipschitzOnWith K A T)
    (e : P) (h : ℝ) (hh : h≠0) (z : P) (hz : z∈T) (hza : z+h • e∈T) :
    ‖nativeHoferCRCoefficientDifference A e h z‖≤(K:ℝ)*‖e‖ := by
  have hB : ‖A (z+h • e)-A z‖≤(K:ℝ)*‖h • e‖ := by
    simpa only [dist_eq_norm,show z+h • e-z=h • e by abel] using hA.dist_le_mul (z+h • e) hza z hz
  unfold nativeHoferCRCoefficientDifference
  rw [norm_smul,norm_inv]
  calc
    _≤‖h‖⁻¹*((K:ℝ)*‖h • e‖) := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (norm_nonneg _))
    _=_ := by rw [norm_smul]; field_simp [norm_ne_zero_iff.mpr hh]

theorem native_hofer_CR_weak_vector_difference_tests
    {S T : Set P} (e w : P) (h : ℝ) (hST : S⊆T) (hST' : (fun z : P=>z+h • e) '' S⊆T)
    (q H : P→W) (hW : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆T→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν T) q H φ w)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hSupp : tsupport φ⊆S) :
    NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν S)
      (nativeHoferCRVectorDifference q e h) (nativeHoferCRVectorDifference H e h) φ w := by
  have hs := native_hofer_CR_translate_genuine_weak_test (h • e) hST' q H w hW φ hφ hSupp
  have h0 := native_hofer_CR_weak_test_nested_restriction ν hST q H φ w hSupp (hW φ hφ (hSupp.trans hST))
  exact native_hofer_CR_weak_vector_test_sub_scale _ _ _ _ _ φ w h⁻¹ hs h0

theorem native_hofer_CR_vector_difference_memLp_two
    {S T : Set P} (e : P) (h : ℝ) (hST : S⊆T) (hST' : (fun z : P=>z+h • e) '' S⊆T)
    (q : P→W) (hq : MemLp q 2 (Measure.restrict ν T)) :
    MemLp (nativeHoferCRVectorDifference q e h) 2 (Measure.restrict ν S) :=
  MemLp.const_smul (((native_hofer_CR_shift_actual_memLp_two_and_square_bound (h • e) hST' q hq).1).sub
    (hq.mono_measure (Measure.restrict_mono_set ν hST))) h⁻¹

structure NativeHoferCRWeakDifferenceEquation
    (p : P) (ε δ : ℝ) (A : P→O) (q Hs Ht F : P→W) (K : NNReal) (e : P) (h : ℝ) : Prop where
  quotient_mem : MemLp (nativeHoferCRVectorDifference q e h) 2 (Measure.restrict ν (ball p δ))
  s_mem : MemLp (nativeHoferCRVectorDifference Hs e h) 2 (Measure.restrict ν (ball p δ))
  t_mem : MemLp (nativeHoferCRVectorDifference Ht e h) 2 (Measure.restrict ν (ball p δ))
  source_mem : MemLp (nativeHoferCRWeakDifferenceSource A F Hs e h) 2 (Measure.restrict ν (ball p δ))
  source_square :
    (∫ z in ball p δ,‖nativeHoferCRWeakDifferenceSource A F Hs e h z‖^2 ∂ν)≤
      2*(∫ z in ball p δ,‖nativeHoferCRVectorDifference F e h z‖^2 ∂ν)+
      2*((K:ℝ)*‖e‖)^2*(∫ y in ball p ε,‖Hs y‖^2 ∂ν)
  equation_ae : ∀ᵐ z ∂(Measure.restrict ν (ball p δ)),
    nativeHoferCRVectorDifference Ht e h z-A z (nativeHoferCRVectorDifference Hs e h z)=
      nativeHoferCRWeakDifferenceSource A F Hs e h z
  tests : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p δ→
    NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p δ))
      (nativeHoferCRVectorDifference q e h) (nativeHoferCRVectorDifference Hs e h) φ domainS ∧
    NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p δ))
      (nativeHoferCRVectorDifference q e h) (nativeHoferCRVectorDifference Ht e h) φ domainT

theorem native_hofer_CR_weak_actual_difference_equation
    (p : P) (ε δ : ℝ) (A : P→O) {K : NNReal} (hA : LipschitzOnWith K A (ball p ε))
    (q Hs Ht F : P→W) (e : P) (h : ℝ) (hh : h≠0) (hBuffer : δ+‖h • e‖<ε) :
    let μ := Measure.restrict ν (ball p ε)
    MemLp q 2 μ→MemLp Hs 2 μ→MemLp Ht 2 μ→MemLp F 2 μ→
    (∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→NativeHoferCRWeakVectorTestIdentity μ q Hs φ domainS)→
    (∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→NativeHoferCRWeakVectorTestIdentity μ q Ht φ domainT)→
    (∀ᵐ z ∂μ,Ht z-A z (Hs z)=F z)→
    NativeHoferCRWeakDifferenceEquation p ε δ A q Hs Ht F K e h := by
  dsimp only
  intro hq hHs hHt hF hS hT hE
  let a : P := h • e
  let S := ball p δ
  let T := ball p ε
  let V := (fun z : P=>z+a) '' S
  let μ := Measure.restrict ν S
  let D := nativeHoferCRVectorDifference F e h
  let B := nativeHoferCRCoefficientDifference A e h
  let Wₛ := fun z=>Hs (z+a)
  let C := fun z=>B z (Wₛ z)
  let G := nativeHoferCRWeakDifferenceSource A F Hs e h
  let L := (K:ℝ)*‖e‖
  obtain ⟨hSub,hShift⟩ := native_hofer_CR_fixed_inner_ball_shift_subset p a ε δ hBuffer
  have hAz : ContinuousOn A T := hA.continuousOn
  have hBa : ContinuousOn B S :=
    continuousOn_const.smul ((hAz.comp (continuous_id.add continuous_const).continuousOn
      (fun z hz=>hShift ⟨z,hz,rfl⟩)).sub (hAz.mono hSub))
  have hB : ∀ᵐ z ∂μ,‖B z‖≤L := by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=δ))] with z hz
    exact native_hofer_CR_coefficient_difference_bound A hA e h hh z (hSub hz) (hShift ⟨z,hz,rfl⟩)
  obtain ⟨hWs,hWsSq⟩ := native_hofer_CR_shift_actual_memLp_two_and_square_bound a hShift Hs hHs
  have hDm : MemLp D 2 μ := native_hofer_CR_vector_difference_memLp_two e h hSub hShift F hF
  have hCm : MemLp C 2 μ :=
    native_hofer_CR_bounded_operator_memLp_two μ B Wₛ hWs
      (hBa.aestronglyMeasurable measurableSet_ball) L hB
  have hGm : MemLp G 2 μ := hDm.add hCm
  have hCi : Integrable (fun z=>‖C z‖^2) μ := MemLp.integrable_norm_pow (p:=2) hCm (by decide)
  have hDi : Integrable (fun z=>‖D z‖^2) μ := MemLp.integrable_norm_pow (p:=2) hDm (by decide)
  have hWi : Integrable (fun z=>‖Wₛ z‖^2) μ := MemLp.integrable_norm_pow (p:=2) hWs (by decide)
  have hCSq : (∫ z,‖C z‖^2 ∂μ)≤L^2*(∫ y in T,‖Hs y‖^2 ∂ν) := by
    calc
      _≤∫ z,L^2*‖Wₛ z‖^2 ∂μ := by
        apply integral_mono_ae hCi (hWi.const_mul _)
        filter_upwards [hB] with z hz
        have hc : ‖C z‖≤L*‖Wₛ z‖ := ((B z).le_opNorm (Wₛ z)).trans
          (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
        exact (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq (mul_pow _ _ _)
      _≤_ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hWsSq (sq_nonneg _)
  have hGSq : (∫ z,‖G z‖^2 ∂μ)≤2*(∫ z,‖D z‖^2 ∂μ)+2*L^2*(∫ y in T,‖Hs y‖^2 ∂ν) := by
    calc
      _≤∫ z,(2:ℝ)*‖D z‖^2+2*‖C z‖^2 ∂μ := by
        apply integral_mono (MemLp.integrable_norm_pow (p:=2) hGm (by decide))
          ((hDi.const_mul 2).add (hCi.const_mul 2))
        intro z
        have hN := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (D z) (C z)) 2
        change ‖D z+C z‖^2≤2*‖D z‖^2+2*‖C z‖^2
        nlinarith [sq_nonneg (‖D z‖-‖C z‖)]
      _≤_ := by rw [integral_add (hDi.const_mul 2) (hCi.const_mul 2),integral_const_mul,integral_const_mul]; linarith
  have hP := native_hofer_CR_product_translation_restrict S a
  have hE₀ : ∀ᵐ z ∂μ,Ht z-A z (Hs z)=F z := hE.filter_mono
    (ae_mono (Measure.restrict_mono_set ν hSub))
  have hE₁ : ∀ᵐ z ∂μ,Ht (z+a)-A (z+a) (Hs (z+a))=F (z+a) := by
    have he : ∀ᵐ y ∂(Measure.restrict ν V),Ht y-A y (Hs y)=F y := hE.filter_mono
      (ae_mono (Measure.restrict_mono_set ν hShift))
    exact hP.quasiMeasurePreserving.tendsto_ae.eventually he
  refine ⟨native_hofer_CR_vector_difference_memLp_two e h hSub hShift q hq,
    native_hofer_CR_vector_difference_memLp_two e h hSub hShift Hs hHs,
    native_hofer_CR_vector_difference_memLp_two e h hSub hShift Ht hHt,hGm,hGSq,?_,
    fun φ hc hs=>⟨native_hofer_CR_weak_vector_difference_tests e domainS h hSub hShift q Hs hS φ hc hs,
      native_hofer_CR_weak_vector_difference_tests e domainT h hSub hShift q Ht hT φ hc hs⟩⟩
  filter_upwards [hE₀,hE₁] with z hx hy
  change h⁻¹ • (Ht (z+a)-Ht z)-A z (h⁻¹ • (Hs (z+a)-Hs z))=
    h⁻¹ • (F (z+a)-F z)+(h⁻¹ • (A (z+a)-A z)) (Hs (z+a))
  rw [sub_eq_iff_eq_add.mp hx,sub_eq_iff_eq_add.mp hy]
  simp only [map_smul,map_sub,smul_apply,sub_apply,smul_sub,smul_add]
  abel

#print axioms native_hofer_CR_coefficient_difference_bound
#print axioms native_hofer_CR_weak_actual_difference_equation
end CannasHarness.Smooth.Ch11HoferNativeBoundary
