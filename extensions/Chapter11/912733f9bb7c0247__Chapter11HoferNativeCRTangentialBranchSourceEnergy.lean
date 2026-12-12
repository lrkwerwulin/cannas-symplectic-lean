import CannasHarness.Chapter11HoferNativeCRTargetBranchC2Bounds

/-! Exact product rule for a same-side finite shift of the
inhomogeneity, and its quantitative square-integral estimate.
No transverse continuity of the target branch Jacobian is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 980000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "D" => W→L[ℝ]O
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_seam_coordinate_tangent_shift (x : P) (h : ℝ) :
    (x+h • domainT).1=x.1 := by
  change x.1+h*0=x.1
  simp

theorem native_hofer_CR_exact_bilinear_branch_difference (c : ℝ)
    (B₀ B₁ : D) (q₀ q₁ u₀ u₁ : W) :
    c • (B₁ q₁ u₁-B₀ q₀ u₀) =
      (c • (B₁-B₀)) q₁ u₁+(B₀ (c • (q₁-q₀))) u₁+(B₀ q₀) (c • (u₁-u₀)) := by
  simp only [smul_apply,sub_apply,map_smul,map_sub,smul_sub]
  abel

private theorem native_hofer_CR_branch_op_double_bound (B : D) (q u : W) :
    ‖B q u‖≤‖B‖*‖q‖*‖u‖ :=
  ((B q).le_opNorm u).trans (mul_le_mul_of_nonneg_right (B.le_opNorm q) (norm_nonneg u))

theorem native_hofer_CR_same_branch_force_difference_pointwise
    (B : P→D) (q u F : P→W) (T : Set P) (M N L : NNReal)
    (hF : ∀ z∈T,F z=B z (q z) (u z))
    (hB : ∀ z∈T,‖B z‖≤(M:ℝ) ∧ ‖q z‖≤(N:ℝ) ∧ ‖u z‖≤(N:ℝ))
    (hLip : ∀ x∈T,∀ y∈T,(x.1≤0 ↔ y.1≤0)→‖B y-B x‖≤(L:ℝ)*‖y-x‖)
    (h : ℝ) (hh : h≠0) (x : P) (hx : x∈T) (hy : x+h • domainT∈T) :
    ‖nativeHoferCRVectorDifference F domainT h x‖≤(L:ℝ)*(N:ℝ)^2+
      ((M:ℝ)*(N:ℝ))*‖nativeHoferCRVectorDifference q domainT h x‖+
      ((M:ℝ)*(N:ℝ))*‖nativeHoferCRVectorDifference u domainT h x‖ := by
  let y := x+h • domainT
  let V := h⁻¹ • (B y-B x)
  let dq := nativeHoferCRVectorDifference q domainT h x
  let du := nativeHoferCRVectorDifference u domainT h x
  have hy' : y.1=x.1 := native_hofer_CR_seam_coordinate_tangent_shift x h
  have hdist : ‖y-x‖=‖h‖ := by
    rw [show y-x=h • domainT by dsimp [y]; abel,norm_smul,native_hofer_CR_domain_basis_norm_one.2,mul_one]
  have hInv : ‖h⁻¹‖*‖h‖=1 := by rw [←norm_mul,inv_mul_cancel₀ hh,norm_one]
  have hV : ‖V‖≤(L:ℝ) := by
    have hl := hLip x hx y hy (by rw [hy'])
    calc
      _≤‖h⁻¹‖*‖B y-B x‖ := ContinuousLinearMap.opNorm_smul_le (h⁻¹ : ℝ) (B y-B x)
      _≤‖h⁻¹‖*((L:ℝ)*‖y-x‖) := mul_le_mul_of_nonneg_left hl (norm_nonneg _)
      _=(L:ℝ) := by rw [hdist,mul_left_comm,hInv,mul_one]
  have h1 : ‖V (q y) (u y)‖≤(L:ℝ)*(N:ℝ)^2 := by
    calc
      _≤‖V‖*‖q y‖*‖u y‖ := native_hofer_CR_branch_op_double_bound _ _ _
      _≤(L:ℝ)*(N:ℝ)*(N:ℝ) :=
        mul_le_mul (mul_le_mul hV (hB y hy).2.1 (norm_nonneg _) L.2)
          (hB y hy).2.2 (norm_nonneg _) (mul_nonneg L.2 N.2)
      _=_ := by ring
  have h2 : ‖B x dq (u y)‖≤((M:ℝ)*(N:ℝ))*‖dq‖ := by
    calc
      _≤‖B x‖*‖dq‖*‖u y‖ := native_hofer_CR_branch_op_double_bound _ _ _
      _≤(M:ℝ)*‖dq‖*(N:ℝ) := by
        gcongr
        · exact (hB x hx).1
        · exact (hB y hy).2.2
      _=_ := by ring
  have h3 : ‖B x (q x) du‖≤((M:ℝ)*(N:ℝ))*‖du‖ := by
    calc
      _≤‖B x‖*‖q x‖*‖du‖ := native_hofer_CR_branch_op_double_bound _ _ _
      _≤_ := by
        gcongr
        · exact (hB x hx).1
        · exact (hB x hx).2.1
  have he : nativeHoferCRVectorDifference F domainT h x=
      V (q y) (u y)+B x dq (u y)+B x (q x) du := by
    change h⁻¹ • (F y-F x)=_
    rw [hF y hy,hF x hx]
    exact native_hofer_CR_exact_bilinear_branch_difference h⁻¹ _ _ _ _ _ _
  rw [he]
  calc
    _≤‖V (q y) (u y)+B x dq (u y)‖+‖B x (q x) du‖ := norm_add_le _ _
    _≤(‖V (q y) (u y)‖+‖B x dq (u y)‖)+‖B x (q x) du‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _≤_ := add_le_add (add_le_add h1 h2) h3

theorem native_hofer_CR_actual_tangential_force_square_estimate
    (B : P→D) (q u F : P→W) (p : P) (δ ε : ℝ) (M N L : NNReal)
    (hF : ∀ z∈ball p ε,F z=B z (q z) (u z))
    (hB : ∀ z∈ball p ε,‖B z‖≤(M:ℝ) ∧ ‖q z‖≤(N:ℝ) ∧ ‖u z‖≤(N:ℝ))
    (hLip : ∀ x∈ball p ε,∀ y∈ball p ε,(x.1≤0 ↔ y.1≤0)→‖B y-B x‖≤(L:ℝ)*‖y-x‖)
    (h : ℝ) (hh : h≠0) (hbuf : δ+‖h • domainT‖<ε)
    (hFM : MemLp F 2 (Measure.restrict ν (ball p ε)))
    (hq : MemLp (nativeHoferCRVectorDifference q domainT h) 2 (Measure.restrict ν (ball p δ)))
    (hu : MemLp (nativeHoferCRVectorDifference u domainT h) 2 (Measure.restrict ν (ball p δ))) :
    (∫ z in ball p δ,‖nativeHoferCRVectorDifference F domainT h z‖^2 ∂ν)≤
      3*(((L:ℝ)*(N:ℝ)^2)^2*Measure.real ν (ball p δ)+
        ((M:ℝ)*(N:ℝ))^2*((∫ z in ball p δ,‖nativeHoferCRVectorDifference q domainT h z‖^2 ∂ν)+
          ∫ z in ball p δ,‖nativeHoferCRVectorDifference u domainT h z‖^2 ∂ν)) := by
  let S := ball p δ
  let T := ball p ε
  let μ := Measure.restrict ν S
  let c : ℝ := (L:ℝ)*(N:ℝ)^2
  let d : ℝ := (M:ℝ)*(N:ℝ)
  let V := nativeHoferCRVectorDifference F domainT h
  let Q := nativeHoferCRVectorDifference q domainT h
  let J := nativeHoferCRVectorDifference u domainT h
  obtain ⟨hST,hST'⟩ := native_hofer_CR_fixed_inner_ball_shift_subset p (h • domainT) ε δ hbuf
  have hV : MemLp V 2 μ := native_hofer_CR_vector_difference_memLp_two domainT h hST hST' F hFM
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top (μ:=ν) (x:=p) (r:=δ)).ne
  have iC : Integrable (fun _ : P=>c^2) μ := integrable_const _
  have iQ : Integrable (fun z=>d^2*‖Q z‖^2) μ :=
    (MemLp.integrable_norm_pow (p:=2) hq (by decide)).const_mul _
  have iJ : Integrable (fun z=>d^2*‖J z‖^2) μ :=
    (MemLp.integrable_norm_pow (p:=2) hu (by decide)).const_mul _
  change (∫ z,‖V z‖^2 ∂μ)≤3*(c^2*Measure.real ν S+d^2*((∫ z,‖Q z‖^2 ∂μ)+∫ z,‖J z‖^2 ∂μ))
  calc
    _≤∫ z,(3:ℝ)*(c^2+d^2*‖Q z‖^2+d^2*‖J z‖^2) ∂μ := by
      apply integral_mono_ae (MemLp.integrable_norm_pow (p:=2) hV (by decide))
        (((iC.add iQ).add iJ).const_mul 3)
      filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=δ))] with x hx
      have hh₁ := native_hofer_CR_same_branch_force_difference_pointwise B q u F T M N L hF hB hLip h hh x
        (hST hx) (hST' ⟨x,hx,rfl⟩)
      change ‖V x‖≤c+d*‖Q x‖+d*‖J x‖ at hh₁
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hh₁ 2
      change ‖V x‖^2≤(3:ℝ)*(c^2+d^2*‖Q x‖^2+d^2*‖J x‖^2)
      nlinarith [sq_nonneg (c-d*‖Q x‖),sq_nonneg (c-d*‖J x‖),sq_nonneg (d*‖Q x‖-d*‖J x‖)]
    _=_ := by
      have hCC : (∫ _z, c^2 ∂μ)=Measure.real ν S*c^2 := by
        simp [μ,measureReal_def]
      have iCQ : Integrable (fun z=>c^2+d^2*‖Q z‖^2) μ := iC.add iQ
      rw [integral_const_mul,integral_add iCQ iJ,integral_add iC iQ,hCC,integral_const_mul,integral_const_mul]
      ring

#print axioms native_hofer_CR_exact_bilinear_branch_difference
#print axioms native_hofer_CR_same_branch_force_difference_pointwise
#print axioms native_hofer_CR_actual_tangential_force_square_estimate
end CannasHarness.Smooth.Ch11HoferNativeBoundary
