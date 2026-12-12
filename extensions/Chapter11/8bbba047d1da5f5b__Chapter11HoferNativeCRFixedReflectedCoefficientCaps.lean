import CannasHarness.Chapter11HoferNativeCRCommonCutoffBudget
import CannasHarness.Chapter11HoferNativeCRActualOneSidedSourceGeometry

/-! Common target derivative and first-jet bounds give true quantitative
bounds for the identical reflected coefficient, its two branch
Jacobians, and the original forcing on the fixed source window. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1500000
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

def nativeHoferCRSharedReflectedCoefficient (C : W→O) (v : P→W) : P→O :=
  nativeHoferVariableCoefficientExtension (fun z=>C (v z))

def nativeHoferCRSharedFirstJet (v : P→W) : Fin 2→P→W :=
  nativeHoferCRWeakFirst (nativeHoferEvenOddExtension v)

def nativeHoferCRSharedBranchJacobian (C : W→O) (v : P→W) : P→D :=
  nativeHoferCRTargetBranchJacobian C (nativeHoferEvenOddExtension v)

def nativeHoferCRSharedOriginalForcing (C : W→O) (v : P→W) (i : Fin 2) (z : P) : W :=
  nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis i) z (nativeHoferCRSharedFirstJet v 0 z)

theorem native_hofer_CR_paste_true_fixed_ball_lipschitz
    (p : P) (R : ℝ) (A X Y : P→O) (K : NNReal)
    (hX : LipschitzOnWith K X (ball p R)) (hY : LipschitzOnWith K Y (ball p R))
    (hL : ∀ z∈ball p R,z.1≤0→A z=X z) (hR : ∀ z∈ball p R,0≤z.1→A z=Y z) :
    LipschitzOnWith K A (ball p R) := by
  have hLL (x : P) (hx : x∈ball p R) (y : P) (hy : y∈ball p R) (hxl : x.1≤0) (hyl : y.1≤0) :
      ‖A x-A y‖≤(K:ℝ)*‖x-y‖ := by
    rw [hL x hx hxl,hL y hy hyl]
    simpa only [dist_eq_norm] using hX.dist_le_mul x hx y hy
  have hRR (x : P) (hx : x∈ball p R) (y : P) (hy : y∈ball p R) (hxr : 0≤x.1) (hyr : 0≤y.1) :
      ‖A x-A y‖≤(K:ℝ)*‖x-y‖ := by
    rw [hR x hx hxr,hR y hy hyr]
    simpa only [dist_eq_norm] using hY.dist_le_mul x hx y hy
  have hLR (x : P) (hx : x∈ball p R) (y : P) (hy : y∈ball p R) (hxl : x.1≤0) (hyr : 0<y.1) :
      ‖A x-A y‖≤(K:ℝ)*‖x-y‖ := by
    obtain ⟨w,hw,hwa,hSum⟩ := native_hofer_ball_axis_segment_split hx hy hxl hyr
    calc
      _=‖(A x-A w)+(A w-A y)‖ := by rw [sub_add_sub_cancel]
      _≤‖A x-A w‖+‖A w-A y‖ := norm_add_le _ _
      _≤(K:ℝ)*‖x-w‖+(K:ℝ)*‖w-y‖ :=
        add_le_add (hLL x hx w hw hxl hwa.le) (hRR w hw y hy hwa.ge hyr.le)
      _=_ := by rw [←mul_add,hSum]
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  by_cases hxl : x.1≤0 <;> by_cases hyl : y.1≤0
  · exact hLL x hx y hy hxl hyl
  · exact hLR x hx y hy hxl (lt_of_not_ge hyl)
  · rw [norm_sub_rev (A x) (A y),norm_sub_rev x y]
    exact hLR y hy x hx hyl (lt_of_not_ge hxl)
  · exact hRR x hx y hy (lt_of_not_ge hxl).le (lt_of_not_ge hyl).le

structure NativeHoferCRFixedReflectedCoefficientCaps (p : P) (R : ℝ)
    (C : W→O) (v : P→W) (M N D₂ : NNReal) : Prop where
  op_lip : LipschitzOnWith (M*N) (nativeHoferCRSharedReflectedCoefficient C v) (ball p R)
  op_near : ∀ z∈ball p R,‖nativeHoferCRSharedReflectedCoefficient C v z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ)
  op_norm : ∀ z∈ball p R,‖nativeHoferCRSharedReflectedCoefficient C v z‖≤(5/4:ℝ)
  source_bounds : ∀ z∈ball p R,‖nativeHoferCRSharedBranchJacobian C v z‖≤(M:ℝ) ∧
    ∀ i,‖nativeHoferCRSharedFirstJet v i z‖≤(N:ℝ)
  same_branch_lip : ∀ x∈ball p R,∀ y∈ball p R,(x.1≤0↔y.1≤0)→
    ‖nativeHoferCRSharedBranchJacobian C v y-nativeHoferCRSharedBranchJacobian C v x‖≤((D₂*N:NNReal):ℝ)*‖y-x‖
  source_value : ∀ i z,z∈ball p R→nativeHoferCRSharedOriginalForcing C v i z=
    nativeHoferCRSharedBranchJacobian C v z (nativeHoferCRSharedFirstJet v i z) (nativeHoferCRSharedFirstJet v 0 z)
  source_norm : ∀ i z,z∈ball p R→‖nativeHoferCRSharedOriginalForcing C v i z‖≤(M:ℝ)*(N:ℝ)^2
  jet_mem : ∀ i,MemLp (nativeHoferCRSharedFirstJet v i) 2 (Measure.restrict ν (ball p R))
  source_mem : ∀ i,MemLp (nativeHoferCRSharedOriginalForcing C v i) 2 (Measure.restrict ν (ball p R))

private theorem native_hofer_CR_convex_lipschitz_of_bound_evaluation
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : E→Y) {S : Set E} (hS : Convex ℝ S) (L : NNReal)
    (hDiff : ∀ x∈S,DifferentiableAt ℝ g x)
    (hBound : ∀ x∈S,∀ v : E,‖fderiv ℝ g x v‖≤(L:ℝ)*‖v‖) :
    LipschitzOnWith L g S :=
  hS.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ) hDiff
    (fun x hx=>ContinuousLinearMap.opNorm_le_bound _ L.2 (hBound x hx))

theorem actual_native_hofer_CR_common_reflected_coefficient_bounds
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hf : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (p : P) (hp₀ : p.1=0) (R : ℝ) (hR : 0<R) (hRU : ball p R⊆U) (M N D₂ : NNReal)
    (hSize : (M:ℝ)*(N:ℝ)*R≤(1/4:ℝ))
    (hGrad : ∀ z∈ball p R,‖fderiv ℝ (nativeHoferEvenOddExtension v) z‖≤(N:ℝ))
    (hTarget : ∀ (b : Bool) y,y∈ball (0:W) r→
      ‖fderiv ℝ (nativeHoferCRTargetSide C b) y‖≤(M:ℝ) ∧
      ∀ w : W,‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide C b)) y w‖≤(D₂:ℝ)*‖w‖) :
    NativeHoferCRFixedReflectedCoefficientCaps p R C v M N D₂ := by
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferCRSharedReflectedCoefficient C v
  let q := nativeHoferCRSharedFirstJet v
  let B := nativeHoferCRSharedBranchJacobian C v
  let F := nativeHoferCRSharedOriginalForcing C v
  let T := ball (0:W) r
  let S := ball p R
  let Cb := nativeHoferCRTargetSide C
  let A' := fun (b : Bool) z=>Cb b (f z)
  let J' := fun (b : Bool) z=>fderiv ℝ (Cb b) (f z)
  have hC₂ : ContDiffOn ℝ 2 C T := hC.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  have hC₂' (b : Bool) : ContDiffOn ℝ 2 (Cb b) T := native_hofer_CR_target_side_C2 C r b hC₂
  have hC₁ (b : Bool) : ContDiffOn ℝ 1 (Cb b) T := (hC₂' b).of_le (by norm_num)
  have hJ₁ (b : Bool) : ContDiffOn ℝ 1 (fderiv ℝ (Cb b)) T :=
    (hC₂' b).fderiv_of_isOpen isOpen_ball (by norm_num)
  have hMap : MapsTo f S T := hIm.mono_left hRU
  have hf' (z : P) (hz : z∈S) : DifferentiableAt ℝ f z :=
    ((hf z (hRU hz)).contDiffAt (hU.mem_nhds (hRU hz))).differentiableAt one_ne_zero
  have hCf (b : Bool) (y : W) (hy : y∈T) : DifferentiableAt ℝ (Cb b) y :=
    ((hC₁ b y hy).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt one_ne_zero
  have hJf (b : Bool) (y : W) (hy : y∈T) : DifferentiableAt ℝ (fderiv ℝ (Cb b)) y :=
    ((hJ₁ b y hy).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt one_ne_zero
  have hFL : LipschitzOnWith N f S :=
    (convex_ball p R).lipschitzOnWith_of_nnnorm_fderiv_le hf' hGrad
  have hCL (b : Bool) : LipschitzOnWith M (Cb b) T :=
    (convex_ball 0 r).lipschitzOnWith_of_nnnorm_fderiv_le (hCf b) (fun y hy=>(hTarget b y hy).1)
  have hJL (b : Bool) : LipschitzOnWith D₂ (fderiv ℝ (Cb b)) T :=
    native_hofer_CR_convex_lipschitz_of_bound_evaluation (fderiv ℝ (Cb b)) (convex_ball 0 r) D₂
      (hJf b) (fun y hy=>(hTarget b y hy).2)
  have hAL' (b : Bool) : LipschitzOnWith (M*N) (A' b) S := (hCL b).comp hFL hMap
  have hJL' (b : Bool) : LipschitzOnWith (D₂*N) (J' b) S := (hJL b).comp hFL hMap
  have hg := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hf hIm
  have hEL (z : P) (hz : z∈S) (hn : z.1≤0) : A z=A' false z := hg.eqLeft ⟨hRU hz,hn⟩
  have hER (z : P) (hz : z∈S) (hn : 0≤z.1) : A z=A' true z := hg.eqRight ⟨hRU hz,hn⟩
  have hAL : LipschitzOnWith (M*N) A S :=
    native_hofer_CR_paste_true_fixed_ball_lipschitz p R A (A' false) (A' true) (M*N)
      (hAL' false) (hAL' true) hEL hER
  have hpS : p∈S := mem_ball_self hR
  have hpTr : (f p).2=0 := by
    rw [show f p=v p from native_hofer_even_odd_left v hp₀.le]
    exact hTrace _ (hRU hpS) hp₀
  have hpA : A p=nativeHoferBoundaryStandardJ :=
    (hEL p hpS hp₀.le).trans (hStd (f p) (hMap hpS) hpTr)
  have hNear (z : P) (hz : z∈S) : ‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ) := by
    have hl := hAL.dist_le_mul z hz p hpS
    rw [hpA,dist_eq_norm,dist_eq_norm,NNReal.coe_mul] at hl
    exact hl.trans ((mul_le_mul_of_nonneg_left (mem_ball.mp hz).le (by positivity)).trans hSize)
  have hAn (z : P) (hz : z∈S) : ‖A z‖≤(5/4:ℝ) := by
    have hr := norm_add_le (A z-(nativeHoferBoundaryStandardJ : O)) (nativeHoferBoundaryStandardJ : O)
    rw [sub_add_cancel] at hr
    linarith [hNear z hz,native_hofer_boundary_standard_J_norm_le (V:=P)]
  have hAxis (i : Fin 2) : ‖nativeHoferCRWeakAxis i‖=1 := by
    fin_cases i
    · exact native_hofer_CR_domain_basis_norm_one.1
    · exact native_hofer_CR_domain_basis_norm_one.2
  have hqn (z : P) (hz : z∈S) (i : Fin 2) : ‖q i z‖≤(N:ℝ) := by
    have h := (fderiv ℝ f z).le_opNorm (nativeHoferCRWeakAxis i)
    rw [hAxis i,mul_one] at h
    exact h.trans (hGrad z hz)
  have hbn (z : P) (hz : z∈S) : ‖B z‖≤(M:ℝ) := by
    change ‖if z.1≤0 then J' false z else J' true z‖≤(M:ℝ)
    split
    · exact (hTarget false _ (hMap hz)).1
    · exact (hTarget true _ (hMap hz)).1
  have hbl (x : P) (hx : x∈S) (y : P) (hy : y∈S) (hs : x.1≤0↔y.1≤0) :
      ‖B y-B x‖≤((D₂*N:NNReal):ℝ)*‖y-x‖ := by
    change ‖(if y.1≤0 then J' false y else J' true y)-
      (if x.1≤0 then J' false x else J' true x)‖≤_
    by_cases hn : x.1≤0
    · rw [if_pos hn,if_pos (hs.mp hn)]
      simpa only [dist_eq_norm] using (hJL' false).dist_le_mul y hy x hx
    · rw [if_neg hn,if_neg (fun h=>hn (hs.mpr h))]
      simpa only [dist_eq_norm] using (hJL' true).dist_le_mul y hy x hx
  have hFval (i : Fin 2) (z : P) (hz : z∈S) : F i z=B z (q i z) (q 0 z) :=
    native_hofer_CR_actual_weak_source_branch_chain C v r hC₂ z (hMap hz) (hf' z hz) i
  have hFn (i : Fin 2) (z : P) (hz : z∈S) : ‖F i z‖≤(M:ℝ)*(N:ℝ)^2 := by
    rw [hFval i z hz,pow_two]
    calc
      _≤‖B z (q i z)‖*‖q 0 z‖ := (B z (q i z)).le_opNorm _
      _≤(‖B z‖*‖q i z‖)*‖q 0 z‖ :=
        mul_le_mul_of_nonneg_right ((B z).le_opNorm _) (norm_nonneg _)
      _≤_ := by
        rw [←mul_assoc]
        gcongr
        · exact hbn z hz
        · exact hqn z hz i
        · exact hqn z hz 0
  let μ := (ν).restrict S
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=R)).ne
  have hqM (i : Fin 2) : MemLp (q i) 2 μ := by
    have hCo : ContinuousOn (q i) S :=
      ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hRU).clm_apply continuousOn_const
    exact MemLp.of_bound (hCo.aestronglyMeasurable measurableSet_ball) N
      ((ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=R))).mono (fun z hz=>hqn z hz i))
  have hAd (b : Bool) (z : P) (hz : z∈S) : ‖fderiv ℝ (A' b) z‖≤(M:ℝ)*(N:ℝ) := by
    change ‖fderiv ℝ (Cb b∘f) z‖≤_
    rw [fderiv_comp z (hCf b _ (hMap hz)) (hf' z hz)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hTarget b _ (hMap hz)).1 (hGrad z hz) (norm_nonneg _) M.2)
  have hFM (i : Fin 2) : MemLp (F i) 2 μ :=
    native_hofer_CR_piecewise_partial_bounded_memLp_two ν p R ((M:ℝ)*(N:ℝ)) (A' false) (A' true)
      ((hC₁ false).comp (hf.mono hRU) hMap) ((hC₁ true).comp (hf.mono hRU) hMap)
      (fun z hz=>⟨hAd false z hz,hAd true z hz⟩) (q 0) (hqM 0) (nativeHoferCRWeakAxis i)
  exact ⟨hAL,hNear,hAn,(fun z hz=>⟨hbn z hz,hqn z hz⟩),hbl,hFval,hFn,hqM,hFM⟩

#print axioms native_hofer_CR_paste_true_fixed_ball_lipschitz
#print axioms actual_native_hofer_CR_common_reflected_coefficient_bounds
end CannasHarness.Smooth.Ch11HoferNativeBoundary
