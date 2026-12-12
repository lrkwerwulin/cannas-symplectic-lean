import CannasHarness.Chapter11HoferNativeCountableCayleyChartBufferInputs

/-! A fixed smooth actual chart coefficient supplies uniform first and
second Fréchet bounds for both true reflected target sides, strictly
inside its chart ball. It need not have bounded derivatives up to the
boundary of the full chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

theorem actual_native_hofer_fixed_target_compact_reflected_jet_caps
    (B : W→O) (s d : ℝ) (hds : d<s)
    (hB : ContDiffOn ℝ ∞ B (ball (0:W) s)) :
    ∃ M D₂ : NNReal,∀ (side : Bool) y,y∈closedBall (0:W) d→
      ‖fderiv ℝ (nativeHoferCRTargetSide B side) y‖≤(M:ℝ) ∧
      ∀ w : W,‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide B side)) y w‖≤(D₂:ℝ)*‖w‖ := by
  let K := closedBall (0:W) d
  have hK : IsCompact K := isCompact_closedBall _ _
  have hSub : K⊆ball (0:W) s := closedBall_subset_ball hds
  have hSide (b : Bool) : ContDiffOn ℝ 2 (nativeHoferCRTargetSide B b) (ball (0:W) s) :=
    native_hofer_CR_target_side_C2 B s b (hB.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤)))
  have hOne (b : Bool) : ContinuousOn (fun y=>‖fderiv ℝ (nativeHoferCRTargetSide B b) y‖) K :=
    (((hSide b).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hSub).norm
  let S : Set ((W×W)×W) := (K ×ˢ closedBall (0:W) 1) ×ˢ closedBall (0:W) 1
  have hS : IsCompact S := (hK.prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  have hTwo (b : Bool) : ContinuousOn
      (fun x : (W×W)×W=>‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide B b)) x.1.1 x.1.2 x.2‖) S := by
    have hD : ContDiffOn ℝ 1 (fderiv ℝ (nativeHoferCRTargetSide B b)) (ball (0:W) s) :=
      (hSide b).fderiv_of_isOpen isOpen_ball (by norm_num)
    have hDD := hD.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
    have hFirst : MapsTo (fun x : (W×W)×W=>x.1.1) S (ball (0:W) s) := fun _ hx=>hSub hx.1.1
    exact (((hDD.comp continuous_fst.fst.continuousOn hFirst).clm_apply
      continuous_fst.snd.continuousOn).clm_apply continuous_snd.continuousOn).norm
  obtain ⟨m₀,hm₀⟩ := hK.bddAbove_image (hOne false)
  obtain ⟨m₁,hm₁⟩ := hK.bddAbove_image (hOne true)
  obtain ⟨d₀,hd₀⟩ := hS.bddAbove_image (hTwo false)
  obtain ⟨d₁,hd₁⟩ := hS.bddAbove_image (hTwo true)
  let M : NNReal := ⟨max (max m₀ m₁) 0,le_max_right _ _⟩
  let D₂ : NNReal := ⟨max (max d₀ d₁) 0,le_max_right _ _⟩
  have hm (b : Bool) (y : W) (hy : y∈K) : ‖fderiv ℝ (nativeHoferCRTargetSide B b) y‖≤(M:ℝ) := by
    cases b
    · exact (hm₀ (mem_image_of_mem _ hy)).trans ((le_max_left m₀ m₁).trans (le_max_left _ 0))
    · exact (hm₁ (mem_image_of_mem _ hy)).trans ((le_max_right m₀ m₁).trans (le_max_left _ 0))
  have hd (b : Bool) (x : (W×W)×W) (hx : x∈S) :
      ‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide B b)) x.1.1 x.1.2 x.2‖≤(D₂:ℝ) := by
    cases b
    · exact (hd₀ (mem_image_of_mem _ hx)).trans ((le_max_left d₀ d₁).trans (le_max_left _ 0))
    · exact (hd₁ (mem_image_of_mem _ hx)).trans ((le_max_right d₀ d₁).trans (le_max_left _ 0))
  have hUnit (v : W) : ∃ z∈closedBall (0:W) 1,‖v‖ • z=v := by
    by_cases hv : v=0
    · exact ⟨0,mem_closedBall_self (by norm_num),by simp [hv]⟩
    have hvp : 0<‖v‖ := norm_pos_iff.mpr hv
    let z := ‖v‖⁻¹ • v
    refine ⟨z,mem_closedBall_zero_iff.mpr (le_of_eq ?_),?_⟩
    · dsimp [z]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvp),inv_mul_cancel₀ hvp.ne']
    · dsimp [z]
      rw [smul_smul,mul_inv_cancel₀ hvp.ne',one_smul]
  refine ⟨M,D₂,fun b y hy=>⟨hm b y hy,?_⟩⟩
  intro w
  let A := fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide B b)) y
  change ‖A w‖≤(D₂:ℝ)*‖w‖
  apply ContinuousLinearMap.opNorm_le_bound (A w) (by positivity)
  intro v
  obtain ⟨z,hz,hw⟩ := hUnit w
  obtain ⟨t,ht,hv⟩ := hUnit v
  have hAz : ‖A z t‖≤(D₂:ℝ) := hd b ((y,z),t) ⟨⟨hy,hz⟩,ht⟩
  calc
    ‖A w v‖=‖(A (‖w‖ • z)) (‖v‖ • t)‖ := congrArg₂ (fun u x=>‖A u x‖) hw.symm hv.symm
    _=‖w‖*(‖v‖*‖A z t‖) := by
      rw [A.map_smul,smul_apply,(A z).map_smul,norm_smul,norm_smul,
        Real.norm_of_nonneg (norm_nonneg w),Real.norm_of_nonneg (norm_nonneg v)]
    _≤‖w‖*(‖v‖*(D₂:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAz (norm_nonneg _)) (norm_nonneg _)
    _=(D₂:ℝ)*‖w‖*‖v‖ := by ring

def nativeHoferCRBudgetRadius (R : ℝ) (M N : NNReal) : ℝ :=
  min R (1/(4*(1+(M:ℝ)*(N:ℝ))))

theorem native_hofer_CR_positive_budget_radius (R : ℝ) (hR : 0<R) (M N : NNReal) :
    0<nativeHoferCRBudgetRadius R M N ∧ nativeHoferCRBudgetRadius R M N≤R ∧
    (M:ℝ)*(N:ℝ)*nativeHoferCRBudgetRadius R M N≤(1/4:ℝ) := by
  let A : ℝ := (M:ℝ)*(N:ℝ)
  have hA : 0≤A := by dsimp [A]; positivity
  have hC : 0<4*(1+A) := by positivity
  let t : ℝ := 1/(4*(1+A))
  have ht : 0<t := one_div_pos.mpr hC
  refine ⟨lt_min hR ht,min_le_left _ _,?_⟩
  change A*min R t≤(1/4:ℝ)
  calc
    A*min R t≤A*t := mul_le_mul_of_nonneg_left (min_le_right _ _) hA
    _≤(1+A)*t := mul_le_mul_of_nonneg_right (by linarith) ht.le
    _=1/4 := by dsimp [t]; field_simp [ne_of_gt hC]

#print axioms actual_native_hofer_fixed_target_compact_reflected_jet_caps
#print axioms native_hofer_CR_positive_budget_radius
end CannasHarness.Smooth.Ch11HoferNativeBoundary
