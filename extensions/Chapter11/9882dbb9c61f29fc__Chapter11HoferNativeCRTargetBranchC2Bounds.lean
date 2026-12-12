import CannasHarness.Chapter11HoferNativeReflectedCRTangentialWeakJetDifference

/-! The smoothness used by the actual tangential inhomogeneity is
smoothness of the target coefficient, not C² regularity of the
reflected curve or of the coordinate coefficient on its domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 950000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "D" => W→L[ℝ]O

def nativeHoferCRRightTargetCoefficient (C : W→O) (w : W) : O :=
  nativeHoferReflectedCoefficient (C (nativeHoferTargetConjugation w))

def nativeHoferCRTargetBranchJacobian (C : W→O) (f : P→W) (z : P) : D :=
  if z.1≤0 then fderiv ℝ C (f z) else fderiv ℝ (nativeHoferCRRightTargetCoefficient C) (f z)

theorem native_hofer_CR_right_target_C2
    (C : W→O) (r : ℝ) (hC : ContDiffOn ℝ 2 C (ball (0:W) r)) :
    ContDiffOn ℝ 2 (nativeHoferCRRightTargetCoefficient C) (ball (0:W) r) := by
  let K : O := nativeHoferTargetConjugation
  let T : O→L[ℝ]O := nativeHoferReflectedCoefficientLinear
  have hK : MapsTo K (ball (0:W) r) (ball (0:W) r) := by
    intro x hx
    rw [mem_ball_zero_iff,show ‖K x‖=‖x‖ from native_hofer_target_conjugation_norm_apply x]
    exact mem_ball_zero_iff.mp hx
  change ContDiffOn ℝ 2 (fun x=>T (C (K x))) (ball (0:W) r)
  exact T.contDiff.comp_contDiffOn (hC.comp K.contDiff.contDiffOn hK)

theorem native_hofer_CR_actual_weak_source_branch_chain
    (C : W→O) (v : P→W) (r : ℝ) (hC : ContDiffOn ℝ 2 C (ball (0:W) r))
    (z : P) (hz : nativeHoferEvenOddExtension v z∈ball (0:W) r)
    (hf : DifferentiableAt ℝ (nativeHoferEvenOddExtension v) z) (i : Fin 2) :
    let f := nativeHoferEvenOddExtension v
    let Q := nativeHoferCRWeakFirst f
    nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis i) z (Q 0 z)=
      nativeHoferCRTargetBranchJacobian C f z (Q i z) (Q 0 z) := by
  dsimp only
  let f := nativeHoferEvenOddExtension v
  let L := nativeHoferCRRightTargetCoefficient C
  have cL : ContDiffOn ℝ 1 C (ball (0:W) r) := hC.of_le (by norm_num)
  have cR : ContDiffOn ℝ 1 L (ball (0:W) r) :=
    (native_hofer_CR_right_target_C2 C r hC).of_le (by norm_num)
  have hLeft : DifferentiableAt ℝ C (f z) :=
    ((cL _ hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  have hRight : DifferentiableAt ℝ L (f z) :=
    ((cR _ hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  have hL : HasFDerivAt (nativeHoferReflectionLeftBranch C f) ((fderiv ℝ C (f z)).comp (fderiv ℝ f z)) z :=
    hLeft.hasFDerivAt.comp z hf.hasFDerivAt
  have hR : HasFDerivAt (nativeHoferReflectionRightBranch C f) ((fderiv ℝ L (f z)).comp (fderiv ℝ f z)) z :=
    hRight.hasFDerivAt.comp z hf.hasFDerivAt
  unfold nativeHoferReflectedCoefficientWeakPartial nativeHoferCRPiecewisePartial nativeHoferCRTargetBranchJacobian
  by_cases h : z.1≤0
  · rw [if_pos h,if_pos h,hL.fderiv]
    rfl
  · rw [if_neg h,if_neg h,hR.fderiv]
    rfl

private theorem native_hofer_CR_compact_convex_C1_bound
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (u : E→Y) {U : Set E} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (p : E) (σ : ℝ) (hB : closedBall p σ⊆U) :
    ∃ L : NNReal,(∀ z∈closedBall p σ,‖fderiv ℝ u z‖≤(L:ℝ)) ∧
      LipschitzOnWith L u (closedBall p σ) := by
  obtain ⟨m,hm⟩ := (isCompact_closedBall p σ).exists_bound_of_continuousOn
    ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hB)
  let L : NNReal := ⟨max 0 m,le_max_left _ _⟩
  have hL (z : E) (hz : z∈closedBall p σ) : ‖fderiv ℝ u z‖≤(L:ℝ) :=
    (hm z hz).trans (le_max_right _ _)
  refine ⟨L,hL,?_⟩
  exact Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z hz=>((hu z (hB hz)).contDiffAt (hU.mem_nhds (hB hz))).differentiableAt one_ne_zero)
    hL (convex_closedBall p σ)

theorem native_hofer_CR_actual_target_C2_spatial_branch_bounds
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) (r : ℝ)
    (hC : ContDiffOn ℝ 2 C (ball (0:W) r))
    (hf : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (p : P) (hp : p∈U) :
    let f := nativeHoferEvenOddExtension v
    let B := nativeHoferCRTargetBranchJacobian C f
    let Q := nativeHoferCRWeakFirst f
    ∃ ε>0,closedBall p ε⊆U ∧ ∃ (M N L : NNReal),
      (∀ z∈ball p ε,‖B z‖≤(M:ℝ) ∧ ∀ i,‖Q i z‖≤(N:ℝ)) ∧
      ∀ x∈ball p ε,∀ y∈ball p ε,(x.1≤0 ↔ y.1≤0)→
        ‖B y-B x‖≤(L:ℝ)*‖y-x‖ := by
  dsimp only
  let f := nativeHoferEvenOddExtension v
  let C' := nativeHoferCRRightTargetCoefficient C
  have hpR := mem_ball_zero_iff.mp (hIm hp)
  obtain ⟨b,hb0,hbr⟩ := exists_between hpR
  have hf0 : ContinuousAt f p := ((hf p hp).contDiffAt (hU.mem_nhds hp)).continuousAt
  have hpB : f p∈ball (0:W) b := mem_ball_zero_iff.mpr hb0
  have hset : U∩f ⁻¹' ball (0:W) b ∈ 𝓝 p :=
    inter_mem (hU.mem_nhds hp) (hf0.preimage_mem_nhds (isOpen_ball.mem_nhds hpB))
  obtain ⟨ρ,hρ,hR⟩ := Metric.mem_nhds_iff.mp hset
  let ε := ρ/2
  have he : 0<ε := by dsimp [ε]; linarith
  have hEE : closedBall p ε⊆U∩f ⁻¹' ball (0:W) b :=
    (closedBall_subset_ball (by dsimp [ε]; linarith)).trans hR
  have hUe : closedBall p ε⊆U := hEE.trans inter_subset_left
  have hImg (z : P) (hz : z∈ball p ε) : f z∈closedBall (0:W) b :=
    ball_subset_closedBall (hEE (ball_subset_closedBall hz)).2
  have hTb : closedBall (0:W) b⊆ball 0 r := closedBall_subset_ball hbr
  have hJC : ContDiffOn ℝ 1 (fderiv ℝ C) (ball (0:W) r) := hC.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hJR : ContDiffOn ℝ 1 (fderiv ℝ C') (ball (0:W) r) :=
    (native_hofer_CR_right_target_C2 C r hC).fderiv_of_isOpen isOpen_ball (by norm_num)
  obtain ⟨N,hN,hFL⟩ := native_hofer_CR_compact_convex_C1_bound f hU hf p ε hUe
  obtain ⟨LL,_hLL,hLC⟩ := native_hofer_CR_compact_convex_C1_bound (fderiv ℝ C) isOpen_ball hJC 0 b hTb
  obtain ⟨LR,_hLR,hRC⟩ := native_hofer_CR_compact_convex_C1_bound (fderiv ℝ C') isOpen_ball hJR 0 b hTb
  obtain ⟨mL,hmL⟩ := (isCompact_closedBall (0:W) b).exists_bound_of_continuousOn (f:=fderiv ℝ C) (hJC.continuousOn.mono hTb)
  obtain ⟨mR,hmR⟩ := (isCompact_closedBall (0:W) b).exists_bound_of_continuousOn (f:=fderiv ℝ C') (hJR.continuousOn.mono hTb)
  let M : NNReal := ⟨max 0 (max mL mR),le_max_left _ _⟩
  have hML : mL≤(M:ℝ) := (le_max_left mL mR).trans (le_max_right 0 _)
  have hMR : mR≤(M:ℝ) := (le_max_right mL mR).trans (le_max_right 0 _)
  have hAxis (i : Fin 2) : ‖nativeHoferCRWeakAxis i‖=1 := by
    fin_cases i
    · exact native_hofer_CR_domain_basis_norm_one.1
    · exact native_hofer_CR_domain_basis_norm_one.2
  refine ⟨ε,he,hUe,M,N,(max LL LR)*N,?_,?_⟩
  · intro z hz
    refine ⟨?_,fun i=>?_⟩
    · unfold nativeHoferCRTargetBranchJacobian
      split
      · exact (hmL (f z) (hImg z hz)).trans hML
      · exact (hmR (f z) (hImg z hz)).trans hMR
    · calc
        ‖nativeHoferCRWeakFirst f i z‖≤‖fderiv ℝ f z‖*‖nativeHoferCRWeakAxis i‖ :=
          (fderiv ℝ f z).le_opNorm _
        _≤(N:ℝ) := by rw [hAxis,mul_one]; exact hN z (ball_subset_closedBall hz)
  · intro x hx y hy hs
    have hfy := hFL.dist_le_mul y (ball_subset_closedBall hy) x (ball_subset_closedBall hx)
    simp only [dist_eq_norm] at hfy
    have hLL' := hLC.dist_le_mul (f y) (hImg y hy) (f x) (hImg x hx)
    have hLR' := hRC.dist_le_mul (f y) (hImg y hy) (f x) (hImg x hx)
    simp only [dist_eq_norm] at hLL' hLR'
    have hnorm : 0≤‖y-x‖ := norm_nonneg _
    have hNn : 0≤(N:ℝ) := N.2
    have hCL : (LL:ℝ)≤(max LL LR:NNReal) := by exact_mod_cast le_max_left LL LR
    have hCR : (LR:ℝ)≤(max LL LR:NNReal) := by exact_mod_cast le_max_right LL LR
    unfold nativeHoferCRTargetBranchJacobian
    by_cases h : x.1≤0
    · rw [if_pos h,if_pos (hs.mp h)]
      calc
        _≤(LL:ℝ)*‖f y-f x‖ := hLL'
        _≤(LL:ℝ)*((N:ℝ)*‖y-x‖) := mul_le_mul_of_nonneg_left hfy LL.2
        _≤_ := by simpa only [NNReal.coe_mul,mul_assoc] using
          mul_le_mul_of_nonneg_right hCL (mul_nonneg hNn hnorm)
    · rw [if_neg h,if_neg (fun h'=>h (hs.mpr h'))]
      calc
        _≤(LR:ℝ)*‖f y-f x‖ := hLR'
        _≤(LR:ℝ)*((N:ℝ)*‖y-x‖) := mul_le_mul_of_nonneg_left hfy LR.2
        _≤_ := by simpa only [NNReal.coe_mul,mul_assoc] using
          mul_le_mul_of_nonneg_right hCR (mul_nonneg hNn hnorm)

#print axioms native_hofer_CR_right_target_C2
#print axioms native_hofer_CR_actual_weak_source_branch_chain
#print axioms native_hofer_CR_actual_target_C2_spatial_branch_bounds
end CannasHarness.Smooth.Ch11HoferNativeBoundary
