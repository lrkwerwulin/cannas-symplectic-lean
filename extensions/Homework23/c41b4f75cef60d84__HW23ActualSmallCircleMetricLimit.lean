import CannasHarness.HW23ActualUniformRadialJet
import CannasHarness.HW23ActualChartMetricContraction

/-! Uniform ordinary small-circle coefficient of the actual normalized
metric covector on the true radian generator. No integration. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualSmallCircleMetricLimit
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle := actualAddCircleChartedSpace _ Real.two_pi_pos

private theorem metric_ratio_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B₀ B : E →L[ℝ] E →L[ℝ] ℝ) (a V : E) (s η K : ℝ)
    (hs : s = 1 ∨ s = -1) (hη : 0 < η) (hη1 : η ≤ 1) (hK : ‖B₀‖ ≤ K)
    (ha : ‖a‖ = 1) (hDiag : B₀ a a = 1)
    (hMetric : ‖B-B₀‖ ≤ η) (hVelocity : ‖V-s • a‖ ≤ η)
    (hDenom : (4+3*K)*η ≤ 1/4) :
    1/2 < B V V ∧ |B V a / B V V - s| ≤ 2*(6+4*K)*η := by
  let A := s • a
  have hsAbs : |s| = 1 := by rcases hs with rfl|rfl <;> norm_num
  have hsSq : s*s = 1 := by rcases hs with rfl|rfl <;> norm_num
  have hA : ‖A‖ = 1 := by simp only [A,norm_smul,Real.norm_eq_abs,hsAbs,ha,mul_one]
  have hVerr : ‖V-A‖ ≤ η := hVelocity
  have hV : ‖V‖ ≤ 2 := by
    have h := norm_add_le (V-A) A
    rw [sub_add_cancel,hA] at h
    linarith
  have h0K : 0 ≤ K := (norm_nonneg B₀).trans hK
  have hNa : B₀ A a = s := by simp only [A,map_smul,smul_apply,smul_eq_mul,hDiag,mul_one]
  have hDa : B₀ A A = 1 := by
    simp only [A,map_smul,smul_apply,smul_eq_mul,hDiag,mul_one,hsSq]
  have hErrN : B V a - s = (B-B₀) V a + B₀ (V-A) a := by
    rw [← hNa]
    simp only [sub_apply,map_sub]
    ring
  have hErrD : B V V - 1 = (B-B₀) V V + B₀ (V-A) V + B₀ A (V-A) := by
    rw [← hDa]
    simp only [sub_apply,map_sub]
    ring
  have hb1 : ‖(B-B₀) V a‖ ≤ η*2 := by
    exact ((B-B₀).le_opNorm₂ V a).trans (by rw [ha,mul_one]; gcongr)
  have hb2 : ‖B₀ (V-A) a‖ ≤ K*η := by
    exact (B₀.le_opNorm₂ (V-A) a).trans (by rw [ha,mul_one]; gcongr)
  have hb3 : ‖(B-B₀) V V‖ ≤ η*2*2 :=
    ((B-B₀).le_opNorm₂ V V).trans (by gcongr)
  have hb4 : ‖B₀ (V-A) V‖ ≤ K*η*2 :=
    (B₀.le_opNorm₂ (V-A) V).trans (by gcongr)
  have hb5 : ‖B₀ A (V-A)‖ ≤ K*η :=
    (B₀.le_opNorm₂ A (V-A)).trans (by rw [hA,mul_one]; gcongr)
  have hN : |B V a-s| ≤ (2+K)*η := by
    rw [← Real.norm_eq_abs,hErrN]
    exact (norm_add_le _ _).trans (by linarith)
  have hD : |B V V-1| ≤ (4+3*K)*η := by
    rw [← Real.norm_eq_abs,hErrD]
    exact (norm_add_le _ _).trans (by
      have h := norm_add_le ((B-B₀) V V) (B₀ (V-A) V)
      linarith)
  have hPos : 1/2 < B V V := by
    have h := (abs_le.mp (hD.trans hDenom)).1
    linarith
  refine ⟨hPos,?_⟩
  have hDpos : 0 < B V V := by linarith
  have hNum : |B V a-s*(B V V)| ≤ (6+4*K)*η := by
    rw [show B V a - s * B V V = (B V a-s) - s * (B V V-1) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,hsAbs,one_mul]
    linarith
  rw [show B V a / B V V - s = (B V a-s*B V V)/(B V V) by field_simp [hDpos.ne']]
  rw [abs_div,abs_of_pos hDpos]
  apply (div_le_iff₀ hDpos).2
  refine hNum.trans ?_
  have hnn : 0 ≤ (6+4*K)*η := mul_nonneg (by linarith) hη.le
  nlinarith [mul_nonneg hnn (sub_nonneg.mpr hPos.le)]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p
local notation "z₀" => extChartAt IE p p

omit [IsManifold IE ∞ M] [AddAction RadianCircle M] in
/-- The true ordinary circular parametrization has this real chart velocity,
not the velocity of an assumed invariant round orbit. -/
theorem ordinaryFixedPointChartCircle_hasDerivAt (r t : ℝ) :
    HasDerivAt (ordinaryFixedPointChartCircle p e r)
      (r • e.symm (Complex.I * ordinaryUnitClock t)) t := by
  have hT : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM (1 : ℝ)) t
    exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hExp : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t := by
    simpa only [mul_one] using (hT.const_mul Complex.I).cexp
  have hU : HasDerivAt ordinaryUnitClock (Complex.I * ordinaryUnitClock t) t := by
    change HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t
    rw [mul_comm Complex.I (Complex.exp (Complex.I * (t : ℂ)))]
    exact hExp
  have hInv : HasFDerivAt (e.symm : ℂ → E) e.symm.toContinuousLinearEquiv.toContinuousLinearMap
      (ordinaryUnitClock t) :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have h := HasFDerivAt.comp_hasDerivAt t hInv hU
  exact (h.const_smul r).const_add z₀

omit [AddAction RadianCircle M] in
/-- The genuine manifold velocity of the inverse-chart small circle.
On the true target the ordinary chart derivative transports by the
actual native inverse-chart differential. -/
theorem ordinaryNativeFixedPointCircle_velocity (r t : ℝ)
    (hy : ordinaryFixedPointChartCircle p e r t ∈ (c).target) :
    (show ℝ →L[ℝ] E from mfderiv IR IE
      (fun s : ℝ => (c).symm (ordinaryFixedPointChartCircle p e r s)) t) 1 =
      ordinaryChartInverseD p (ordinaryFixedPointChartCircle p e r t)
        (r • e.symm (Complex.I * ordinaryUnitClock t)) := by
  let γ : ℝ → E := ordinaryFixedPointChartCircle p e r
  have hs : ContMDiffAt IE IE ∞ (c).symm (γ t) := by
    apply (contMDiffWithinAt_extChartAt_symm_range p hy).contMDiffAt
    simp only [modelWithCornersSelf_coe,range_id,univ_mem]
  have hInv : MDifferentiableAt IE IE (c).symm (γ t) :=
    hs.mdifferentiableAt (by simp)
  have hVel := ordinaryFixedPointChartCircle_hasDerivAt p e r t
  have hD : MDifferentiableAt IR IE γ t := hVel.differentiableAt.mdifferentiableAt
  have hc : (show ℝ →L[ℝ] E from mfderiv IR IE ((c).symm ∘ γ) t) =
      (ordinaryChartInverseD p (γ t)).comp (show ℝ →L[ℝ] E from mfderiv IR IE γ t) :=
    mfderiv_comp t hInv hD
  have hh := congrArg (fun L : ℝ →L[ℝ] E => L 1) hc
  rw [ContinuousLinearMap.comp_apply,mfderiv_eq_fderiv,fderiv_apply_one_eq_deriv] at hh
  change _ = ordinaryChartInverseD p (γ t) (deriv (ordinaryFixedPointChartCircle p e r) t) at hh
  rw [hVel.deriv] at hh
  exact hh

variable
  (hA : ActualRadianActionSmooth (E := E) (M := M))
  (hFix : ∀ g : RadianCircle, g +ᵥ p = p)
  (hFinite : (actualSurfaceFixedSet M).Finite)
  (hFree : ∀ q ∉ actualSurfaceFixedSet M, ∀ g : RadianCircle, g +ᵥ q = q → g = 0)

include hA hFix hFinite hFree in
/-- The original radian normalization from a supplied true metric,
pulled back to the small ordinarily parameterized chart circles. Its
coefficient tends uniformly to the reciprocal signed primitive rate.
The used chart metric is the literal two-slot pullback of the original
tangent metric. No integral, invariance of these circles, or enlarged
fixed-point chart is asserted. -/
theorem actualSmallCircleNormalizedMetric_contraction_uniform
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (diag : ∀ v : E, G p v v = ‖v‖ ^ 2)
    (invAt : ∀ (g : RadianCircle) (v : E),
      G p (actualFixedTangent IE p g v) (actualFixedTangent IE p g v) = G p v v)
    (hG : ContinuousAt (fun y : E =>
      ‖ordinaryChartMetric p G y - ordinaryChartMetric p G z₀‖) z₀) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ r : ℝ, 0 < r → r < δ → ∀ t : ℝ,
          let y := ordinaryFixedPointChartCircle p e r t
          let q := (c).symm y
          let V := r⁻¹ • actualRadianChartField p y
          let X := actualNativeRadianField (E := E) q
          y ∈ (c).target ∧ X ≠ 0 ∧
          1/2 < ordinaryChartMetric p G y V V ∧ r^2 / 2 < G q X X ∧
          |actualNativeNormalizedCovector G q
              ((show ℝ →L[ℝ] E from mfderiv IR IE
                (fun s : ℝ => (c).symm (ordinaryFixedPointChartCircle p e r s)) t) 1)
              - ((n : ℝ)⁻¹)| < ε := by
  obtain ⟨n,hn,hUniform⟩ := actualOriginalUniformSmallCircleGenerator p e hA hFix hFinite hFree
    (actualNorm_fromMetric p G diag invAt)
  let B₀ := ordinaryChartMetric p G z₀
  let K := ‖B₀‖
  have hK : 0 ≤ K := norm_nonneg B₀
  have hKd : 0 < 4 + 3*K := by linarith
  have hKn : 0 < 6 + 4*K := by linarith
  have hnR : (n : ℝ) = 1 ∨ (n : ℝ) = -1 := by rcases hn with rfl|rfl <;> norm_num
  have hInv : (n : ℝ)⁻¹ = (n : ℝ) := by rcases hnR with h|h <;> simp [h]
  refine ⟨n,hn,?_⟩
  intro ε hε
  let η := min 1 (min ((1/4 : ℝ)/(4+3*K)) ((ε/4)/(6+4*K)))
  have hη : 0 < η :=
    lt_min zero_lt_one (lt_min (div_pos (by norm_num) hKd) (div_pos (by positivity) hKn))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηD : η ≤ (1/4 : ℝ)/(4+3*K) := (min_le_right _ _).trans (min_le_left _ _)
  have hηN : η ≤ (ε/4)/(6+4*K) := (min_le_right _ _).trans (min_le_right _ _)
  have hDenBound : (4+3*K)*η ≤ 1/4 := by
    simpa only [mul_comm] using (le_div_iff₀ hKd).mp hηD
  have hNumBound : (6+4*K)*η ≤ ε/4 := by
    simpa only [mul_comm] using (le_div_iff₀ hKn).mp hηN
  obtain ⟨d,hd,hDisc⟩ := hUniform η hη
  let ψ : E → ℝ := fun u => ‖ordinaryChartMetric p G u - B₀‖
  have hψ : ContinuousAt ψ z₀ := hG
  have hGmetric := (Metric.continuousAt_iff (f := ψ) (a := z₀)).mp hψ
  obtain ⟨b,hb,hB⟩ := hGmetric η hη
  refine ⟨min d b,lt_min hd hb,?_⟩
  intro r hr hrd t
  let y := ordinaryFixedPointChartCircle p e r t
  let q := (c).symm y
  let a : E := e.symm (Complex.I * ordinaryUnitClock t)
  let V : E := r⁻¹ • actualRadianChartField p y
  let B := ordinaryChartMetric p G y
  have hrd' : r < d := hrd.trans_le (min_le_left _ _)
  have hrb : r < b := hrd.trans_le (min_le_right _ _)
  obtain ⟨hy,hyst⟩ := hDisc r hr hrd' t
  have ha : ‖a‖ = 1 := by
    dsimp [a]
    rw [e.symm.norm_map,norm_mul,Complex.norm_I,ordinaryUnitClock_norm,one_mul]
  have hRad : dist y z₀ = r := by
    dsimp [y,ordinaryFixedPointChartCircle]
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      e.symm.norm_map,ordinaryUnitClock_norm,mul_one]
  have hMetric : ‖B-B₀‖ ≤ η := by
    have hψ0 : ψ z₀ = 0 := by
      have hZero : B₀-B₀ = (0 : E →L[ℝ] E →L[ℝ] ℝ) := by
        apply ContinuousLinearMap.ext
        intro v
        apply ContinuousLinearMap.ext
        intro w
        simp only [sub_apply,zero_apply,sub_self]
      change ‖B₀-B₀‖ = 0
      exact (congrArg (fun H : E →L[ℝ] E →L[ℝ] ℝ => ‖H‖) hZero).trans
        ContinuousLinearMap.opNorm_zero
    have hbd := hB (hRad.trans_lt hrb)
    rw [hψ0] at hbd
    change dist ‖B-B₀‖ (0 : ℝ) < η at hbd
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg (B-B₀))] at hbd
    exact hbd.le
  have heA : e ((n : ℝ) • a) = (n : ℂ) * Complex.I * ordinaryUnitClock t := by
    rw [map_smul,show a = e.symm (Complex.I * ordinaryUnitClock t) from rfl,e.apply_symm_apply,
      Complex.real_smul,Complex.ofReal_intCast,mul_assoc]
  have hVelocity : ‖V-(n : ℝ) • a‖ ≤ η := by
    rw [← e.norm_map (V-(n : ℝ) • a),map_sub,heA]
    exact hyst.le
  have hDiag : B₀ a a = 1 := by
    change ordinaryChartMetric p G z₀ a a = 1
    rw [ordinaryChartMetric_atCenter,diag,ha,one_pow]
  obtain ⟨hBpos,hRatio⟩ := metric_ratio_bound B₀ B a V (n : ℝ) η K hnR hη hη1 le_rfl
    ha hDiag hMetric hVelocity hDenBound
  have hBpos' : 0 < B V V := by linarith
  have hScale : r • V = actualRadianChartField p y := by
    change r • (r⁻¹ • actualRadianChartField p y) = _
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hGx : B (actualRadianChartField p y) (actualRadianChartField p y) = r^2 * B V V := by
    rw [←hScale]
    simp only [map_smul,smul_apply,smul_eq_mul]
    ring
  have hXpos : 0 < B (actualRadianChartField p y) (actualRadianChartField p y) := by
    rw [hGx]
    positivity
  have hOriginalDenom :
      B (actualRadianChartField p y) (actualRadianChartField p y) =
        G q (actualNativeRadianField (E := E) q) (actualNativeRadianField (E := E) q) := by
    change ordinaryChartMetric p G y _ _ = _
    rw [ordinaryChartMetric_apply,ordinaryChartInverseD_map_radianField p hA y hy]
  have hOriginalLower :
      r^2 / 2 < G q (actualNativeRadianField (E := E) q) (actualNativeRadianField (E := E) q) := by
    rw [← hOriginalDenom,hGx]
    have hh := mul_lt_mul_of_pos_left hBpos (show 0 < r^2 by positivity)
    linarith
  have hMoving : actualNativeRadianField (E := E) q ≠ 0 := by
    intro h
    have hh := hOriginalLower
    rw [h,map_zero] at hh
    exact (not_lt_of_ge (show 0 ≤ r^2 / 2 by positivity)) hh
  have hEq :
      actualNativeNormalizedCovector G q
        ((show ℝ →L[ℝ] E from mfderiv IR IE
          (fun s : ℝ => (c).symm (ordinaryFixedPointChartCircle p e r s)) t) 1) = B V a / B V V := by
    rw [ordinaryNativeFixedPointCircle_velocity p e r t hy,show q = (c).symm y from rfl,
      actualNativeNormalizedCovector_pullback p hA G y hy]
    change B (actualRadianChartField p y) (r • a) /
      B (actualRadianChartField p y) (actualRadianChartField p y) = _
    rw [←hScale]
    simp only [map_smul,smul_apply,smul_eq_mul,← mul_assoc]
    exact mul_div_mul_left _ _ (mul_ne_zero hr.ne' hr.ne')
  have hFinal : |B V a / B V V - (n : ℝ)| < ε :=
    hRatio.trans_lt (by linarith)
  exact ⟨hy,hMoving,hBpos,hOriginalLower,by rw [hEq,hInv]; exact hFinal⟩

#print axioms ordinaryFixedPointChartCircle_hasDerivAt
#print axioms ordinaryNativeFixedPointCircle_velocity
#print axioms actualSmallCircleNormalizedMetric_contraction_uniform
end CannasHarness.Smooth.HW23ActualSmallCircleMetricLimit
