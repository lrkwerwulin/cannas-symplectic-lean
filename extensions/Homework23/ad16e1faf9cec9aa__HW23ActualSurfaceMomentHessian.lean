import CannasHarness.HW23ActualChartMetricContraction
import CannasHarness.HW23ActualSurfacePrimitiveTangent

/-! The genuine radian surface moment Hessian in the same ordinary
chart as HW23 #5: no equivariant linearization, Hessian witness or
stationary nonlinear chart is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Topology Asymptotics ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualSurfaceMomentHessian
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At the zero of the field, mere operator continuity of the coefficient
suffices. Both errors are little-o in the ordinary chart displacement. -/
private theorem vanishing_field_contraction_hasFDerivAt
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (Y : E → E) (L : E →L[ℝ] E) (z : E)
    (hB : ContinuousAt (fun y => ‖B y - B z‖) z) (hY : HasFDerivAt Y L z) (h0 : Y z = 0) :
    HasFDerivAt (fun y => B y (Y y)) ((B z).comp L) z := by
  let R : E → E := fun y => Y y - L (y-z)
  let C : E → E →L[ℝ] E →L[ℝ] ℝ := fun y => B y - B z
  let T : E → E := fun y => L (y-z)
  have hz : B z - B z = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp only [sub_apply,sub_self,zero_apply]
  have ht : Tendsto (fun y => ‖C y‖) (𝓝 z) (𝓝 (0:ℝ)) := by
    simpa only [C,hz,ContinuousLinearMap.opNorm_zero] using hB.tendsto
  have hBg : (fun y => ‖B y‖) =O[𝓝 z] (fun _ : E => (1:ℝ)) := by
    refine IsBigO.of_bound (‖B z‖ + 1) ?_
    have hb : ∀ᶠ y in 𝓝 z, ‖C y‖ < 1 :=
      ht.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [hb] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg (B y)),norm_one,mul_one]
    have hEq : C y + B z = B y := by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      simp only [C,add_apply,sub_apply,sub_add_cancel]
    calc
      ‖B y‖ = ‖C y + B z‖ := by rw [hEq]
      _ ≤ ‖C y‖ + ‖B z‖ := ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ ‖B z‖ + 1 := by linarith
  have hRs : R =o[𝓝 z] (fun y => y-z) := by
    simpa only [R,h0,sub_zero] using hY.isLittleO
  have hCs : (fun y => ‖C y‖) =o[𝓝 z] (fun _ : E => (1:ℝ)) :=
    (isLittleO_one_iff ℝ).mpr ht
  have hTg : T =O[𝓝 z] (fun y => y-z) :=
    IsBigO.of_bound ‖L‖ (Eventually.of_forall (fun y : E => L.le_opNorm (y-z)))
  have hProd₁ : (fun y => ‖B y‖ * ‖R y‖) =o[𝓝 z] (fun y => y-z) := by
    apply IsLittleO.of_norm_right
    simpa only [one_mul] using hBg.mul_isLittleO hRs.norm_left.norm_right
  have hProd₂ : (fun y => ‖C y‖ * ‖T y‖) =o[𝓝 z] (fun y => y-z) := by
    apply IsLittleO.of_norm_right
    simpa only [one_mul] using hCs.mul_isBigO hTg.norm_left.norm_right
  have h₁ : (fun y => B y (R y)) =o[𝓝 z] (fun y => y-z) := by
    refine IsLittleO.of_bound fun a ha => ?_
    filter_upwards [hProd₁.bound ha] with y hy
    exact ((B y).le_opNorm (R y)).trans ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hy))
  have h₂ : (fun y => C y (T y)) =o[𝓝 z] (fun y => y-z) := by
    refine IsLittleO.of_bound fun a ha => ?_
    filter_upwards [hProd₂.bound ha] with y hy
    exact ((C y).le_opNorm (T y)).trans ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hy))
  apply HasFDerivAt.of_isLittleO
  refine (h₁.add h₂).congr_left fun y => ?_
  simp only [R,C,T,h0,ContinuousLinearMap.comp_apply,map_zero,sub_zero,map_sub,sub_apply]
  abel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [AddAction RadianCircle M]
local instance : ChartedSpace ℝ RadianCircle := actualAddCircleChartedSpace _ Real.two_pi_pos
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (p : M)
local notation "c" => extChartAt IE p
local notation "z₀" => extChartAt IE p p

/-- The actual moment written in the actual inverse chart. -/
def ordinaryChartMoment (μ : M → ℝ) (y : E) : ℝ := μ ((c).symm y)

variable
  (hA : ActualRadianActionSmooth (E := E) (M := M))
  (μ : M → ℝ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)

include hA in
/-- Derive, rather than assume, the Hamiltonian identity in the
ordinary chart, from the original native contraction. The pullback
uses both actual derivatives of the inverse chart. -/
theorem ordinaryChartMoment_fderiv
    (hμ : ContMDiff IE IR 1 μ)
    (hHam : ∀ (q : M) (v : E), (show E →L[ℝ] ℝ from mfderiv IE IR μ q) v =
      Ω q (actualNativeRadianField (E := E) q) v)
    (y : E) (hy : y ∈ (c).target) (v : E) :
    fderiv ℝ (ordinaryChartMoment p μ) y v =
      ordinaryChartMetric p Ω y (actualRadianChartField p y) v := by
  have hi : ContMDiffAt IE IE ∞ (c).symm y := by
    apply (contMDiffWithinAt_extChartAt_symm_range p hy).contMDiffAt
    simp only [modelWithCornersSelf_coe,range_id,univ_mem]
  have hd : (show E →L[ℝ] ℝ from mfderiv IE IR (μ ∘ (c).symm) y) =
      (show E →L[ℝ] ℝ from mfderiv IE IR μ ((c).symm y)).comp (ordinaryChartInverseD p y) :=
    mfderiv_comp y (hμ.mdifferentiableAt one_ne_zero) (hi.mdifferentiableAt (by simp))
  have he := congrArg (fun L : E →L[ℝ] ℝ => L v) hd
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,hHam] at he
  rw [ordinaryChartMetric_apply,ordinaryChartInverseD_map_radianField p hA y hy]
  exact he

variable (e : E ≃ₗᵢ[ℝ] ℂ) (G : M → E →L[ℝ] E →L[ℝ] ℝ)
variable
  (hFix : ∀ g : RadianCircle, g +ᵥ p = p)
  (hFinite : (actualSurfaceFixedSet M).Finite)
  (hFree : ∀ q ∉ actualSurfaceFixedSet M, ∀ g : RadianCircle, g +ᵥ q = q → g = 0)

include hA hFix hFinite hFree in
/-- On the original surface with finite fixed set and free complement,
the true ordinary chart moment is critical at p. Its actual Fréchet
Hessian is minus the genuine signed radian weight times the same
centered metric, for dμ = ι_X Ω and the usual Ω(·,J·)=G convention.
The sole local regularity premise on the actual pulled coefficients here
is operator continuity at the center. -/
theorem actualSurfaceMoment_critical_hessian
    (hμ : ContMDiff IE IR 1 μ)
    (hHam : ∀ (q : M) (v : E), (show E →L[ℝ] ℝ from mfderiv IE IR μ q) v =
      Ω q (actualNativeRadianField (E := E) q) v)
    (hΩcont : ContinuousAt (fun y => ‖ordinaryChartMetric p Ω y - ordinaryChartMetric p Ω z₀‖) z₀)
    (hNorm : ∀ (g : RadianCircle) (u : E), ‖actualFixedTangent IE p g u‖ = ‖u‖)
    (hSkew : ∀ u v : E, Ω p u v = -Ω p v u)
    (hMetricSymm : ∀ u v : E, G p u v = G p v u)
    (hCompatible : ∀ u v : E, Ω p u (e.symm (Complex.I * e v)) = G p u v) :
    (mfderiv IE IR μ p : E →L[ℝ] ℝ) = 0 ∧
    fderiv ℝ (ordinaryChartMoment p μ) z₀ = 0 ∧
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      (∀ u : E, e (fderiv ℝ (actualRadianChartField p) z₀ u) =
        (n : ℂ) * Complex.I * e u) ∧
      HasFDerivAt (fderiv ℝ (ordinaryChartMoment p μ)) ((-(n : ℝ)) • G p) z₀ := by
  let Y := actualRadianChartField (E := E) p
  let L := fderiv ℝ Y z₀
  let B := ordinaryChartMetric p Ω
  have h0 : Y z₀ = 0 := actualRadianChartField_zero p hFix
  have hy₀ : z₀ ∈ (c).target := mem_extChartAt_target (I := IE) p
  have hNative0 : actualNativeRadianField (E := E) p = 0 := by
    have hh := ordinaryChartInverseD_map_radianField p hA z₀ hy₀
    rw [(c).left_inv (mem_extChartAt_source p),show actualRadianChartField p z₀ = 0 from h0,map_zero]
      at hh
    exact hh.symm
  have hNativeCritical : (mfderiv IE IR μ p : E →L[ℝ] ℝ) = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    have hv := hHam p (show E from u)
    rw [hNative0,map_zero,zero_apply] at hv
    exact hv.trans (show (0 : ℝ) = (0 : E →L[ℝ] ℝ) (show E from u) from (zero_apply _).symm)
  have hLocalCritical : fderiv ℝ (ordinaryChartMoment p μ) z₀ = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ordinaryChartMoment_fderiv p hA μ Ω hμ hHam z₀ hy₀ v,
      show actualRadianChartField p z₀ = 0 from h0,map_zero,zero_apply]
  have hY : HasFDerivAt Y L z₀ :=
    ((actualRadianChartField_smoothAt p hA hFix).differentiableAt (by simp)).hasFDerivAt
  have hTarget : (c).target ∈ 𝓝 z₀ := by
    simpa only [modelWithCornersSelf_coe,range_id,nhdsWithin_univ] using
      (extChartAt_target_mem_nhds (I := IE) p)
  have hEq : fderiv ℝ (ordinaryChartMoment p μ) =ᶠ[𝓝 z₀] fun y => B y (Y y) := by
    filter_upwards [hTarget] with y hy
    apply ContinuousLinearMap.ext
    exact ordinaryChartMoment_fderiv p hA μ Ω hμ hHam y hy
  have hD : HasFDerivAt (fderiv ℝ (ordinaryChartMoment p μ)) ((B z₀).comp L) z₀ :=
    (vanishing_field_contraction_hasFDerivAt B Y L z₀ hΩcont hY h0).congr_of_eventuallyEq hEq
  obtain ⟨n,hn,_hRep,hRate⟩ :=
    actualSurface_orientedTangent_primitiveWeight p hA hFix e hFinite hFree hNorm
  have hL (u : E) : e (L u) = (n : ℂ) * Complex.I * e u := by
    let F : ℝ → E := fun t => actualFixedTangent IE p (t : RadianCircle) u
    have hV : HasDerivAt F (L u) 0 := actualRadianChartField_mixedJet p hA hFix u
    have hE : HasFDerivAt (e : E → ℂ) e.toContinuousLinearEquiv.toContinuousLinearMap (F 0) :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have ht := HasFDerivAt.comp_hasDerivAt (0:ℝ) hE hV
    change HasDerivAt (fun t : ℝ => e (actualFixedTangent IE p (t : RadianCircle) u))
      (e (L u)) 0 at ht
    exact ht.unique (hRate u)
  refine ⟨hNativeCritical,hLocalCritical,n,hn,hL,?_⟩
  have hFormula : (B z₀).comp L = (-(n : ℝ)) • G p := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hu : L u = (n : ℝ) • e.symm (Complex.I * e u) := by
      apply e.injective
      rw [hL,map_smul,e.apply_symm_apply,Complex.real_smul,Complex.ofReal_intCast,mul_assoc]
    change ordinaryChartMetric p Ω z₀ (L u) v = ((-(n : ℝ)) • G p) u v
    rw [ordinaryChartMetric_atCenter,hu,map_smul,smul_apply,smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul,hSkew (e.symm (Complex.I * e u)) v,hCompatible v u,hMetricSymm v u]
    ring
  exact hD.congr_fderiv hFormula

#print axioms ordinaryChartMoment_fderiv
#print axioms actualSurfaceMoment_critical_hessian
end CannasHarness.Smooth.HW23ActualSurfaceMomentHessian
