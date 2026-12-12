import CannasHarness.Chapter11HoferNativeCutoffEnergy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Actual rectangular Stokes on the plane used in cylindrical
cutoff energy. Fubini and the one-variable fundamental theorem
are applied to the literal native exterior derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section
open scoped Manifold ContDiff BigOperators
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch16LocalExteriorCalculus
local notation "P" => CylinderModel
abbrev PlaneOneCoefficients := P → P [⋀^Fin 1]→L[ℝ]ℝ

private def evalOneAt (v : P) : (P [⋀^Fin 1]→L[ℝ]ℝ)→L[ℝ]ℝ :=
  let q : Fin 1→P := ![v]
  let L : (P [⋀^Fin 1]→L[ℝ]ℝ)→ₗ[ℝ]ℝ :=
    {toFun := fun A=>A q
     map_add' := fun _ _=>rfl
     map_smul' := fun _ _=>rfl}
  L.mkContinuous (∏ i,‖q i‖) (fun A=>by
    change ‖A q‖≤(∏ i,‖q i‖)*‖A‖
    simpa only [mul_comm] using A.le_opNorm q)

/-- Actual native coefficient functions on the two oriented
basis vectors. -/
def nativePlaneCoefficient (B : PlaneOneCoefficients) (v : P) (z : P) : ℝ :=
  Form.eval₁ B z v

theorem nativePlaneCoefficient_smooth (B : PlaneOneCoefficients)
    (hB : ContDiff ℝ ∞ B) (v : P) : ContDiff ℝ ∞ (nativePlaneCoefficient B v) :=
  (evalOneAt v).contDiff.comp hB

private theorem native_plane_coefficient_fderiv (B : PlaneOneCoefficients)
    (hB : ContDiff ℝ ∞ B) (v z w : P) :
    fderiv ℝ (nativePlaneCoefficient B v) z w = (fderiv ℝ B z w) ![v] := by
  have hD : fderiv ℝ (nativePlaneCoefficient B v) z =
      (evalOneAt v).comp (fderiv ℝ B z) :=
    ((evalOneAt v).hasFDerivAt.comp z (hB.differentiable (by simp) z).hasFDerivAt).fderiv
  rw [hD]
  rfl

/-- The true exterior differential in the original (∂s,∂t)
orientation is the difference of the two actual partial derivatives. -/
theorem actual_plane_exterior_pair_eq_partial_difference
    (B : PlaneOneCoefficients) (hB : ContDiff ℝ ∞ B) (z : P) :
    Form.eval₂ (Form.exteriorDerivative B) z domainS domainT =
      fderiv ℝ (nativePlaneCoefficient B domainT) z domainS -
        fderiv ℝ (nativePlaneCoefficient B domainS) z domainT := by
  let ev : (P [⋀^Fin 2]→L[ℝ]ℝ)→ℝ := fun D=>D ![domainS,domainT]
  have h := congrArg ev (exteriorDerivative_model (E:=P) B z)
  change Form.eval₂ (Form.exteriorDerivative B) z domainS domainT =
    extDeriv B z ![domainS,domainT] at h
  rw [h, native_plane_coefficient_fderiv B hB, native_plane_coefficient_fderiv B hB,
    extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have hs : Fin.removeNth (0:Fin 2) (![domainS,domainT] : Fin 2→P) = ![domainT] := by
    funext i; fin_cases i; rfl
  have ht : Fin.removeNth (1:Fin 2) (![domainS,domainT] : Fin 2→P) = ![domainS] := by
    funext i; fin_cases i; rfl
  rw [hs,ht]
  change (1 : ℤ) • ((fderiv ℝ B z domainS) ![domainT]) +
    (-1 : ℤ) • ((fderiv ℝ B z domainT) ![domainS]) = _
  simp [sub_eq_add_neg]

private theorem scalar_partial_continuous (f : P→ℝ) (hf : ContDiff ℝ ∞ f) (v : P) :
    Continuous (fun z=>fderiv ℝ f z v) := by
  have h : Continuous (fderiv ℝ f) := continuous_iff_continuousAt.mpr
    (fun _=>(hf.contDiffAt).continuousAt_fderiv (by simp))
  exact h.clm_apply continuous_const

private theorem scalar_horizontal_slice_derivative (f : P→ℝ) (hf : ContDiff ℝ ∞ f)
    (s t : ℝ) :
    HasDerivAt (fun x : ℝ=>f (x,t)) (fderiv ℝ f (s,t) domainS) s :=
  (hf.differentiable (by simp) (s,t)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

private theorem scalar_vertical_slice_derivative (f : P→ℝ) (hf : ContDiff ℝ ∞ f)
    (s t : ℝ) :
    HasDerivAt (fun x : ℝ=>f (s,x)) (fderiv ℝ f (s,t) domainT) t :=
  (hf.differentiable (by simp) (s,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

private theorem integrableOn_real_rectangle_of_continuous (g : P→ℝ) (hg : Continuous g)
    (s₀ s₁ t₀ t₁ : ℝ) :
    IntegrableOn g (Ioc s₀ s₁ ×ˢ Ioc t₀ t₁) ((volume : Measure ℝ).prod volume) := by
  have hi : IntegrableOn g (Icc s₀ s₁ ×ˢ Icc t₀ t₁) ((volume : Measure ℝ).prod volume) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Green/Stokes on a real rectangle with true product Lebesgue
measure, for an existing smooth native one-form. -/
theorem actual_plane_rectangle_stokes (B : PlaneOneCoefficients)
    (hB : ContDiff ℝ ∞ B) (s₀ s₁ t₀ t₁ : ℝ) (hs : s₀≤s₁) (ht : t₀≤t₁) :
    (∫ z in (Ioc s₀ s₁ ×ˢ Ioc t₀ t₁),
       Form.eval₂ (Form.exteriorDerivative B) z domainS domainT ∂(volume.prod volume)) =
      (∫ t in t₀..t₁,
        nativePlaneCoefficient B domainT (s₁,t)-nativePlaneCoefficient B domainT (s₀,t)) -
      (∫ s in s₀..s₁,
        nativePlaneCoefficient B domainS (s,t₁)-nativePlaneCoefficient B domainS (s,t₀)) := by
  let Fs := nativePlaneCoefficient B domainS
  let Ft := nativePlaneCoefficient B domainT
  let Ds := fun z : P=>fderiv ℝ Ft z domainS
  let Dt := fun z : P=>fderiv ℝ Fs z domainT
  let S := Ioc s₀ s₁
  let T := Ioc t₀ t₁
  have hFs := nativePlaneCoefficient_smooth B hB domainS
  have hFt := nativePlaneCoefficient_smooth B hB domainT
  have hDs : Continuous Ds := scalar_partial_continuous Ft hFt domainS
  have hDt : Continuous Dt := scalar_partial_continuous Fs hFs domainT
  have hiDs : IntegrableOn Ds (S×ˢT) ((volume : Measure ℝ).prod volume) :=
    integrableOn_real_rectangle_of_continuous Ds hDs _ _ _ _
  have hiDt : IntegrableOn Dt (S×ˢT) ((volume : Measure ℝ).prod volume) :=
    integrableOn_real_rectangle_of_continuous Dt hDt _ _ _ _
  have hiSwap : Integrable (Function.uncurry (fun s t=>Ds (s,t)))
      ((volume.restrict S).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    exact hiDs
  have hSwap :
      (∫ s in S, ∫ t in T,Ds (s,t)) = ∫ t in T, ∫ s in S,Ds (s,t) :=
    integral_integral_swap hiSwap
  have hHor (t : ℝ) : (∫ s in S, Ds (s,t)) = Ft (s₁,t)-Ft (s₀,t) := by
    change (∫ s in Ioc s₀ s₁, Ds (s,t)) = _
    rw [← intervalIntegral.integral_of_le hs]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _=>scalar_horizontal_slice_derivative Ft hFt s t)
      ((hDs.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have hVert (s : ℝ) : (∫ t in T, Dt (s,t)) = Fs (s,t₁)-Fs (s,t₀) := by
    change (∫ t in Ioc t₀ t₁, Dt (s,t)) = _
    rw [← intervalIntegral.integral_of_le ht]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _=>scalar_vertical_slice_derivative Fs hFs s t)
      ((hDt.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hExterior : (fun z=>Form.eval₂ (Form.exteriorDerivative B) z domainS domainT) =
      fun z=>Ds z-Dt z :=
    funext (actual_plane_exterior_pair_eq_partial_difference B hB)
  rw [hExterior]
  change (∫ z in S×ˢT,Ds z-Dt z ∂(volume.prod volume)) = _
  rw [integral_sub hiDs hiDt,setIntegral_prod Ds hiDs,setIntegral_prod Dt hiDt,hSwap]
  simp_rw [hHor,hVert]
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le hs]

/-- On a strip whose two s-direction seam values agree, the genuine
Stokes expression consists solely of the signed end-slice flux. -/
theorem actual_plane_period_strip_stokes (B : PlaneOneCoefficients)
    (hB : ContDiff ℝ ∞ B) (s₀ s₁ : ℝ) (hs : s₀≤s₁)
    (hseam : ∀ s, nativePlaneCoefficient B domainS (s,1)=nativePlaneCoefficient B domainS (s,0)) :
    (∫ z in (Ioc s₀ s₁ ×ˢ Ioc (0:ℝ) 1),
       Form.eval₂ (Form.exteriorDerivative B) z domainS domainT ∂(volume.prod volume)) =
      ∫ t in (0:ℝ)..1,
        nativePlaneCoefficient B domainT (s₁,t)-nativePlaneCoefficient B domainT (s₀,t) := by
  rw [actual_plane_rectangle_stokes B hB s₀ s₁ 0 1 hs zero_le_one]
  simp_rw [hseam,sub_self,intervalIntegral.integral_zero,sub_zero]

#print axioms actual_plane_exterior_pair_eq_partial_difference
#print axioms actual_plane_rectangle_stokes
#print axioms actual_plane_period_strip_stokes
end CannasHarness.Smooth.Ch11HoferEnergy
