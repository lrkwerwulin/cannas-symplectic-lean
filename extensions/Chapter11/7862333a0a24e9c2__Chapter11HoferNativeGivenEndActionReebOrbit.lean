import CannasHarness.Chapter11HoferNativeSignedReebClock
import CannasHarness.Chapter11HoferNativeTangentContactEvaluation
import CannasHarness.Chapter11HoferNativePositiveEndAction

/-! An actual positive signed action, not pointwise positive speed,
determines the period of a given C¹ limit. Target convergence itself
and domination are not inferred from finite Hofer energy. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter Function Manifold MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferSliceLimit
open Ch11HoferEnergy Ch11HoferHalfStrip
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

variable [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]

/-- A given vanishing-horizontal-energy slice sequence converging in
the genuine C¹ tangent data yields a Reeb orbit whose period is the
given signed action limit, so a positive value is a positive period.
The limiting pointwise speed
may vanish or change sign. -/
theorem actual_given_hofer_slices_signed_action_identifies_reeb_clock
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ2 : ∀ (p : M) (w : E), Form.eval₁ α p w=0 → J p (J p w)= -w)
    (hPos : ∀ p w, Form.eval₁ α p w=0 → w≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hQ : Continuous (nativeVerticalHorizontalQuadratic α R J))
    (s : ℕ→ℝ) (hs : ∀ n,0<s n) (hSeam : ∀ n,F.u (s n,1)=F.u (s n,0))
    (hZero : Tendsto (fun n=>nativeHalfSliceIntegral (nativeHalfHorizontalDensity α R J F.u)
      (s n)) atTop (𝓝 0))
    (γ : ℝ→M) (hγ : ContMDiff IR IE 1 γ)
    (hLim : ∀ t∈Icc (0:ℝ) 1, Tendsto (fun n=>nativeSliceUnitVelocity (E:=E) F.u (s n) t)
      atTop (𝓝 (nativeCurveUnitVelocity (E:=E) γ t)))
    (bound : ℝ→ℝ) (hBoundI : IntervalIntegrable bound volume (0:ℝ) 1)
    (hBound : ∀ᶠ n in atTop, ∀ t∈Icc (0:ℝ) 1,
      ‖nativeContactEvaluation α (nativeSliceUnitVelocity F.u (s n) t)‖≤bound t)
    (L : ℝ) (hAction : Tendsto (fun n=>nativeHalfSliceAction α F.u (s n)) atTop (𝓝 L)) :
    L=(∫ t in (0:ℝ)..1, nativeCurveLongitudinalSpeed α γ t) ∧
      ∃ η : ℝ→M, IsMIntegralCurve (I:=IE) η R.atPoint ∧ Function.Periodic η L ∧
        η 0=γ 0 ∧ (∃ t,η t≠η 0) ∧
        ∀ t∈Icc (0:ℝ) 1, γ t=η (∫ x in (0:ℝ)..t,nativeCurveLongitudinalSpeed α γ x) := by
  have hP : Continuous (fun v : TangentBundle IE M=>v.proj) :=
    FiberBundle.continuous_proj E (TangentSpace IE)
  have hBase (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      Tendsto (fun n=>F.u (s n,t)) atTop (𝓝 (γ t)) :=
    hP.continuousAt.tendsto.comp (hLim t ht)
  have hSeam' : γ 1=γ 0 := tendsto_nhds_unique (hBase 1 (by simp))
    ((hBase 0 (by simp)).congr' (Eventually.of_forall (fun n=>(hSeam n).symm)))
  have hL' := actual_native_slice_action_converges_to_limit_speed_integral α hα R J F s hs γ
    hLim bound hBoundI hBound
  have hIdent := tendsto_nhds_unique hAction hL'
  have hV := actual_zero_horizontal_slice_limit_reeb_tangent α hα R hR J F hJ2 hPos hQ
    s hs hZero γ hγ hLim
  obtain ⟨η,hη,hηT,hη0,hRec⟩ := actual_closed_signed_speed_curve_reparametrizes R γ hγ
    hSeam' (nativeCurveLongitudinalSpeed α γ)
    (actual_native_curve_speed_continuous α hα γ hγ).continuousOn hV
  refine ⟨hIdent,η,hη,?_,hη0,actual_normalized_reeb_curve_not_constant α R hR η hη,hRec⟩
  rw [hIdent]
  exact hηT

/-- Conditional asymptotic extraction in the actual finite-energy
positive-end case: longitudinal escape establishes positive action;
genuine supplied C¹ convergence and domination identify that value
as the nonzero period. Pointwise sign of the limiting speed is not
an input. Compactness yielding the supplied convergence is not claimed. -/
theorem actual_finite_hofer_escaping_end_given_C1_limit_period_eq_action
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ2 : ∀ (p : M) (w : E), Form.eval₁ α p w=0 → J p (J p w)= -w)
    (hPos : ∀ p w, Form.eval₁ α p w=0 → w≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hQ : Continuous (nativeVerticalHorizontalQuadratic α R J))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ, ∃ s>1,C<nativeHalfLongitudinalMean F.a s)
    (γ : ℝ→M) (hγ : ContMDiff IR IE 1 γ)
    (hLim : ∀ t∈Icc (0:ℝ) 1, Tendsto (fun s : ℝ=>nativeSliceUnitVelocity (E:=E) F.u s t)
      atTop (𝓝 (nativeCurveUnitVelocity (E:=E) γ t)))
    (bound : ℝ→ℝ) (hBoundI : IntervalIntegrable bound volume (0:ℝ) 1)
    (hBound : ∀ᶠ s in atTop, ∀ t∈Icc (0:ℝ) 1,
      ‖nativeContactEvaluation α (nativeSliceUnitVelocity F.u s t)‖≤bound t) :
    ∃ L : ℝ, 0<L ∧ Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      L=(∫ t in (0:ℝ)..1, nativeCurveLongitudinalSpeed α γ t) ∧
      ∃ η : ℝ→M, IsMIntegralCurve (I:=IE) η R.atPoint ∧ Function.Periodic η L ∧
        η 0=γ 0 ∧ (∃ t,η t≠η 0) ∧
        ∀ t∈Icc (0:ℝ) 1, γ t=η (∫ x in (0:ℝ)..t,nativeCurveLongitudinalSpeed α γ x) := by
  have hJ (p : M) (w : E) (hw : Form.eval₁ α p w=0) :
      0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w) := by
    by_cases h0 : w=0
    · subst w
      change 0 ≤ (Form.exteriorDerivative α p) ![0,J p 0]
      rw [(Form.exteriorDerivative α p).map_coord_zero 0 rfl]
    · exact (hPos p w hw h0).le
  obtain ⟨L,hL,hA,_⟩ := actual_finite_hofer_halfStrip_positive_mean_end_has_positive_action
    α hα R hR J F hJ hSeam hE hEscape
  obtain ⟨s,hS,hs,hZero,_⟩ := (actual_finite_hofer_halfStrip_tails_and_common_slices α hα R hR J F
    unitHoferCutoff hE).2.2.2.2
  have hs0 (n : ℕ) : 0<s n := (Nat.cast_nonneg n).trans_lt (hs n)
  exact ⟨L,hL,hA,actual_given_hofer_slices_signed_action_identifies_reeb_clock α hα R hR J F
    hJ2 hPos hQ s hs0 (fun n=>hSeam _ (hs0 n)) hZero γ hγ
    (fun t ht=>(hLim t ht).comp hS) bound hBoundI (hS.eventually hBound)
    L (hA.comp hS)⟩

#print axioms actual_given_hofer_slices_signed_action_identifies_reeb_clock
#print axioms actual_finite_hofer_escaping_end_given_C1_limit_period_eq_action
end CannasHarness.Smooth.Ch11HoferSliceLimit
