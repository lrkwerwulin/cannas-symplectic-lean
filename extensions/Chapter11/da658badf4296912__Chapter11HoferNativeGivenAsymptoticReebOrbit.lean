import CannasHarness.Chapter11HoferNativeReebTimeChange
import CannasHarness.Chapter11HoferNativeSliceLimitTangent

/-! A given nonzero longitudinal C¹ limit of closed translated
slices yields its original normalized periodic Reeb curve.
This theorem does not produce the C¹ limit or its positive speed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter Function Manifold MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferSliceLimit
open Ch11HoferEnergy Ch11HoferHalfStrip
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- A normalized true native Reeb curve cannot be constant. -/
theorem actual_normalized_reeb_curve_not_constant
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (η : ℝ→M) (hη : IsMIntegralCurve (I:=IE) η R.atPoint) : ∃ t, η t≠η 0 := by
  by_contra! h
  have hEq : η= (fun _ : ℝ=>η 0) := funext h
  let X : E := R.atPoint (η 0)
  let D : ℝ→L[ℝ]E := mfderiv IR IE η 0
  let L : ℝ→L[ℝ]ℝ := 1
  have hD : D=L.smulRight X := (hη 0).mfderiv
  have hDz : D=0 := by
    change (show ℝ→L[ℝ]E from mfderiv IR IE η 0)=0
    rw [hEq,mfderiv_const]
    rfl
  have hx : X=0 := by
    have he := congrArg (fun A : ℝ→L[ℝ]E=>A 1) (hD.symm.trans hDz)
    simpa only [ContinuousLinearMap.smulRight_apply,
      show L 1=1 from rfl,one_smul,zero_apply] using he
  let B : E [⋀^Fin 1]→L[ℝ]ℝ := α (η 0)
  have hOne : B ![X]=1 := (hR (η 0)).1
  have hZ : B ![0]=0 := B.map_coord_zero 0 rfl
  rw [hx,hZ] at hOne
  exact zero_ne_one hOne

variable [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]

/-- Already given tangent-bundle convergence on the unit slice,
already vanishing horizontal energy, strict horizontal positivity,
and strictly positive actual longitudinal speed give a normalized
periodic orbit obtained from that very limit by the actual clock. -/
theorem actual_given_C1_hofer_slice_limit_yields_periodic_reeb
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ2 : ∀ (p : M) (w : E), Form.eval₁ α p w=0 → J p (J p w)= -w)
    (hPos : ∀ p w, Form.eval₁ α p w=0 → w≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hQ : Continuous (nativeVerticalHorizontalQuadratic α R J))
    (s : ℕ→ℝ) (hs : ∀ n, 0<s n) (hSeam : ∀ n, F.u (s n,1)=F.u (s n,0))
    (hZero : Tendsto (fun n=>nativeHalfSliceIntegral (nativeHalfHorizontalDensity α R J F.u)
      (s n)) atTop (𝓝 0))
    (γ : ℝ→M) (hγ : ContMDiff IR IE 1 γ)
    (hLim : ∀ t∈Icc (0:ℝ) 1, Tendsto (fun n=>nativeSliceUnitVelocity (E:=E) F.u (s n) t)
      atTop (𝓝 (nativeCurveUnitVelocity (E:=E) γ t)))
    (hSpeedC : ContinuousOn (nativeCurveLongitudinalSpeed α γ) (Icc (0:ℝ) 1))
    (hSpeed : ∀ t∈Icc (0:ℝ) 1, 0<nativeCurveLongitudinalSpeed α γ t) :
    ∃ η : ℝ→M, (0 < ∫ t in (0:ℝ)..1, nativeCurveLongitudinalSpeed α γ t) ∧
      IsMIntegralCurve (I:=IE) η R.atPoint ∧
      Function.Periodic η (∫ t in (0:ℝ)..1, nativeCurveLongitudinalSpeed α γ t) ∧
      η 0=γ 0 ∧ (∃ t, η t≠η 0) ∧
      ∀ t∈Icc (0:ℝ) 1, γ t=η (∫ x in (0:ℝ)..t, nativeCurveLongitudinalSpeed α γ x) := by
  have hProj : Continuous (fun v : TangentBundle IE M=>v.proj) :=
    FiberBundle.continuous_proj E (TangentSpace IE)
  have hBase (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      Tendsto (fun n=>F.u (s n,t)) atTop (𝓝 (γ t)) :=
    hProj.continuousAt.tendsto.comp (hLim t ht)
  have hSeamLim : γ 1=γ 0 := tendsto_nhds_unique (hBase 1 (by simp))
    ((hBase 0 (by simp)).congr' (Eventually.of_forall (fun n=>(hSeam n).symm)))
  have hCpt : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  obtain ⟨t,ht,htMin⟩ := hCpt.exists_isMinOn (by exact ⟨0,by simp⟩) hSpeedC
  have hV := actual_zero_horizontal_slice_limit_reeb_tangent α hα R hR J F hJ2 hPos hQ
    s hs hZero γ hγ hLim
  obtain ⟨η,hT,hη,hP,hη0,hEq⟩ := actual_closed_positive_speed_curve_reparametrizes R γ hγ
    hSeamLim (nativeCurveLongitudinalSpeed α γ) hSpeedC
    (nativeCurveLongitudinalSpeed α γ t) (hSpeed t ht)
    (fun x hx=>htMin hx) hV
  exact ⟨η,hT,hη,hP,hη0,actual_normalized_reeb_curve_not_constant α R hR η hη,hEq⟩

/-- A supplied full native C¹ slice limit at +∞, with supplied
strictly positive longitudinal speed, can use the previously
proved finite-energy choice of vanishing slices. This does not
claim that the full limit exists for arbitrary finite-energy data. -/
theorem actual_finite_energy_with_given_C1_end_yields_periodic_reeb
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ2 : ∀ (p : M) (w : E), Form.eval₁ α p w=0 → J p (J p w)= -w)
    (hPos : ∀ p w, Form.eval₁ α p w=0 → w≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hQ : Continuous (nativeVerticalHorizontalQuadratic α R J))
    (hSeam : ∀ s>0, F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (γ : ℝ→M) (hγ : ContMDiff IR IE 1 γ)
    (hLim : ∀ t∈Icc (0:ℝ) 1, Tendsto (fun s : ℝ=>nativeSliceUnitVelocity (E:=E) F.u s t)
      atTop (𝓝 (nativeCurveUnitVelocity (E:=E) γ t)))
    (hSpeedC : ContinuousOn (nativeCurveLongitudinalSpeed α γ) (Icc (0:ℝ) 1))
    (hSpeed : ∀ t∈Icc (0:ℝ) 1, 0<nativeCurveLongitudinalSpeed α γ t) :
    ∃ η : ℝ→M, (0 < ∫ t in (0:ℝ)..1, nativeCurveLongitudinalSpeed α γ t) ∧
      IsMIntegralCurve (I:=IE) η R.atPoint ∧
      Function.Periodic η (∫ t in (0:ℝ)..1, nativeCurveLongitudinalSpeed α γ t) ∧
      η 0=γ 0 ∧ (∃ t, η t≠η 0) ∧
      ∀ t∈Icc (0:ℝ) 1, γ t=η (∫ x in (0:ℝ)..t, nativeCurveLongitudinalSpeed α γ x) := by
  obtain ⟨s,hS,hs,hZero,_⟩ := (actual_finite_hofer_halfStrip_tails_and_common_slices α hα R hR J F
    unitHoferCutoff hE).2.2.2.2
  have hs0 (n : ℕ) : 0<s n := (Nat.cast_nonneg n).trans_lt (hs n)
  exact actual_given_C1_hofer_slice_limit_yields_periodic_reeb α hα R hR J F hJ2 hPos hQ
    s hs0 (fun n=>hSeam _ (hs0 n)) hZero γ hγ (fun t ht=>(hLim t ht).comp hS) hSpeedC hSpeed

#print axioms actual_normalized_reeb_curve_not_constant
#print axioms actual_given_C1_hofer_slice_limit_yields_periodic_reeb
#print axioms actual_finite_energy_with_given_C1_end_yields_periodic_reeb
end CannasHarness.Smooth.Ch11HoferSliceLimit
