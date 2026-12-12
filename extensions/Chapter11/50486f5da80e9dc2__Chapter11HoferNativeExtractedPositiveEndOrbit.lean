import CannasHarness.Chapter11HoferNativeSliceC1Extraction
import CannasHarness.Chapter11HoferNativeGivenEndActionReebOrbit

/-! A real finite-energy sequence is selected before native Ascoli.
The same late times have vanishing horizontal energy and converge
to the true C¹ tangent lift. Compact tangent control supplies the
action domination. No asymptotic curve or period is an input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter Function MeasureTheory Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeAscoli
open Ch11HoferEnergy Ch11HoferHalfStrip Ch11HoferSliceLimit
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] [MetricSpace B]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

/-- Conditional genuine asymptotic extraction: if late actual
tangent slices have common compact range and equicontinuity, finite
Hofer energy and upward escape produce an actual subsequential C¹
limit and a normalized nonconstant periodic Reeb trajectory whose
period is the exact limiting contact action. There is no given
target convergence, longitudinal-speed sign, or domination input. -/
theorem actual_finite_hofer_positive_end_native_C1_extraction_and_reeb_orbit
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ2 : ∀ (p : M) (w : E), Form.eval₁ α p w=0 → J p (J p w)= -w)
    (hPos : ∀ p w, Form.eval₁ α p w=0 → w≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hQ : Continuous (nativeVerticalHorizontalQuadratic α R J))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ, ∃ s>1,C<nativeHalfLongitudinalMean F.a s)
    (b : TB ≃ₜ B) (K : Set B) (hK : IsCompact K) (s₀ : ℝ)
    (hRange : ∀ s>s₀, ∀ t : WideNativeSliceTime,
      b (nativeSliceUnitVelocity (E:=E) F.u s t)∈K)
    (hEqui : Equicontinuous (fun (s : ↥(Ioi s₀)) (t : WideNativeSliceTime)=>
      b (nativeSliceUnitVelocity (E:=E) F.u s t))) :
    ∃ (L : ℝ) (time : ℕ→ℝ) (γ η : ℝ→M),
      0<L ∧ (∀ n,0<time n) ∧ Tendsto time atTop atTop ∧ ContMDiff IR IE 1 γ ∧
      TendstoUniformlyOn (fun n t=>b (nativeSliceUnitVelocity (E:=E) F.u (time n) t))
        (fun t=>b (nativeCurveUnitVelocity (E:=E) γ t)) atTop (Icc (0:ℝ) 1) ∧
      Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      L=(∫ t in (0:ℝ)..1,nativeCurveLongitudinalSpeed α γ t) ∧
      IsMIntegralCurve (I:=IE) η R.atPoint ∧ Function.Periodic η L ∧
      η 0=γ 0 ∧ (∃ t,η t≠η 0) ∧
      ∀ t∈Icc (0:ℝ) 1, γ t=η (∫ x in (0:ℝ)..t,nativeCurveLongitudinalSpeed α γ x) := by
  have hJ (p : M) (w : E) (hw : Form.eval₁ α p w=0) :
      0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w) := by
    by_cases hz : w=0
    · subst w
      change 0≤(Form.exteriorDerivative α p) ![0,J p 0]
      rw [(Form.exteriorDerivative α p).map_coord_zero 0 rfl]
    · exact (hPos p w hw hz).le
  obtain ⟨L,hL,hAction,_⟩ := actual_finite_hofer_halfStrip_positive_mean_end_has_positive_action
    α hα R hR J F hJ hSeam hE hEscape
  obtain ⟨s,hs,hsn,hZero,_⟩ := (actual_finite_hofer_halfStrip_tails_and_common_slices α hα R hR J F
    unitHoferCutoff hE).2.2.2.2
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually (eventually_gt_atTop s₀))
  let k : ℕ→ℕ := fun n=>N+n
  have hk : StrictMono k := fun _ _ hn=>Nat.add_lt_add_left hn N
  let r := s∘k
  have hr0 (n : ℕ) : 0<r n := (Nat.cast_nonneg (k n)).trans_lt (hsn (k n))
  have hr (n : ℕ) : s₀<r n := hN (k n) (by dsimp [k]; omega)
  have hEqui' : Equicontinuous (fun (n : ℕ) (t : WideNativeSliceTime)=>
      b (nativeSliceUnitVelocity (E:=E) F.u (r n) t)) :=
    hEqui.comp (fun n=>⟨r n,hr n⟩)
  obtain ⟨φ,γ,hφ,hγ,_hγK,hU⟩ := actual_hofer_slice_native_C1_subsequence
    α R J F r hr0 b K hK (fun n t=>hRange (r n) (hr n) t) hEqui'
  let time := r∘φ
  have htPos (n : ℕ) : 0<time n := hr0 (φ n)
  have htLim : Tendsto time atTop atTop := (hs.comp hk.tendsto_atTop).comp hφ.tendsto_atTop
  have hZ : Tendsto (fun n=>nativeHalfSliceIntegral (nativeHalfHorizontalDensity α R J F.u)
      (time n)) atTop (𝓝 0) := (hZero.comp hk.tendsto_atTop).comp hφ.tendsto_atTop
  have hTv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      Tendsto (fun n=>nativeSliceUnitVelocity (E:=E) F.u (time n) t)
        atTop (𝓝 (nativeCurveUnitVelocity (E:=E) γ t)) := by
    have h := b.symm.continuous.continuousAt.tendsto.comp (hU.tendsto_at ht)
    change Tendsto (fun n=>b.symm (b (nativeSliceUnitVelocity (E:=E) F.u (time n) t)))
      atTop (𝓝 (b.symm (b (nativeCurveUnitVelocity (E:=E) γ t)))) at h
    simpa only [b.symm_apply_apply] using h
  let Q : B→ℝ := fun y=>‖nativeContactEvaluation α (b.symm y)‖
  have hQc : Continuous Q := ((actual_native_contact_evaluation_continuous α hα).comp b.symm.continuous).norm
  let t₀ : WideNativeSliceTime := ⟨0,by constructor <;> norm_num⟩
  have hNe : K.Nonempty := ⟨_,hRange (r 0) (hr 0) t₀⟩
  obtain ⟨q,_,hMax⟩ := hK.exists_isMaxOn hNe hQc.continuousOn
  let bound : ℝ→ℝ := fun _=>Q q
  have hBi : IntervalIntegrable bound volume (0:ℝ) 1 := intervalIntegrable_const
  have hBound : ∀ᶠ n in atTop, ∀ t∈Icc (0:ℝ) 1,
      ‖nativeContactEvaluation α (nativeSliceUnitVelocity F.u (time n) t)‖≤bound t := by
    apply Eventually.of_forall
    intro n t ht
    let t' : WideNativeSliceTime := ⟨t,⟨(by norm_num : (-1:ℝ)≤0).trans ht.1,ht.2.trans (by norm_num)⟩⟩
    have hm := hMax (hRange (time n) (hr (φ n)) t')
    change Q (b (nativeSliceUnitVelocity (E:=E) F.u (time n) t))≤Q q at hm
    simpa only [Q,b.symm_apply_apply] using hm
  obtain ⟨hLid,η,hη,hPer,hη0,hNC,hRec⟩ := actual_given_hofer_slices_signed_action_identifies_reeb_clock
    α hα R hR J F hJ2 hPos hQ time htPos (fun n=>hSeam _ (htPos n)) hZ γ hγ hTv
    bound hBi hBound L (hAction.comp htLim)
  exact ⟨L,time,γ,η,hL,htPos,htLim,hγ,hU,hAction,hLid,hη,hPer,hη0,hNC,hRec⟩

#print axioms actual_finite_hofer_positive_end_native_C1_extraction_and_reeb_orbit
end CannasHarness.Smooth.Ch11HoferNativeAscoli
