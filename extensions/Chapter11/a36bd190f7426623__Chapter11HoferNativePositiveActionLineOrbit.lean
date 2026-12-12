import CannasHarness.Chapter11HoferNativePositiveActionSelectedSpeed
import CannasHarness.Chapter11HoferNativeStrictPositiveEndPeriodicOrbit

/-! Actual periodic Reeb trajectory from one positive signed
slice action on a given finite-energy half-cylinder. The proof
uses endpoint defect only, not assumed or proved uniform escape
of the original real coordinate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5300000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory Manifold Bundle Topology
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip Ch27NativeCompactFlow Ch30ActualCircleCoupling
local notation "P" => CylinderModel
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.prod IE IR
local notation "TB" => TangentBundle IE M

/-- A vanishing scalar observed endpoint defect forces a true
flow return on a compact target, even without convergence of
whole curves. -/
theorem actual_reeb_native_orbit_of_vanishing_observed_endpoint_defect
    [FirstCountableTopology M] {V : Type*} [NormedAddCommGroup V]
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (Φ : ActualNativeCompleteFlow R) (j : M→V) (hj : Continuous j) (hInj : Function.Injective j)
    (L : ℝ) (x : ℕ→M) (hDef : Tendsto (fun n=>‖j (Φ.eval (x n,-L))-j (x n)‖) atTop (𝓝 0)) :
    ∃ η : ℝ→M,IsMIntegralCurve (I:=IE) η R.atPoint ∧ Function.Periodic η L ∧ (∃ t,η t≠η 0) := by
  obtain ⟨p,k,hk,hx⟩ := CompactSpace.tendsto_subseq x
  have hC : Continuous (fun p : M=>‖j (Φ.eval (p,-L))-j p‖) :=
    ((hj.comp (Φ.joint.comp (continuous_id.prodMk continuous_const))).sub hj).norm
  have hP0 := hDef.comp hk.tendsto_atTop
  have hP1 := hC.continuousAt.tendsto.comp hx
  have hN : ‖j (Φ.eval (p,-L))-j p‖=0 := tendsto_nhds_unique hP1 hP0
  have hFix : Φ.eval (p,-L)=p := hInj (sub_eq_zero.mp (norm_eq_zero.mp hN))
  have hReturn : Φ.eval (p,L)=p := by
    calc
      _=Φ.eval (Φ.eval (p,-L),L):=congrArg (fun q=>Φ.eval (q,L)) hFix.symm
      _=Φ.eval (p,L+ -L):=(Φ.time_add _ _ _).symm
      _=_:=by rw [add_neg_cancel,Φ.zero]
  let η := fun t : ℝ=>Φ.eval (p,t)
  refine ⟨η,Φ.derivative p,(fun t=>by change Φ.eval (p,t+L)=Φ.eval (p,t); rw [Φ.time_add,hReturn]),?_⟩
  by_contra! hFlat
  have hF : η=(fun _ : ℝ=>p) := funext (fun t=>(hFlat t).trans (Φ.zero p))
  let A : ℝ→L[ℝ]E := mfderiv IR IE η 0
  let I : ℝ→L[ℝ]ℝ := 1
  have hDA : A=I.smulRight (show E from R.atPoint (η 0)) := (Φ.derivative p 0).mfderiv
  have hA0 : A=0 := by
    change (show ℝ→L[ℝ]E from mfderiv IR IE η 0)=0
    rw [hF]
    exact (hasMFDerivAt_const _ _).mfderiv
  have h := congrArg (fun T : ℝ→L[ℝ]E=>T 1) (hDA.symm.trans hA0)
  have h0 : (show E from R.atPoint (η 0))=0 := by
    simpa only [ContinuousLinearMap.smulRight_apply,show I 1=1 from rfl,one_smul,zero_apply] using h
  have hαR := (hR (η 0)).1
  change Form.eval₁ α (η 0) (show E from R.atPoint (η 0))=1 at hαR
  rw [h0] at hαR
  change α (η 0) (![0] : Fin 1→E)=1 at hαR
  rw [(α (η 0)).map_coord_zero 0 rfl] at hαR
  exact zero_ne_one hαR

/-- Strict positive native J and a genuine finite-energy cylinder
with a single positive signed action row produce a nonconstant
orbit of exactly the limiting action period. No uniform escape,
asymptotic jet, observation, or flow is supplied. -/
theorem actual_finite_hofer_strict_J_one_positive_action_row_exact_orbit
    [FiniteDimensional ℝ E]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    (hJPos : ∀ (p : M) (v : E),Form.eval₁ α p v=0→v≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (F : NativeHalfStripCRMap α R (fun p v=>J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (r₀ : ℝ) (hr₀ : 0<r₀) (hPos : 0<nativeHalfSliceAction α F.u r₀) :
    ∃ (L : ℝ) (η : ℝ→M),0<L ∧ nativeHalfSliceAction α F.u r₀≤L ∧
      Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      IsMIntegralCurve (I:=IE) η R.atPoint ∧ Function.Periodic η L ∧ (∃ t,η t≠η 0) := by
  let Jv := fun (p : M) (v : E)=>J p v
  let H := nativeHalfHorizontalDensity α R Jv F.u
  have hJN := native_horizontal_strict_J_nonnegative α J hJPos
  obtain ⟨L,s,hL,hAct,hs0,_,hVel,hSqrt⟩ :=
    actual_finite_hofer_one_positive_action_row_selected_speed α hα R hR Jv F hJN hSeam hPer hE r₀ hr₀ hPos
  have hLp : 0<L := hPos.trans_le hL
  obtain ⟨k,j,hj,hjEmb,_⟩ := native_compact_Whitney_observation (E:=E) (M:=M)
  letI : FirstCountableTopology M := hjEmb.isEmbedding.firstCountableTopology
  let V := EuclideanSpace ℝ (Fin k)
  let IV := 𝓘(ℝ,V)
  have hK : IsCompact (closure {p : M | R.atPoint p≠0}) :=
    (isCompact_univ : IsCompact (univ : Set M)).of_isClosed_subset isClosed_closure (subset_univ _)
  obtain ⟨Φ,hΦ⟩ := actual_native_smooth_compactly_supported_complete_flow R hK
  obtain ⟨C,hC,hB⟩ := native_observed_reeb_end_bounds_of_compact_strict_J α hα R hR J hJC hJPos F Φ hΦ j hj L hLp
  let γ := fun n=>nativeObservedInverseReebRow R Φ j F.u L (s n)
  let a := fun n t=>|nativeCylinderPartial F.a domainS (s n,t)-L|
  let b := fun n t=>Real.sqrt (H (s n,t))
  have hHC : ContinuousOn H hoferOpenHalfPlane :=
    (native_cylinder_laplacian_smoothOn F.a F.smooth_a).continuousOn.congr
      (fun z hz=>(actual_hofer_longitudinal_poisson_eq_horizontal_density α hα R hR Jv F z hz).symm)
  have haC (n : ℕ) : Continuous (a n) :=
    (((nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainS).continuousOn.sub continuousOn_const).abs).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _=>⟨hs0 n,mem_univ _⟩)
  have hbC (n : ℕ) : Continuous (b n) := Real.continuous_sqrt.comp (hHC.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _=>⟨hs0 n,mem_univ _⟩))
  have hγD (n : ℕ) : ContDiff ℝ ∞ (γ n) :=
    native_observed_inverse_reeb_row_smooth R Φ hΦ j hj F.u F.smooth_u L (s n) (hs0 n)
  have hγC (n : ℕ) : Continuous (deriv (γ n)) := (hγD n).continuous_deriv (by simp)
  have hNorm (n : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖deriv (γ n) t‖≤C*(b n t+a n t) := by
    let p := F.u (s n,t)
    let X : E := R.atPoint p
    let D : (E×ℝ)→L[ℝ]V := mfderiv IT IV (j∘Φ.eval) (p,-L*t)
    let ξ := native_half_angular_contact_error α R F.u (s n) t
    let e := nativeCylinderPartial F.a domainS (s n,t)-L
    have hD : deriv (γ n) t=D (ξ,0)+e • D (X,0) :=
      (actual_hofer_inverse_flow_observation_velocity α R Jv F Φ hΦ j hj (s n) t L (hs0 n)).deriv
    have h1 : ‖D (ξ,0)‖≤C*b n t := (hB (s n) (hs0 n) t ht).1
    have h2 : ‖D (X,0)‖≤C := (hB (s n) (hs0 n) t ht).2
    rw [hD]
    calc
      _≤‖D (ξ,0)‖+‖e • D (X,0)‖:=norm_add_le _ _
      _≤C*b n t + |e| * C := by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _=_:=by change C*b n t+a n t*C=C*(b n t+a n t); ring
  let x := fun n=>F.u (s n,0)
  let U := fun n=>C*((∫ t in (0:ℝ)..1,b n t)+(∫ t in (0:ℝ)..1,a n t))
  have hUp : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun n=>∫ t in (0:ℝ)..1,a n t) atTop (𝓝 0) := hVel
    have h2 : Tendsto (fun n=>∫ t in (0:ℝ)..1,b n t) atTop (𝓝 0) := hSqrt
    simpa only [add_zero,mul_zero] using (h2.add h1).const_mul C
  have hD (n : ℕ) : ‖j (Φ.eval (x n,-L))-j (x n)‖≤U n := by
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _=>((hγD n).differentiable (by simp) t).hasDerivAt)
      ((hγC n).intervalIntegrable (μ:=volume) (0:ℝ) 1)
    have hNL := intervalIntegral.norm_integral_le_integral_norm (f:=deriv (γ n)) (μ:=volume) zero_le_one
    rw [hInt] at hNL
    have hStart : γ n 0=j (x n) := by
      change j (Φ.eval (F.u (s n,0),-L*0))=_
      rw [mul_zero,Φ.zero]
    have hEnd : γ n 1=j (Φ.eval (x n,-L)) := by
      change j (Φ.eval (F.u (s n,1),-L*1))=_
      rw [mul_one,hSeam (s n) (hs0 n)]
    rw [hStart,hEnd] at hNL
    have h := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
      ((hγC n).norm.intervalIntegrable _ _) (((hbC n).add (haC n)).const_mul C |>.intervalIntegrable _ _) (hNorm n)
    rw [intervalIntegral.integral_const_mul] at h
    simp only [Pi.add_apply] at h
    rw [intervalIntegral.integral_add ((hbC n).intervalIntegrable _ _) ((haC n).intervalIntegrable _ _)] at h
    exact hNL.trans h
  have hDef : Tendsto (fun n=>‖j (Φ.eval (x n,-L))-j (x n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp (fun _=>norm_nonneg _) hD
  obtain ⟨η,hη,hP,hNon⟩ := actual_reeb_native_orbit_of_vanishing_observed_endpoint_defect
    α R hR Φ j hj.continuous hjEmb.isEmbedding.injective L x hDef
  exact ⟨L,η,hLp,hL,hAct,hη,hP,hNon⟩

#print axioms actual_reeb_native_orbit_of_vanishing_observed_endpoint_defect
#print axioms actual_finite_hofer_strict_J_one_positive_action_row_exact_orbit
end CannasHarness.Smooth.Ch11HoferEnergy
