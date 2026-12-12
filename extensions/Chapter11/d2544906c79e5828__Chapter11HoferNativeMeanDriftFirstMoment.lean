import CannasHarness.Chapter11HoferHorizontalTailFirstMoment

/-! Exact criterion for the finite longitudinal mean intercept.
Finite horizontal first moment gives the precisely measured finite
intercept; infinite first moment forces downward divergence after
subtracting the true action slope. Neither case is assumed as fact
from unweighted finite Hofer energy. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2450000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel

/-- Actual nonnegative interval-window exhaustion at every real
upper endpoint, using a cofinal countable exhaustion only to
identify the supremum. -/
theorem actual_real_positive_windows_tendsto_full_lintegral
    (g : ℝ→ℝ≥0∞) (r : ℝ) :
    Tendsto (fun s : ℝ=>∫⁻ q in Ioc r s,g q) atTop (𝓝 (∫⁻ q in Ioi r,g q)) := by
  let X := fun s : ℝ=>∫⁻ q in Ioc r s,g q
  have hX : Monotone X := fun _ _ hst=>lintegral_mono_set (Ioc_subset_Ioc le_rfl hst)
  let W := fun n : ℕ=>Ioc r (r+n)
  have hW : Monotone W := fun _ _ hn=>Ioc_subset_Ioc le_rfl (add_le_add le_rfl (Nat.cast_le.mpr hn))
  have hU : (⋃ n,W n)=Ioi r := by
    apply le_antisymm
    · exact iUnion_subset (fun _ _ hx=>hx.1)
    · intro q hq
      obtain ⟨n,hn⟩ := exists_nat_gt (q-r)
      exact mem_iUnion.mpr ⟨n,⟨hq,by change q≤r+(n:ℝ); linarith⟩⟩
  have hSup : (⨆ s : ℝ,X s)=(∫⁻ q in Ioi r,g q) := by
    refine le_antisymm (iSup_le (fun s=>lintegral_mono_set (show Ioc r s⊆Ioi r from fun _ h=>h.1))) ?_
    rw [←hU,setLIntegral_iUnion_of_directed _ hW.directed_le]
    exact iSup_le (fun n=>le_iSup X (r+n))
  rw [←hSup]
  exact tendsto_atTop_iSup hX

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The first moment of the actual horizontal density determines the
whole renormalized mean drift. A finite moment produces the exact
asymptotic intercept; an infinite one makes the same renormalized
mean tend to minus infinity. This is not an oscillation/jet bound. -/
theorem actual_finite_hofer_renormalized_mean_first_moment_dichotomy
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (r : ℝ) (hr : 0<r) :
    let m := nativeHalfLongitudinalMean F.a
    let moment := nativeHoferHorizontalFirstMoment (nativeHalfHorizontalDensity α R J F.u) r
    ∃ L : ℝ, Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      (moment<(∞ : ℝ≥0∞) →
        Tendsto (fun s : ℝ=>m s-L*s) atTop (𝓝 (m r-L*r-moment.toReal))) ∧
      (moment=(∞ : ℝ≥0∞) → Tendsto (fun s : ℝ=>m s-L*s) atTop atBot) := by
  let m := nativeHalfLongitudinalMean F.a
  let H := nativeHalfHorizontalDensity α R J F.u
  let T := nativeHoferHorizontalTail H
  let moment := nativeHoferHorizontalFirstMoment H r
  let X := fun s : ℝ=>∫⁻ q in Ioc r s,T q
  have hHc : ContinuousOn H hoferOpenHalfPlane := by
    have hc := (nativeCylinderPartial_smoothOn_halfPlane (nativeCylinderPartial F.a domainS)
      (nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainS) domainS).add
      (nativeCylinderPartial_smoothOn_halfPlane (nativeCylinderPartial F.a domainT)
        (nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainT) domainT)
    exact hc.continuousOn.congr (fun z hz=>
      (actual_hofer_longitudinal_poisson_eq_horizontal_density α hα R hR J F z hz).symm)
  have hMean := actual_finite_hofer_mean_drift_and_tail_loss α hα R hR J F hJ hSeam hE
  obtain ⟨L,hL,_,_,hLoss⟩ := hMean
  have hXLim : Tendsto X atTop (𝓝 moment) := by
    change Tendsto X atTop (𝓝 (nativeHoferHorizontalFirstMoment H r))
    rw [←actual_halfStrip_integrated_horizontal_tail_eq_first_moment H hHc r hr.le]
    exact actual_real_positive_windows_tendsto_full_lintegral T r
  have hTot : T 0<(∞ : ℝ≥0∞) :=
    (actual_finite_hofer_halfStrip_tails_and_common_slices α hα R hR J F unitHoferCutoff hE).1
  have hTAnti : Antitone T := nativeHoferHorizontalTail_antitone H
  have hTFin (q : ℝ) (hq : 0≤q) : T q<(∞ : ℝ≥0∞) := (hTAnti hq).trans_lt hTot
  have hXFin (s : ℝ) : X s<(∞ : ℝ≥0∞) := by
    have hB :
        X s≤∫⁻ _ in Ioc r s,T r :=
      setLIntegral_mono' measurableSet_Ioc (fun q hq=>hTAnti hq.1.le)
    rw [setLIntegral_const,Real.volume_Ioc] at hB
    exact hB.trans_lt (ENNReal.mul_lt_top (hTFin r hr.le) ENNReal.ofReal_lt_top)
  have hCut (s : ℝ) (hs : r≤s) :
      (∫ q in r..s,(T q).toReal)=(X s).toReal := by
    rw [intervalIntegral.integral_of_le hs]
    have hN : 0≤ᵐ[(volume : Measure ℝ).restrict (Ioc r s)] (fun q=>(T q).toReal) :=
      Eventually.of_forall (fun _=>ENNReal.toReal_nonneg)
    have hM : AEStronglyMeasurable (fun q=>(T q).toReal) (volume.restrict (Ioc r s)) :=
      (ENNReal.measurable_toReal.comp hTAnti.measurable).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae hN hM]
    apply congrArg ENNReal.toReal
    exact setLIntegral_congr_fun measurableSet_Ioc (fun q hq=>
      ENNReal.ofReal_toReal (hTFin q (hr.trans hq.1).le).ne)
  have he : (fun s : ℝ=>m s-L*s)=ᶠ[atTop](fun s=>m r-L*r-(X s).toReal) := by
    filter_upwards [eventually_ge_atTop r] with s hs
    have h := (hLoss r hr s hs).1
    change (m r-L*r)-(m s-L*s)=(∫ q in r..s,(T q).toReal) at h
    rw [hCut s hs] at h
    linarith
  refine ⟨L,hL,?_,?_⟩
  · intro hFin
    have hReal : Tendsto (fun s=>(X s).toReal) atTop (𝓝 moment.toReal) :=
      (ENNReal.tendsto_toReal hFin.ne).comp hXLim
    exact ((tendsto_const_nhds (x:=m r-L*r)).sub hReal).congr' he.symm
  · intro hInf
    apply tendsto_atBot.2
    intro b
    let C := max 0 (m r-L*r-b)
    have hC : 0≤C := le_max_left _ _
    have hCL : m r-L*r-b≤C := le_max_right _ _
    have hInf' : moment=(∞ : ℝ≥0∞) := hInf
    have hMomentLt : ENNReal.ofReal C<moment := by
      rw [hInf']
      exact ENNReal.ofReal_lt_top
    have hEve : ∀ᶠ s in atTop, ENNReal.ofReal C<X s :=
      hXLim.eventually (Ioi_mem_nhds hMomentLt)
    filter_upwards [he,hEve] with s hs hX
    have hLt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hXFin s).ne).mpr hX
    rw [ENNReal.toReal_ofReal hC] at hLt
    linarith

#print axioms actual_real_positive_windows_tendsto_full_lintegral
#print axioms actual_finite_hofer_renormalized_mean_first_moment_dichotomy
end CannasHarness.Smooth.Ch11HoferEnergy
