import CannasHarness.Chapter11ViterboActualFlatGaugeHamiltonian
import CannasHarness.Chapter11ViterboActualExactEnergyReeb

/-! A nonconstant periodic orbit of the actual flat-inside profile
has a fixed gauge level strictly outside the plateau. Both a positive
radial rescaling and the exact clock rescaling then give a periodic
unit-gauge Hamiltonian trajectory, without requiring a prescribed
energy of the original variational critical point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 380000
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Manifold RealInnerProductSpace NNReal

namespace CannasHarness.Smooth.Ch11ViterboActualFlatGaugeOrbitNormalization
open Ch11ActualStandardS3Radial Ch11ViterboActualR4ComplexStructure
  Ch11ViterboActualExactEnergyReeb Ch11ViterboActualSmoothPeriodicLift
  Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualSphereGauge
  Ch11ViterboActualHomogeneousGaugeGradient Ch11ViterboActualFlatGaugeHamiltonian
  Ch11ViterboActualSmoothPlateauProfile
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "J" => actualViterboStandardJ

theorem actual_viterbo_flat_gauge_periodic_orbit_normalize
    (r : NativeWeinsteinS3→ℝ) (hr : ContMDiff IS IR ∞ r) (hrpos : ∀q,0<r q)
    (a : ℝ) (ha : 0<a) (T : ℝ) (hT : 0<T) (x : ℝ→E₄)
    (hx : ActualViterboHamiltonianCurve (fun v=>J (actualViterboFlatGaugeGradient r a v)) T x)
    (hNon : ∃t∈Icc (0:ℝ) T,x t≠x 0) :
    ∃ (T' : ℝ) (y : ℝ→E₄),0<T' ∧ Periodic y T' ∧ ContDiff ℝ ∞ y ∧
      (∀t,actualViterboSphereGauge r (y t)=1) ∧
      (∀t,HasDerivAt y (J (actualViterboGaugeGradient r (y t))) t) := by
  let g := actualViterboSphereGauge r
  let q := actualViterboGaugeGradient r
  let H := actualViterboFlatGaugeHamiltonian r a
  let p := actualViterboFlatGaugeGradient r a
  have hP : ContDiff ℝ ∞ p := (actual_viterbo_flat_gauge_gradient_good r hrpos hr a).1
  have hZ : ContDiff ℝ ∞ (fun v=>J (p v)) := actualViterboStandardJ.contDiff.comp hP
  obtain ⟨Γ,hΓEq,hΓP,hΓC,hΓD⟩ := actual_viterbo_smooth_real_periodic_extension _ hZ T hT x hx
  have hDE := actual_viterbo_flat_gauge_hamiltonian_hasFDerivAt r hrpos hr a
  have hEC := actual_viterbo_R4_global_energy_conservation H p hDE Γ hΓD
  have hΓNon : ¬∀t,Γ t=Γ 0 := by
    intro hh
    obtain ⟨t,ht,ht'⟩ := hNon
    exact ht' ((hΓEq ht).symm.trans ((hh t).trans (hΓEq (left_mem_Icc.mpr hT.le))))
  let c := g (Γ 0)
  have hc : 1<c := by
    by_contra! hh
    have hC0 : H (Γ 0)=0 := actual_viterbo_flat_profile_zero a hh
    have hZero (t : ℝ) : g (Γ t)≤1 := by
      by_contra! he
      have hp : 0<H (Γ t) := actual_viterbo_flat_profile_pos a ha he
      exact hp.ne' ((hEC t).trans hC0)
    have hDZ (t : ℝ) : HasDerivAt Γ 0 t := by
      have hP0 : p (Γ t)=0 := by
        change (a*actualViterboRamp (g (Γ t)))•q (Γ t)=0
        rw [actual_viterbo_ramp_zero (hZero t),mul_zero,zero_smul]
      have h := hΓD t
      rw [hP0,map_zero] at h
      exact h
    exact hΓNon fun t=>is_const_of_deriv_eq_zero
      (fun s=>(hDZ s).differentiableAt) (fun s=>(hDZ s).deriv) t 0
  have h1 (t : ℝ) : 1<g (Γ t) := by
    by_contra! hh
    have hC : 0<H (Γ 0) := actual_viterbo_flat_profile_pos a ha hc
    have hZ0 : H (Γ t)=0 := actual_viterbo_flat_profile_zero a hh
    exact hC.ne' ((hEC t).symm.trans hZ0)
  have hGC (t : ℝ) : g (Γ t)=c :=
    (actual_viterbo_flat_profile_strict_after a ha).injOn ((h1 t).le) hc.le (hEC t)
  let β := a*actualViterboRamp c
  have hβ : 0<β := mul_pos ha (actual_viterbo_ramp_pos hc)
  let b := (Real.sqrt c)⁻¹
  have hc0 : 0<c := zero_lt_one.trans hc
  have hb : 0<b := inv_pos.mpr (Real.sqrt_pos.mpr hc0)
  have hbc : b^2*c=1 := by
    change (Real.sqrt c)⁻¹^2*c=1
    rw [inv_pow,Real.sq_sqrt hc0.le,inv_mul_cancel₀ hc0.ne']
  have hNZ (t : ℝ) : Γ t≠0 := by
    intro ht
    have h := h1 t
    rw [ht] at h
    norm_num [g,actualViterboSphereGauge] at h
  let y : ℝ→E₄ := fun s=>b•Γ (β⁻¹*s)
  have hTScale : ContDiff ℝ ∞ (fun s : ℝ=>β⁻¹*s) := contDiff_const.mul contDiff_id
  have hY : ContDiff ℝ ∞ y := (contDiff_const (c:=b)).smul (hΓC.comp hTScale)
  have hPer : Periodic y (β*T) := by
    intro s
    have he : β⁻¹*(s+β*T)=β⁻¹*s+T := by rw [mul_add,←mul_assoc,inv_mul_cancel₀ hβ.ne',one_mul]
    change b•Γ (β⁻¹*(s+β*T))=b•Γ (β⁻¹*s)
    rw [he,hΓP]
  have hYg (s : ℝ) : g (y s)=1 := by
    change actualViterboSphereGauge r (b•Γ (β⁻¹*s))=1
    rw [actual_viterbo_gauge_homogeneity r _ (hNZ (β⁻¹*s)) hb]
    change b^2*g (Γ (β⁻¹*s))=1
    rw [hGC,hbc]
  have hYD (s : ℝ) : HasDerivAt y (J (q (y s))) s := by
    let t := β⁻¹*s
    have hTime : HasDerivAt (fun s : ℝ=>β⁻¹*s) β⁻¹ s := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id s).const_mul (β⁻¹)
    have hh := ((hΓD t).scomp s hTime).const_smul b
    have hField : p (Γ t)=β•q (Γ t) := by
      change (a*actualViterboRamp (g (Γ t)))•q (Γ t)=β•q (Γ t)
      rw [hGC]
    have hVel : b•(β⁻¹•J (p (Γ t)))=J (q (y s)) := by
      have he : β⁻¹•(β•J (q (Γ t)))=J (q (Γ t)) := by
        rw [smul_smul,inv_mul_cancel₀ hβ.ne',one_smul]
      rw [hField,map_smul,he]
      change b•J (q (Γ t))=J (q (b•Γ t))
      have hQ : q (b•Γ t)=b•q (Γ t) := actual_viterbo_gauge_gradient_smul r hrpos hr b hb (Γ t)
      rw [hQ,map_smul]
    change HasDerivAt y (b•(β⁻¹•J (p (Γ t)))) s at hh
    rwa [hVel] at hh
  exact ⟨β*T,y,mul_pos hβ hT,hPer,hY,hYg,hYD⟩

#print axioms actual_viterbo_flat_gauge_periodic_orbit_normalize
end CannasHarness.Smooth.Ch11ViterboActualFlatGaugeOrbitNormalization
