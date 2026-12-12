import CannasHarness.Chapter11ViterboActualFlatProfileReeb

/-! A nonzero ordinary orbit of the nonlinear homogeneous tail
conserves its actual gauge on the entire closed interval. Exact
positive scaling moves it to the genuine smooth profile's tail,
where its ordinary equation is unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
noncomputable section
open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace NNReal

namespace CannasHarness.Smooth.Ch11ViterboActualGaugeTailOrbit
open Ch11ActualStandardS3Radial Ch11ViterboActualR4ComplexStructure
  Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualSphereGauge
  Ch11ViterboActualSphereGaugeRadialDerivative Ch11ViterboActualHomogeneousGaugeGradient
  Ch11ViterboActualGaugeGradientLipschitz Ch11ViterboActualFlatGaugeHamiltonian
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "J" => actualViterboStandardJ

theorem actual_viterbo_positive_gauge_off_zero (r : NativeWeinsteinS3→ℝ)
    (hrpos : ∀q,0<r q) (x : E₄) (hx : x≠0) :
    0<actualViterboSphereGauge r x := by
  rw [actualViterboSphereGauge,dif_pos hx]
  exact pow_pos (div_pos (norm_pos_iff.mpr hx) (hrpos _)) _

theorem actual_viterbo_gauge_tail_energy_conserved
    (r : NativeWeinsteinS3→ℝ) (hr : ContMDiff IS IR ∞ r) (hrpos : ∀q,0<r q)
    (a T : ℝ) (x : ℝ→E₄)
    (hx : ActualViterboHamiltonianCurve (fun v=>J (a•actualViterboGaugeGradient r v)) T x) :
    ∀t∈Icc (0:ℝ) T,actualViterboSphereGauge r (x t)=actualViterboSphereGauge r (x 0) := by
  let g := actualViterboSphereGauge r
  let p := actualViterboGaugeGradient r
  obtain ⟨hxC,_,hxD⟩ := hx
  have hC : ContinuousOn (g∘x) (Icc (0:ℝ) T) :=
    ((actual_viterbo_gauge_contDiff_one r hrpos hr).continuous).comp_continuousOn hxC
  have hD (t : ℝ) (ht : t∈Ioo (0:ℝ) T) : HasDerivAt (g∘x) 0 t := by
    have h0 : inner ℝ (p (x t)) (J (a•p (x t)))=0 := by
      rw [map_smul,real_inner_smul_right,real_inner_comm (J (p (x t))) (p (x t)),
        actual_viterbo_standard_J_symplectic_pairing,actual_weinstein_omega_R4_eval]
      ring
    have he : HasDerivAt (g∘x) (inner ℝ (p (x t)) (J (a•p (x t)))) t :=
      HasFDerivAt.comp_hasDerivAt_of_eq t
        (actual_viterbo_gauge_hasFDerivAt_gradient r hrpos hr (x t)) (hxD t ht) rfl
    rwa [h0] at he
  intro t ht
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hC.mono (Icc_subset_Icc le_rfl ht.2))
    (fun s hs=>hD s ⟨hs.1,hs.2.trans_le ht.2⟩) (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at h
  exact sub_eq_zero.mp h.symm

theorem actual_viterbo_gauge_tail_orbit_yields_nonconstant_profile
    (r : NativeWeinsteinS3→ℝ) (hr : ContMDiff IS IR ∞ r) (hrpos : ∀q,0<r q)
    (a : ℝ) (ha : 0<a) (T : ℝ) (hT : 0<T) (x : ℝ→E₄)
    (hx : ActualViterboHamiltonianCurve (fun v=>J (a•actualViterboGaugeGradient r v)) T x)
    (hSome : ∃ t∈Icc (0:ℝ) T,x t≠0) :
    ∃ y : ℝ→E₄,ActualViterboHamiltonianCurve
      (fun v=>J (actualViterboFlatGaugeGradient r a v)) T y ∧
      ∃ t∈Icc (0:ℝ) T,y t≠y 0 := by
  let g := actualViterboSphereGauge r
  let q := actualViterboGaugeGradient r
  let c := g (x 0)
  have hG (t : ℝ) (ht : t∈Icc (0:ℝ) T) : g (x t)=c :=
    actual_viterbo_gauge_tail_energy_conserved r hr hrpos a T x hx t ht
  obtain ⟨t,ht,htne⟩ := hSome
  have hc : 0<c := (actual_viterbo_positive_gauge_off_zero r hrpos (x t) htne).trans_eq (hG t ht)
  have hn0 : x 0≠0 := by
    intro h
    change 0<actualViterboSphereGauge r (x 0) at hc
    rw [h] at hc
    norm_num [actualViterboSphereGauge] at hc
  have hNon : ∃ s∈Icc (0:ℝ) T,x s≠x 0 := by
    by_contra! hConst
    let s := T/2
    have hs : s∈Ioo (0:ℝ) T := ⟨by dsimp [s]; linarith only [hT],by dsimp [s]; linarith only [hT]⟩
    have hNear : x=ᶠ[𝓝 s](fun _ : ℝ=>x 0) :=
      Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) fun z hz=>hConst z hz
    have hd0 : HasDerivAt x 0 s := (hasDerivAt_const s (x 0)).congr_of_eventuallyEq hNear
    have he := (hx.2.2 s hs).unique hd0
    change J (a•q (x s))=0 at he
    rw [hConst s ⟨hs.1.le,hs.2.le⟩] at he
    have heN := congrArg norm he
    rw [actual_viterbo_standard_J_norm,norm_zero,norm_smul,Real.norm_of_nonneg ha.le] at heN
    have hq0 : q (x 0)=0 := norm_eq_zero.mp ((mul_eq_zero.mp heN).resolve_left ha.ne')
    have hRad := actual_viterbo_gauge_radial_derivative r hrpos hr (x 0) hn0
    have hDer := (actual_viterbo_gauge_hasFDerivAt_gradient r hrpos hr (x 0)).fderiv
    rw [hDer] at hRad
    change inner ℝ (q (x 0)) (x 0)=2*c at hRad
    rw [hq0,inner_zero_left] at hRad
    linarith only [hc,hRad]
  let b := Real.sqrt (2/c)
  have hb : 0<b := Real.sqrt_pos.mpr (div_pos (by norm_num) hc)
  have hbc : b^2*c=2 := by
    change (Real.sqrt (2/c))^2*c=2
    rw [Real.sq_sqrt (div_nonneg (by norm_num) hc.le),div_mul_cancel₀ _ hc.ne']
  let y : ℝ→E₄ := fun t=>b•x t
  have hYg (s : ℝ) (hs : s∈Icc (0:ℝ) T) : g (y s)=2 := by
    have hn : x s≠0 := by
      intro hz
      have h := hG s hs
      change actualViterboSphereGauge r (x s)=c at h
      rw [hz] at h
      simp [actualViterboSphereGauge] at h
      exact hc.ne' h.symm
    have hg := actual_viterbo_gauge_homogeneity r (x s) hn hb
    change g (y s)=b^2*g (x s) at hg
    rw [hG s hs,hbc] at hg
    exact hg
  have hyD : ActualViterboHamiltonianCurve
      (fun v=>J (actualViterboFlatGaugeGradient r a v)) T y := by
    refine ⟨continuousOn_const.smul hx.1,?_,?_⟩
    · change b•x T=b•x 0
      rw [hx.2.1]
    · intro s hs
      have h := (hx.2.2 s hs).const_smul b
      have hE : actualViterboFlatGaugeGradient r a (y s)=a•q (y s) :=
        (actual_viterbo_flat_gauge_gradient_good r hrpos hr a).2.2.2 (y s)
          ((hYg s ⟨hs.1.le,hs.2.le⟩).ge)
      have hS : q (y s)=b•q (x s) := actual_viterbo_gauge_gradient_smul r hrpos hr b hb (x s)
      change HasDerivAt y (J (actualViterboFlatGaugeGradient r a (y s))) s
      rw [hE,hS,smul_comm a b,map_smul]
      exact h
  refine ⟨y,hyD,?_⟩
  obtain ⟨s,hs,hn⟩ := hNon
  refine ⟨s,hs,fun he=>hn ?_⟩
  have h := congrArg (fun w : E₄=>b⁻¹•w) he
  change b⁻¹•(b•x s)=b⁻¹•(b•x 0) at h
  simpa only [smul_smul,inv_mul_cancel₀ hb.ne',one_smul] using h

#print axioms actual_viterbo_gauge_tail_orbit_yields_nonconstant_profile
end CannasHarness.Smooth.Ch11ViterboActualGaugeTailOrbit
