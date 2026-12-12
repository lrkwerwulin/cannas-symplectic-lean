import CannasHarness.Chapter11HoferNativePeriodicMaximum
import CannasHarness.Chapter11HoferNativePositiveEndAction

/-! Sharp chord comparison for the angular maximum of a genuinely
periodic longitudinal coordinate. The weak principle follows by a
strict quadratic comparison with the same boundary values. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2900000
noncomputable section
open scoped ContDiff Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel

/-- A real longitudinal quadratic perturbation has exactly its
coordinate Laplacian, independent of the product norm. -/
theorem native_halfPlane_affine_sub_plus_quadratic_laplacian
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (c d e r q s t : ℝ) (hs : 0<s) :
    nativeCylinderLaplacian
      (fun z : P=>f z-(c*z.1+d)+e*((z.1-r)*(z.1-q))) (s,t) =
      nativeCylinderLaplacian f (s,t)+2*e := by
  let g := fun z : P=>f z-(c*z.1+d)+e*((z.1-r)*(z.1-q))
  have hg : ContDiffOn ℝ ∞ g hoferOpenHalfPlane := by dsimp [g]; fun_prop
  have hS1 (x : ℝ) (hx : 0<x) :
      deriv (fun v : ℝ=>g (v,t)) x =
        nativeCylinderPartial f domainS (x,t)-c+e*(2*x-r-q) := by
    have hF := native_halfPlane_sLine_hasDerivAt f hf x t hx
    have hI := hasDerivAt_id x
    have hL : HasDerivAt (fun v : ℝ=>c*v+d) c x := by
      simpa using (hI.const_mul c).add_const d
    have hQ : HasDerivAt (fun v : ℝ=>e*((v-r)*(v-q))) (e*(2*x-r-q)) x := by
      have hh := ((hI.sub_const r).mul (hI.sub_const q)).const_mul e
      convert hh using 1
      all_goals first | rfl | (simp only [id_eq,one_mul,mul_one]; ring)
    exact ((hF.sub hL).add hQ).deriv
  have hS2 :
      nativeCylinderPartial (nativeCylinderPartial g domainS) domainS (s,t) =
        nativeCylinderPartial (nativeCylinderPartial f domainS) domainS (s,t)+2*e := by
    rw [←native_sLine_second_deriv_eq g hg s t hs]
    have he : deriv (fun v : ℝ=>g (v,t)) =ᶠ[𝓝 s]
        (fun x : ℝ=>nativeCylinderPartial f domainS (x,t)-c+e*(2*x-r-q)) :=
      mem_of_superset (Ioi_mem_nhds hs) (fun x hx=>hS1 x hx)
    rw [he.deriv_eq]
    have hF := native_halfPlane_sLine_hasDerivAt _ (nativeCylinderPartial_smoothOn_halfPlane f hf domainS) s t hs
    have hQ := ((((hasDerivAt_id s).const_mul (2:ℝ)).sub_const r).sub_const q).const_mul e
    have hProof : HasDerivAt (fun x : ℝ=>nativeCylinderPartial f domainS (x,t)-c+e*(2*x-r-q))
        (nativeCylinderPartial (nativeCylinderPartial f domainS) domainS (s,t)+e*(2*1)) s :=
      (hF.sub_const c).add hQ
    simpa only [mul_one,mul_comm e 2] using hProof.deriv
  have hT1 : deriv (fun v : ℝ=>g (s,v)) = deriv (fun v : ℝ=>f (s,v)) := by
    funext v
    rw [(native_halfPlane_tLine_hasDerivAt f hf s v hs).deriv]
    exact (((native_halfPlane_tLine_hasDerivAt f hf s v hs).sub_const (c*s+d)).add_const
      (e*((s-r)*(s-q)))).deriv
  have hT2 :
      nativeCylinderPartial (nativeCylinderPartial g domainT) domainT (s,t) =
        nativeCylinderPartial (nativeCylinderPartial f domainT) domainT (s,t) := by
    rw [←native_tLine_second_deriv_eq g hg s t hs,←native_tLine_second_deriv_eq f hf s t hs,hT1]
  change nativeCylinderLaplacian g _=_
  unfold nativeCylinderLaplacian
  rw [hS2,hT2]
  ring

theorem native_periodic_subharmonic_affine_comparison
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>f (s,t)) 1)
    (r q c d : ℝ) (hr : 0<r) (hrq : r<q)
    (hLap : ∀ z∈hoferOpenHalfPlane,0≤nativeCylinderLaplacian f z)
    (hL : ∀ t∈Icc (0:ℝ) 1,f (r,t)≤c*r+d)
    (hR : ∀ t∈Icc (0:ℝ) 1,f (q,t)≤c*q+d) :
    ∀ s∈Icc r q,∀ t : ℝ,f (s,t)≤c*s+d := by
  intro s hs t
  have hε (e : ℝ) (he : 0<e) : f (s,t)-(c*s+d)+e*((s-r)*(s-q))≤0 := by
    let g := fun z : P=>f z-(c*z.1+d)+e*((z.1-r)*(z.1-q))
    have hg : ContDiffOn ℝ ∞ g hoferOpenHalfPlane := by dsimp [g]; fun_prop
    have hGp (x : ℝ) (hx : 0<x) : Function.Periodic (fun v : ℝ=>g (x,v)) 1 :=
      fun v=>by
        have hv : f (x,v+1)=f (x,v) := hPer x hx v
        dsimp [g]
        rw [hv]
    exact native_periodic_strict_subharmonic_strip_le g hg hGp r q hr hrq
      (fun x hx v=>by
        dsimp [g]
        rw [native_halfPlane_affine_sub_plus_quadratic_laplacian f hf c d e r q x v (hr.trans hx.1)]
        exact add_pos_of_nonneg_of_pos (hLap (x,v) ⟨hr.trans hx.1,mem_univ v⟩) (by positivity))
      (fun v hv=>by simpa [g] using sub_nonpos.mpr (hL v hv))
      (fun v hv=>by simpa [g] using sub_nonpos.mpr (hR v hv)) s hs t
  have ht : Tendsto (fun e : ℝ=>f (s,t)-(c*s+d)+e*((s-r)*(s-q))) (𝓝[>]0)
      (𝓝 (f (s,t)-(c*s+d))) := by
    have hh : Continuous (fun e : ℝ=>f (s,t)-(c*s+d)+e*((s-r)*(s-q))) := by fun_prop
    simpa using hh.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  apply sub_nonpos.mp
  exact le_of_tendsto ht
    (mem_of_superset self_mem_nhdsWithin (fun e he=>hε e he))

/-- The true attained maximum of the period-one angular coordinate. -/
def nativeHalfAngularMaximum (f : P→ℝ) (s : ℝ) : ℝ :=
  sSup ((fun t : ℝ=>f (s,t)) '' Icc (0:ℝ) 1)

theorem native_half_angular_maximum_realized
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s : ℝ) (hs : 0<s) :
    ∃ t∈Icc (0:ℝ) 1,f (s,t)=nativeHalfAngularMaximum f s ∧
      ∀ v∈Icc (0:ℝ) 1,f (s,v)≤nativeHalfAngularMaximum f s := by
  let I := Icc (0:ℝ) 1
  let a := fun t : ℝ=>f (s,t)
  have hC : Continuous a := hf.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun t=>⟨hs,mem_univ t⟩)
  obtain ⟨t,ht,hmax⟩ := (isCompact_Icc : IsCompact I).exists_isMaxOn
    (⟨0,⟨le_rfl,zero_le_one⟩⟩ : I.Nonempty) hC.continuousOn
  have hGreat : IsGreatest (a '' I) (a t) := by
    refine ⟨⟨t,ht,rfl⟩,?_⟩
    rintro y ⟨v,hv,rfl⟩
    exact hmax hv
  have hx : a t=nativeHalfAngularMaximum f s := hGreat.isLUB.csSup_eq ⟨a t,hGreat.1⟩ |>.symm
  exact ⟨t,ht,hx,fun v hv=>(hmax hv).trans_eq hx⟩

theorem native_half_longitudinal_mean_le_angular_max
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s : ℝ) (hs : 0<s) :
    nativeHalfLongitudinalMean f s≤nativeHalfAngularMaximum f s := by
  obtain ⟨_,_,_,hmax⟩ := native_half_angular_maximum_realized f hf s hs
  have hC : Continuous (fun t : ℝ=>f (s,t)) := hf.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun t=>⟨hs,mem_univ t⟩)
  have h := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (hC.intervalIntegrable (μ:=volume) _ _)
    (intervalIntegrable_const (c:=nativeHalfAngularMaximum f s)) hmax
  rwa [intervalIntegral.integral_const,sub_zero,one_smul] at h

theorem native_periodic_subharmonic_angular_maximum_chord
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>f (s,t)) 1)
    (hLap : ∀ z∈hoferOpenHalfPlane,0≤nativeCylinderLaplacian f z)
    (r q s : ℝ) (hr : 0<r) (hrq : r<q) (hs : s∈Icc r q) :
    nativeHalfAngularMaximum f s ≤ nativeHalfAngularMaximum f r +
      (s-r)*((nativeHalfAngularMaximum f q-nativeHalfAngularMaximum f r)/(q-r)) := by
  let B := nativeHalfAngularMaximum f
  let c := (B q-B r)/(q-r)
  let d := B r-c*r
  have hx : c*(q-r)=B q-B r := div_mul_cancel₀ _ (sub_ne_zero.mpr hrq.ne')
  obtain ⟨_,_,_,hR⟩ := native_half_angular_maximum_realized f hf r hr
  obtain ⟨_,_,_,hQ⟩ := native_half_angular_maximum_realized f hf q (hr.trans hrq)
  obtain ⟨t,ht,htB,_⟩ := native_half_angular_maximum_realized f hf s (hr.trans_le hs.1)
  have hL (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : f (r,v)≤c*r+d := by
    calc _≤B r:=hR v hv
         _=_:=by dsimp [d]; ring
  have hU (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : f (q,v)≤c*q+d := by
    calc _≤B q:=hQ v hv
         _=_:=by dsimp [d]; linarith [hx]
  have h := native_periodic_subharmonic_affine_comparison f hf hPer r q c d hr hrq hLap hL hU s hs t
  rw [htB] at h
  calc B s ≤ c*s+d := h
       _ = B r+(s-r)*c := by dsimp [d]; ring

#print axioms native_halfPlane_affine_sub_plus_quadratic_laplacian
#print axioms native_periodic_subharmonic_affine_comparison
#print axioms native_periodic_subharmonic_angular_maximum_chord
end CannasHarness.Smooth.Ch11HoferEnergy
