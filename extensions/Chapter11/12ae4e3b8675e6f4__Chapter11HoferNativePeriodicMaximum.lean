import CannasHarness.Chapter11HoferNativeLongitudinalPoisson
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Ring.Periodic

/-! An elementary maximum principle for the actual smooth coordinate
Laplacian on a compact periodic cylinder. No generalized subharmonic
maximum/mean theorem is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel

/-- Periodicity lets every angular value use an actual point in [0,1). -/
theorem native_periodic_real_eq_at_fract (f : ℝ→ℝ) (hf : Function.Periodic f 1) (t : ℝ) :
    f t = f (Int.fract t) := by
  have hp := hf.zsmul (⌊t⌋ : ℤ) (Int.fract t)
  rw [zsmul_eq_mul, mul_one, Int.fract_add_floor] at hp
  exact hp

/-- The two genuine derivative restrictions to the coordinate lines. -/
theorem native_halfPlane_sLine_hasDerivAt (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t : ℝ) (hs : 0<s) :
    HasDerivAt (fun r : ℝ=>f (r,t)) (nativeCylinderPartial f domainS (s,t)) s := by
  have hz : (s,t)∈hoferOpenHalfPlane := ⟨hs,mem_univ t⟩
  have hd := ((hf (s,t) hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

theorem native_halfPlane_tLine_hasDerivAt (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t : ℝ) (hs : 0<s) :
    HasDerivAt (fun v : ℝ=>f (s,v)) (nativeCylinderPartial f domainT (s,t)) t := by
  have hz : (s,t)∈hoferOpenHalfPlane := ⟨hs,mem_univ t⟩
  have hd := ((hf (s,t) hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

private theorem local_max_second_deriv_nonpositive
    (f : ℝ→ℝ) (x : ℝ) (hmax : IsLocalMax f x)
    (hcont : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (hdcont : ContinuousAt (deriv (deriv f)) x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hpos
  have hp : ∀ᶠ y in 𝓝 x,0<deriv (deriv f) y := hdcont (Ioi_mem_nhds hpos)
  have he : ∀ᶠ y in 𝓝 x,f y≤f x ∧ ContinuousAt f y ∧ 0<deriv (deriv f) y :=
    hmax.and (hcont.and hp)
  obtain ⟨ε,hε,hE⟩ := Metric.eventually_nhds_iff.mp he
  let D := Icc (x-ε/2) (x+ε/2)
  have hD : ∀ y∈D,f y≤f x ∧ ContinuousAt f y ∧ 0<deriv (deriv f) y := by
    intro y hy
    apply hE
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hConv : StrictConvexOn ℝ D f :=
    strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      (fun y hy=>(hD y hy).2.1.continuousWithinAt)
      (fun y hy=>(hD y (interior_subset hy)).2.2)
  have hL : x-ε/2 ∈ D := ⟨le_rfl,by linarith⟩
  have hR : x+ε/2 ∈ D := ⟨by linarith,le_rfl⟩
  have hLR : x-ε/2 ≠ x+ε/2 := by intro h; linarith
  have h := hConv.2 hL hR hLR (show (0:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<1/2 by norm_num) (show (1:ℝ)/2+1/2=1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1:ℝ)/2*(x-ε/2)+1/2*(x+ε/2)=x by ring] at h
  linarith [(hD _ hL).1,(hD _ hR).1]

theorem native_sLine_second_deriv_eq (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t : ℝ) (hs : 0<s) :
    deriv (deriv (fun r : ℝ=>f (r,t))) s=
      nativeCylinderPartial (nativeCylinderPartial f domainS) domainS (s,t) := by
  have h : deriv (fun r : ℝ=>f (r,t)) =ᶠ[𝓝 s]
      (fun r : ℝ=>nativeCylinderPartial f domainS (r,t)) :=
    mem_of_superset (Ioi_mem_nhds hs)
      (fun r hr=>(native_halfPlane_sLine_hasDerivAt f hf r t hr).deriv)
  rw [h.deriv_eq]
  exact (native_halfPlane_sLine_hasDerivAt _ (nativeCylinderPartial_smoothOn_halfPlane f hf _) s t hs).deriv

theorem native_tLine_second_deriv_eq (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t : ℝ) (hs : 0<s) :
    deriv (deriv (fun v : ℝ=>f (s,v))) t=
      nativeCylinderPartial (nativeCylinderPartial f domainT) domainT (s,t) := by
  have h : deriv (fun v : ℝ=>f (s,v)) =
      (fun v : ℝ=>nativeCylinderPartial f domainT (s,v)) :=
    funext (fun v=>(native_halfPlane_tLine_hasDerivAt f hf s v hs).deriv)
  rw [h]
  exact (native_halfPlane_tLine_hasDerivAt _ (nativeCylinderPartial_smoothOn_halfPlane f hf _) s t hs).deriv

/-- Both actual pure second partials are nonpositive at a smooth
local maximum, hence the true Laplacian is nonpositive there. -/
theorem native_halfPlane_laplacian_nonpos_at_local_max (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t : ℝ) (hs : 0<s)
    (hmax : IsLocalMax f (s,t)) : nativeCylinderLaplacian f (s,t) ≤ 0 := by
  have hC (v : P) :
      ContinuousOn (nativeCylinderPartial (nativeCylinderPartial f v) v) hoferOpenHalfPlane :=
    (nativeCylinderPartial_smoothOn_halfPlane _ (nativeCylinderPartial_smoothOn_halfPlane f hf v) v).continuousOn
  have hS : ContinuousAt (deriv (deriv (fun r : ℝ=>f (r,t)))) s := by
    have h : deriv (deriv (fun r : ℝ=>f (r,t))) =ᶠ[𝓝 s]
        (fun r : ℝ=>nativeCylinderPartial (nativeCylinderPartial f domainS) domainS (r,t)) :=
      mem_of_superset (Ioi_mem_nhds hs) (fun r hr=>native_sLine_second_deriv_eq f hf r t hr)
    have hAt := hC domainS (s,t) (show (s,t)∈hoferOpenHalfPlane from ⟨hs,mem_univ t⟩)
    have hMid : ContinuousAt (nativeCylinderPartial (nativeCylinderPartial f domainS) domainS) (s,t) :=
      hAt.continuousAt (hoferOpenHalfPlane_isOpen.mem_nhds ⟨hs,mem_univ t⟩)
    have hComp : ContinuousAt (fun r : ℝ=>nativeCylinderPartial (nativeCylinderPartial f domainS) domainS (r,t)) s :=
      hMid.comp' (f:=fun r : ℝ=>(r,t)) (x:=s)
        (show Continuous (fun r : ℝ=>(r,t)) from continuous_id.prodMk continuous_const).continuousAt
    exact hComp.congr_of_eventuallyEq h
  have hT : ContinuousAt (deriv (deriv (fun v : ℝ=>f (s,v)))) t := by
    rw [show deriv (deriv (fun v : ℝ=>f (s,v))) =
      (fun v : ℝ=>nativeCylinderPartial (nativeCylinderPartial f domainT) domainT (s,v)) from
        funext (fun v=>native_tLine_second_deriv_eq f hf s v hs)]
    have hAt := hC domainT (s,t) (show (s,t)∈hoferOpenHalfPlane from ⟨hs,mem_univ t⟩)
    exact (hAt.continuousAt (hoferOpenHalfPlane_isOpen.mem_nhds ⟨hs,mem_univ t⟩)).comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hMs : IsLocalMax (fun r : ℝ=>f (r,t)) s :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hmax
  have hMt : IsLocalMax (fun v : ℝ=>f (s,v)) t :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hmax
  have hs0 := local_max_second_deriv_nonpositive _ _ hMs
    (mem_of_superset (Ioi_mem_nhds hs)
      (fun r hr=>(native_halfPlane_sLine_hasDerivAt f hf r t hr).continuousAt)) hS
  have ht0 := local_max_second_deriv_nonpositive _ _ hMt
    (Eventually.of_forall (fun v=>(native_halfPlane_tLine_hasDerivAt f hf s v hs).continuousAt)) hT
  rw [native_sLine_second_deriv_eq f hf s t hs] at hs0
  rw [native_tLine_second_deriv_eq f hf s t hs] at ht0
  exact add_nonpos hs0 ht0

/-- Compact periodic strip comparison when the true Laplacian is
strictly positive. Periodicity removes both angular boundary faces. -/
theorem native_periodic_strict_subharmonic_strip_le
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>f (s,t)) 1)
    (r q : ℝ) (hr : 0<r) (hrq : r<q)
    (hLap : ∀ s∈Ioo r q,∀ t : ℝ,0<nativeCylinderLaplacian f (s,t))
    (hL : ∀ t∈Icc (0:ℝ) 1,f (r,t)≤0)
    (hR : ∀ t∈Icc (0:ℝ) 1,f (q,t)≤0) :
    ∀ s∈Icc r q,∀ t : ℝ,f (s,t)≤0 := by
  let K := Icc r q ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hn : K.Nonempty := ⟨(r,0),⟨⟨le_rfl,hrq.le⟩,⟨le_rfl,zero_le_one⟩⟩⟩
  have subK : K⊆hoferOpenHalfPlane := fun p hp=>⟨hr.trans_le hp.1.1,mem_univ p.2⟩
  obtain ⟨p,hp,hMax⟩ := hK.exists_isMaxOn hn (hf.continuousOn.mono subK)
  have hAll (s : ℝ) (hs : s∈Icc r q) (t : ℝ) : f (s,t) ≤ f p := by
    rw [native_periodic_real_eq_at_fract _ (hPer s (hr.trans_le hs.1)) t]
    exact hMax (show (s,Int.fract t)∈K from
      ⟨hs,⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩⟩)
  intro s hs t
  apply (hAll s hs t).trans
  by_contra! hP
  have hI : p.1∈Ioo r q := by
    refine ⟨lt_of_le_of_ne hp.1.1 ?_,lt_of_le_of_ne hp.1.2 ?_⟩
    · intro h
      change 0<f (p.1,p.2) at hP
      rw [←h] at hP
      exact (not_lt_of_ge (hL p.2 hp.2)) hP
    · intro h
      change 0<f (p.1,p.2) at hP
      rw [h] at hP
      exact (not_lt_of_ge (hR p.2 hp.2)) hP
  have hLocal : IsLocalMax f p := by
    have hN : {z : P|z.1∈Ioo r q}∈𝓝 p := continuous_fst.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds hI.1 hI.2)
    exact mem_of_superset hN (fun y hy=>hAll y.1 (Ioo_subset_Icc_self hy) y.2)
  exact not_le_of_gt (hLap p.1 hI p.2)
    (native_halfPlane_laplacian_nonpos_at_local_max f hf p.1 p.2 (hr.trans hI.1) hLocal)

#print axioms native_halfPlane_laplacian_nonpos_at_local_max
#print axioms native_periodic_strict_subharmonic_strip_le
end CannasHarness.Smooth.Ch11HoferEnergy
