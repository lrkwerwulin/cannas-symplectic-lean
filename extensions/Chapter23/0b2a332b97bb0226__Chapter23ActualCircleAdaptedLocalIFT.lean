import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! The actual local time chart of Cannas §23.1, p.141 b007.
All functions are written in an ordinary ambient chart. The assumed
transverse zero-level section and auxiliary coordinate extension are
specified independently of the desired four-coordinate chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option format.width 200
set_option maxHeartbeats 3500000
noncomputable section
open Function Filter Set Topology
open scoped ContDiff

namespace CannasHarness.Ch23CircleAdaptedLocalIFT

abbrev Amb := Fin 4 → ℝ
abbrev Eta := Fin 2 → ℝ
abbrev Params := ℝ × (ℝ × Eta)

private def theta : Params →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × Eta)
private def nu : Params →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ Eta).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Eta))
private def eta : Params →L[ℝ] Eta :=
  (ContinuousLinearMap.snd ℝ ℝ Eta).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Eta))
/-- The actual real-valued time tangent direction in an ambient chart. -/
def line (u : Amb) : ℝ →L[ℝ] Amb := (ContinuousLinearMap.id ℝ ℝ).smulRight u

variable (flow : ℝ × Amb → Amb) (s : Eta → Amb) (μ : Amb → ℝ) (e : Amb → Eta)
  (p v u : Amb) (dm : Amb →L[ℝ] ℝ) (ds : Eta →L[ℝ] Amb)

/-- The true action in ordinary ambient coordinates, evaluated on
the given zero-fiber section and extended by an ambient normal line. -/
def sweep (flow : ℝ × Amb → Amb) (s : Eta → Amb) (u : Amb) (z : Params) : Amb :=
  flow (z.1, s z.2.2 + z.2.1 • u)

private def sweepJet (v u : Amb) (ds : Eta →L[ℝ] Amb) : Params →L[ℝ] Amb :=
  ((line v).comp theta + (line u).comp nu) + ds.comp eta

/-- The derivative of the actual action at the identity is the sum
of the actual time velocity and the unchanged ambient variation.
No derivative of the full action is given as input. -/
theorem action_at_center_jet
    (h : ContDiffAt ℝ ∞ flow (0,p))
    (hid : (fun x ↦ flow (0,x)) =ᶠ[𝓝 p] id)
    (htime : HasFDerivAt (fun t ↦ flow (t,p)) (line v) 0) :
    HasFDerivAt flow
      ((line v).comp (ContinuousLinearMap.fst ℝ ℝ Amb) +
        ContinuousLinearMap.snd ℝ ℝ Amb) (0,p) := by
  let L := fderiv ℝ flow (0,p)
  have hf : HasFDerivAt flow L (0,p) := (h.differentiableAt (by simp)).hasFDerivAt
  have htMap : HasFDerivAt (fun t : ℝ ↦ (t,p))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Amb)) 0 :=
    (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const p 0)
  have hxMap : HasFDerivAt (fun x : Amb ↦ (0,x))
      ((0 : Amb →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Amb)) p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk (hasFDerivAt_id p)
  have ht := (hf.comp 0 htMap).unique htime
  have hx := (hf.comp p hxMap).unique ((hasFDerivAt_id p).congr_of_eventuallyEq hid)
  have ht' (a : ℝ) : L (a,0) = a • v := congrArg (fun f : ℝ →L[ℝ] Amb ↦ f a) ht
  have hx' (a : Amb) : L (0,a) = a := congrArg (fun f : Amb →L[ℝ] Amb ↦ f a) hx
  have hl : L = (line v).comp (ContinuousLinearMap.fst ℝ ℝ Amb) +
      ContinuousLinearMap.snd ℝ ℝ Amb := by
    apply ContinuousLinearMap.ext
    rintro ⟨t,x⟩
    change L (t,x) = t • v + x
    rw [show (t,x) = (t,(0 : Amb)) + (0,x) by simp, map_add, ht', hx']
  exact hl ▸ hf

/-- Derivatives along a true zero-level section and a true orbit,
and along the quotient coordinate extension of the same section. -/
theorem transverse_jet_identities
    (hp : s 0 = p)
    (hm : HasFDerivAt μ dm p) (hs : HasFDerivAt s ds 0)
    (hms : μ ∘ s =ᶠ[𝓝 (0 : Eta)] fun _ ↦ 0)
    (hmt : (fun t ↦ μ (flow (t,p))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0)
    (ht : HasFDerivAt (fun t ↦ flow (t,p)) (line v) 0)
    (hp0 : flow (0,p) = p)
    {de : Amb →L[ℝ] Eta} (he : HasFDerivAt e de p)
    (hes : e ∘ s =ᶠ[𝓝 (0 : Eta)] id)
    (het : (fun t ↦ e (flow (t,p))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ e p) :
    dm.comp ds = 0 ∧ dm v = 0 ∧ de.comp ds = ContinuousLinearMap.id ℝ Eta ∧ de v = 0 := by
  have hms' := ((hp.symm ▸ hm).comp 0 hs).unique
    ((hasFDerivAt_const (0 : ℝ) (0 : Eta)).congr_of_eventuallyEq hms)
  have hmt' := ((hp0.symm ▸ hm).comp (0 : ℝ) ht).unique
    ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hmt)
  have hes' := ((hp.symm ▸ he).comp 0 hs).unique ((hasFDerivAt_id _).congr_of_eventuallyEq hes)
  have het' := ((hp0.symm ▸ he).comp (0 : ℝ) ht).unique
    ((hasFDerivAt_const (e p) (0 : ℝ)).congr_of_eventuallyEq het)
  exact ⟨hms', by simpa [line] using congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) hmt',
    hes', by simpa [line] using congrArg (fun f : ℝ →L[ℝ] Eta ↦ f 1) het'⟩

private theorem sweep_jet (hp : s 0 = p)
    (hf : HasFDerivAt flow ((line v).comp (ContinuousLinearMap.fst ℝ ℝ Amb) +
        ContinuousLinearMap.snd ℝ ℝ Amb) (0,p)) (hs : HasFDerivAt s ds 0) :
    HasFDerivAt (sweep flow s u) (sweepJet v u ds) 0 := by
  let a := ds.comp eta + (line u).comp nu
  have hsa : HasFDerivAt (fun z : Params ↦ s z.2.2 + z.2.1 • u) a 0 :=
    (hs.comp 0 eta.hasFDerivAt).add ((line u).hasFDerivAt.comp 0 nu.hasFDerivAt)
  have hf' : HasFDerivAt flow ((line v).comp (ContinuousLinearMap.fst ℝ ℝ Amb) +
      ContinuousLinearMap.snd ℝ ℝ Amb) ((theta 0, s (eta 0) + nu 0 • u)) := by
    simpa [hp] using hf
  let D := (line v).comp (ContinuousLinearMap.fst ℝ ℝ Amb) +
    ContinuousLinearMap.snd ℝ ℝ Amb
  have hcomp : HasFDerivAt (sweep flow s u) (D.comp (theta.prod a)) 0 :=
    hf'.comp 0 (theta.hasFDerivAt.prodMk hsa)
  have hD : D.comp (theta.prod a) = sweepJet v u ds := by
    apply ContinuousLinearMap.ext
    rintro ⟨t,r,z⟩
    change t • v + (ds z + r • u) = (t • v + r • u) + ds z
    abel
  exact hD ▸ hcomp

private theorem sweep_jet_bijective (hv : v ≠ 0)
    (hdu : dm u = 1) (hdv : dm v = 0) (hds : dm.comp ds = 0)
    {de : Amb →L[ℝ] Eta} (hev : de v = 0)
    (hes : de.comp ds = ContinuousLinearMap.id ℝ Eta) :
    Bijective (sweepJet v u ds) := by
  let j := sweepJet v u ds
  have hi : Injective j := by
    apply (injective_iff_map_eq_zero j).2
    rintro ⟨t,r,z⟩ hj
    change t • v + r • u + ds z = 0 at hj
    have hdz : dm (ds z) = 0 := congrArg (fun f : Eta →L[ℝ] ℝ ↦ f z) hds
    have hez : de (ds z) = z := congrArg (fun f : Eta →L[ℝ] Eta ↦ f z) hes
    have hr : r = 0 := by simpa [hdv, hdu, hdz, smul_eq_mul] using congrArg dm hj
    have hz : z = 0 := by simpa [hev, hr, hez] using congrArg de hj
    have ht : t = 0 := by
      simpa [hv, hr, hz] using hj
    simp [ht, hr, hz]
  refine ⟨hi, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := j.toLinearMap) ?_).1 hi
  simp [Params, Amb, Eta, Module.finrank_prod]

/-- Replace only the middle parameter by the value of the *original*
moment map, without changing time or transverse coordinates. -/
def normalize (μ : Amb → ℝ) (F : Params → Amb) (z : Params) : Params :=
  (z.1, (μ (F z), z.2.2))

private theorem normalize_jet (F : Params → Amb) (hF0 : F 0 = p)
    (hF : HasFDerivAt F (sweepJet v u ds) 0) (hm : HasFDerivAt μ dm p)
    (hdu : dm u = 1) (hdv : dm v = 0) (hds : dm.comp ds = 0) :
    HasFDerivAt (normalize μ F) (ContinuousLinearMap.id ℝ Params) 0 := by
  have hmF : HasFDerivAt (μ ∘ F) (dm.comp (sweepJet v u ds)) 0 :=
    (hF0.symm ▸ hm).comp 0 hF
  have hmid : dm.comp (sweepJet v u ds) = nu := by
    apply ContinuousLinearMap.ext
    rintro ⟨t,r,z⟩
    have hdz : dm (ds z) = 0 := congrArg (fun f : Eta →L[ℝ] ℝ ↦ f z) hds
    change dm (t • v + r • u + ds z) = r
    simp [hdv, hdu, hdz, smul_eq_mul]
  rw [hmid] at hmF
  have hp : HasFDerivAt (normalize μ F) (theta.prod (nu.prod eta)) 0 :=
    theta.hasFDerivAt.prodMk (hmF.prodMk eta.hasFDerivAt)
  have hprod : theta.prod (nu.prod eta) = ContinuousLinearMap.id ℝ Params := by
    apply ContinuousLinearMap.ext
    rintro ⟨t,r,z⟩
    rfl
  exact hprod ▸ hp

/-- Genuine local chart and inverse at the original center (p).
Its middle coordinate is literally `μ` on its source. It preserves
the time and transverse labels of actual flow sweeps, and its
restriction over the zero level is the original flowed section. -/
structure AdaptedLocalResult
    (flow : ℝ × Amb → Amb) (s : Eta → Amb) (μ : Amb → ℝ) (u p : Amb) where
  c : OpenPartialHomeomorph Amb Params
  mem_center : p ∈ c.source
  center : c p = 0
  smooth_here : ContDiffAt ℝ ∞ c p
  smooth_inverse_here : ContDiffAt ℝ ∞ c.symm 0
  moment_here : ∀ x ∈ c.source, (c x).2.1 = μ x
  exact_sweep : c ∘ sweep flow s u =ᶠ[𝓝 (0 : Params)] normalize μ (sweep flow s u)
  genuine_zero_inverse : (fun z : ℝ × Eta ↦ c.symm (z.1,(0,z.2))) =ᶠ[𝓝 0]
    (fun z : ℝ × Eta ↦ flow (z.1,s z.2))

/-- A real (C^infty) chart is obtained by two ordinary inverse
function theorems, not by assuming an adapted chart or choosing a
replacement action. The hypotheses are germs in an ordinary ambient
chart, so global definitions of the total representatives are immaterial. -/
theorem exists_adapted_local_chart
    (hs0 : s 0 = p) (hv : v ≠ 0) (hu : dm u = 1)
    (hf : ContDiffAt ℝ ∞ flow (0,p)) (hsc : ContDiffAt ℝ ∞ s 0)
    (hmc : ContDiffAt ℝ ∞ μ p)
    (hm : HasFDerivAt μ dm p) (hs : HasFDerivAt s ds 0)
    (hid : (fun x ↦ flow (0,x)) =ᶠ[𝓝 p] id)
    (ht : HasFDerivAt (fun t ↦ flow (t,p)) (line v) 0)
    (hms : μ ∘ s =ᶠ[𝓝 (0 : Eta)] fun _ ↦ 0)
    (hμf : (fun z : ℝ × Amb ↦ μ (flow z)) =ᶠ[𝓝 (0,p)] fun z ↦ μ z.2)
    {de : Amb →L[ℝ] Eta} (he : HasFDerivAt e de p)
    (hes : e ∘ s =ᶠ[𝓝 (0 : Eta)] id)
    (het : (fun t ↦ e (flow (t,p))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ e p) :
    Nonempty (AdaptedLocalResult flow s μ u p) := by
  have hp0 : flow (0,p) = p := hid.self_of_nhds
  have hμ0 : μ p = 0 := by simpa [hs0] using hms.self_of_nhds
  have htp : ContinuousAt (fun t : ℝ ↦ (t,p)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hmt : (fun t ↦ μ (flow (t,p))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 := by
    simpa [hμ0, Function.comp_def] using hμf.comp_tendsto htp
  obtain ⟨hds, hdv, hes', hev⟩ :=
    transverse_jet_identities flow s μ e p v dm ds hs0 hm hs hms hmt ht hp0 he hes het
  let F := sweep flow s u
  have hF0 : F 0 = p := by simp [F, sweep, hs0, hp0]
  have hF : ContDiffAt ℝ ∞ F 0 := by
    have hSlice : ContDiffAt ℝ ∞ (fun z : Params ↦ s z.2.2 + z.2.1 • u) 0 :=
      (hsc.comp 0 eta.contDiff.contDiffAt).add (line u |>.contDiff.contDiffAt.comp 0 nu.contDiff.contDiffAt)
    have hInput : ContDiffAt ℝ ∞ (fun z : Params ↦ (z.1, s z.2.2 + z.2.1 • u)) 0 :=
      theta.contDiff.contDiffAt.prodMk hSlice
    exact (show ContDiffAt ℝ ∞ flow (0, s 0 + (0 : ℝ) • u) by simpa [hs0] using hf).comp 0 hInput
  let j : Params ≃L[ℝ] Amb :=
    (LinearEquiv.ofBijective (sweepJet v u ds).toLinearMap
      (sweep_jet_bijective v u dm ds hv hu hdv hds hev hes')).toContinuousLinearEquiv
  have hj : HasFDerivAt F (j : Params →L[ℝ] Amb) 0 :=
    sweep_jet flow s p v u ds hs0 (action_at_center_jet flow p v hf hid ht) hs
  let N := normalize μ F
  have hN0 : N 0 = 0 := by simp [N, normalize, hF0, hμ0]
  have hN : ContDiffAt ℝ ∞ N 0 :=
    theta.contDiff.contDiffAt.prodMk (((hF0.symm ▸ hmc).comp 0 hF).prodMk eta.contDiff.contDiffAt)
  have hNi : HasFDerivAt N (ContinuousLinearEquiv.refl ℝ Params : Params →L[ℝ] Params) 0 :=
    normalize_jet μ p v u dm ds F hF0 hj hm hu hdv hds
  let A := hF.toOpenPartialHomeomorph F hj (by simp)
  let B := hN.toOpenPartialHomeomorph N hNi (by simp)
  have ha0 : 0 ∈ A.source := hF.mem_toOpenPartialHomeomorph_source hj (by simp)
  have hb0 : 0 ∈ B.source := hN.mem_toOpenPartialHomeomorph_source hNi (by simp)
  have hpA : p ∈ A.target := hF0 ▸ (A.map_source ha0)
  have hAinv0 : A.symm p = 0 := hF0 ▸ (A.left_inv ha0)
  have haS : ContDiffAt ℝ ∞ A.symm p := hF0 ▸ hF.to_localInverse hj (by simp)
  have hbS : ContDiffAt ℝ ∞ B.symm 0 := hN0 ▸ hN.to_localInverse hNi (by simp)
  let C := A.symm.trans B
  have hCp : p ∈ C.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hpA, by simpa only [Set.mem_preimage, hAinv0] using hb0⟩
  have hC0 : C p = 0 := by
    change N (A.symm p) = 0
    rw [hAinv0, hN0]
  have hCs : ContDiffAt ℝ ∞ C p := by
    rw [OpenPartialHomeomorph.coe_trans]
    exact (hAinv0.symm ▸ hN).comp p haS
  have hCi0 : B.symm 0 = 0 := by
    have hbi : B.symm (N 0) = 0 := B.left_inv hb0
    simpa only [hN0] using hbi
  have hCi : ContDiffAt ℝ ∞ C.symm 0 := by
    rw [OpenPartialHomeomorph.coe_trans_symm]
    exact (hCi0.symm ▸ hF).comp 0 hbS
  have hCmom (x : Amb) (hx : x ∈ C.source) : (C x).2.1 = μ x := by
    have hxA : x ∈ A.target := (show x ∈ A.symm.source ∩ A.symm ⁻¹' B.source by
      rwa [← OpenPartialHomeomorph.trans_source]).1
    change μ (A (A.symm x)) = μ x
    rw [A.right_inv hxA]
  have hCE : C ∘ F =ᶠ[𝓝 (0 : Params)] N := by
    filter_upwards [A.open_source.mem_nhds ha0] with z hz
    change N (A.symm (A z)) = N z
    rw [A.left_inv hz]
  let k : (ℝ × Eta) → Params := fun z ↦ (z.1,(0,z.2))
  have hk : ContinuousAt k 0 :=
    continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
  have hkAB : ∀ᶠ z : ℝ × Eta in 𝓝 0, k z ∈ A.source ∩ B.source :=
    hk.preimage_mem_nhds (inter_mem (A.open_source.mem_nhds ha0) (B.open_source.mem_nhds hb0))
  have hms' := hms.comp_tendsto (continuousAt_snd : ContinuousAt (Prod.snd : ℝ × Eta → Eta) 0)
  have hs' : ContinuousAt s ((0 : ℝ × Eta).2) := hsc.continuousAt
  have hkS : ContinuousAt (fun z : ℝ × Eta ↦ (z.1,s z.2)) 0 :=
    continuousAt_fst.prodMk (hs'.comp (continuousAt_snd : ContinuousAt (Prod.snd : ℝ × Eta → Eta) 0))
  have hμf' := hμf.comp_tendsto (show Tendsto (fun z : ℝ × Eta ↦ (z.1,s z.2)) (𝓝 0) (𝓝 (0,p)) by
    change Tendsto _ (𝓝 (0 : ℝ × Eta)) (𝓝 ((0 : ℝ),s 0)) at hkS
    rwa [hs0] at hkS)
  refine ⟨⟨C,hCp,hC0,hCs,hCi,hCmom,hCE,?_⟩⟩
  filter_upwards [hkAB, hms', hμf'] with z hz hμs hμz
  have hn : B (k z) = k z := by
    change (z.1,(μ (flow (z.1, s z.2 + (0 : ℝ) • u)),z.2)) = (z.1,(0,z.2))
    have hμ : μ (flow (z.1,s z.2)) = 0 := hμz.trans hμs
    simp [hμ]
  change A (B.symm (k z)) = flow (z.1,s z.2)
  rw [← hn, B.left_inv hz.2]
  simp [A, F, sweep, k]

/-- The actual original orbit through the center is the θ-axis in
the new chart, and the inverse of that axis is the actual orbit. -/
theorem actual_theta_is_orbit_axis
    (h : AdaptedLocalResult flow s μ u p) (hs0 : s 0 = p) :
    ((fun t : ℝ ↦ h.c (flow (t,p))) =ᶠ[𝓝 0] fun t ↦ (t, ((0 : ℝ),(0 : Eta)))) ∧
    ((fun t : ℝ ↦ h.c.symm (t, ((0 : ℝ),(0 : Eta)))) =ᶠ[𝓝 0] fun t ↦ flow (t,p)) := by
  have hAxis : ContinuousAt (fun t : ℝ ↦ (t, (0 : Eta))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hi : (fun t : ℝ ↦ h.c.symm (t, ((0 : ℝ),(0 : Eta)))) =ᶠ[𝓝 0] fun t ↦ flow (t,p) := by
    simpa [Function.comp_def, hs0] using h.genuine_zero_inverse.comp_tendsto hAxis
  refine ⟨?_, hi⟩
  have htarget : 0 ∈ h.c.target := h.center ▸ h.c.map_source h.mem_center
  have hα : ContinuousAt (fun t : ℝ ↦ (t, ((0 : ℝ),(0 : Eta)))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hi, hα.preimage_mem_nhds (h.c.open_target.mem_nhds htarget)] with t ht hx
  rw [← ht, h.c.right_inv hx]

#print axioms action_at_center_jet
#print axioms transverse_jet_identities
#print axioms exists_adapted_local_chart
#print axioms actual_theta_is_orbit_axis

end CannasHarness.Ch23CircleAdaptedLocalIFT
