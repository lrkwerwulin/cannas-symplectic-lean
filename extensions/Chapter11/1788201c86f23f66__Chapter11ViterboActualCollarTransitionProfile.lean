import CannasHarness.Chapter11ViterboActualGlobalizedCollarProfile
import CannasHarness.Chapter11ViterboActualCollarOrientationNormalization
import CannasHarness.Chapter11ViterboActualCollarPrimitiveLocalConstancy
import CannasHarness.Chapter11ViterboActualOuterBallPreconnected
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Construct the exact smooth Hamiltonian transition height on an
actual compact product collar. There is no assumption of a global
defining function or of a component of the complement. The two
endpoints, ambient orientation, and single geometric slice for each
intermediate height are all consequences of the local collar. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology Metric Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ViterboActualCollarTransitionProfile
open Ch11ViterboActualGlobalizedCollarProfile Ch11ViterboActualCollarOrientationNormalization
open Ch11ViterboActualCollarPrimitiveLocalConstancy Ch11ViterboActualOuterBallPreconnected

theorem actual_viterbo_strict_smooth_transition :
    StrictMonoOn Real.smoothTransition (Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hA : expNegInvGlue x < expNegInvGlue y := by
    rw [expNegInvGlue,expNegInvGlue,if_neg (not_le.mpr hx.1),if_neg (not_le.mpr hy.1),Real.exp_lt_exp]
    exact neg_lt_neg ((inv_lt_inv₀ hy.1 hx.1).mpr hxy)
  have hB : expNegInvGlue (1-y)≤expNegInvGlue (1-x) :=
    expNegInvGlue.monotone (sub_le_sub_left hxy.le 1)
  have hC : expNegInvGlue x * expNegInvGlue (1-y) <
      expNegInvGlue y * expNegInvGlue (1-x) :=
    (mul_le_mul_of_nonneg_left hB (expNegInvGlue.nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hA (expNegInvGlue.pos_of_pos (sub_pos.mpr hx.2)))
  change expNegInvGlue x/(expNegInvGlue x+expNegInvGlue (1-x)) <
    expNegInvGlue y/(expNegInvGlue y+expNegInvGlue (1-y))
  rw [div_lt_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y),
    mul_add,mul_add,mul_comm (expNegInvGlue x) (expNegInvGlue y)]
  linarith only [hC]

variable {E F M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
  [CompactSpace M] [ConnectedSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem actual_viterbo_product_collar_has_normalized_transition_height
    (hd : 1<Module.rank ℝ E) (e : PartialDiffeomorph IP IE (ℝ×M) E ∞)
    {r : ℝ} (hr : 0<r)
    (he : e.source=Ioo (-(3*r)) (3*r)×ˢ (univ : Set M)) :
    ∃ (R : ℝ) (g τ : E→ℝ) (φ : ℝ→ℝ),0≤R ∧ ContDiff ℝ ∞ g ∧
      EqOn g τ e.target ∧ (∀ x,τ x=φ (e.symm x).1) ∧ InjOn φ (Ioo (-r) r) ∧
      (∀x,g x∈Icc (0:ℝ) 1) ∧ EqOn g (fun _=>1) ((closedBall (0:E) R)ᶜ) ∧
      (∃ z,g=ᶠ[𝓝 z] fun _=>0) ∧
      ∀x,g x∈Ioo (0:ℝ) 1→x∈e.target ∧ (e.symm x).1∈Ioo (-r) r := by
  let H := e.toOpenPartialHomeomorph
  let t : E→ℝ := fun x=>(e.symm x).1
  let b : ℝ→ℝ := fun s=>(s+r)/(2*r)
  let φ : ℝ→ℝ := Real.smoothTransition∘b
  let ψ : E→ℝ := φ∘t
  let C : Set (ℝ×M) := Icc (-r) r×ˢuniv
  let A : Set (ℝ×M) := Ioo (-r) r×ˢuniv
  let V := e.target
  let K : Set E := e '' C
  let U : Set E := e '' A
  have hBs : C⊆e.source := by
    intro z hz
    rw [he]
    exact ⟨⟨by linarith only [hz.1.1,hr],by linarith only [hz.1.2,hr]⟩,trivial⟩
  have hEInv (z : ℝ×M) (hz : z∈e.source) : e.symm (e z)=z := e.toPartialEquiv.left_inv hz
  have hAC : A⊆C := fun _ h=>⟨⟨h.1.1.le,h.1.2.le⟩,h.2⟩
  have hAs := hAC.trans hBs
  have hKV : K⊆V := MapsTo.image_subset (fun _ h=>e.toPartialEquiv.map_source (hBs h))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (e.contMDiffOn.continuousOn.mono hBs)
  have hU : IsOpen U := H.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ) hAs
  have hC : closure A=C := by
    change closure (Ioo (-r) r×ˢ (univ : Set M))=C
    rw [closure_prod_eq,closure_Ioo (by linarith only [hr] : -r≠r),closure_univ]
  have hUK : closure U=K := by
    have hw : ContinuousOn e (closure A) := e.contMDiffOn.continuousOn.mono (by rw [hC]; exact hBs)
    have hm := hw.image_closure
    rw [hC] at hm
    exact (closure_minimal (image_mono hAC) hK.isClosed).antisymm hm
  have hPre : IsPreconnected V := by
    change IsPreconnected e.target
    rw [←e.toPartialEquiv.image_source_eq_target]
    have heP : IsPreconnected e.source := by rw [he]; exact isPreconnected_Ioo.prod isPreconnected_univ
    exact heP.image e e.contMDiffOn.continuousOn
  have hTC : ContDiffOn ℝ ∞ t V :=
    (contMDiff_fst.comp_contMDiffOn e.symm.contMDiffOn).contDiffOn
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const (2*r))
  have hψ : ContDiffOn ℝ ∞ ψ V := hφ.comp_contDiffOn hTC
  have hFlatLow (x : E) (hx : x∈V) (hxT : t x < -r) : ψ=ᶠ[𝓝 x] fun _=>0 := by
    have ht := hTC.continuousOn.continuousAt (e.open_target.mem_nhds hx)
    have hLo : ∀ᶠ y in 𝓝 x,t y < -r := ht (Iio_mem_nhds hxT)
    filter_upwards [hLo] with y hy
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by change t y+r≤0; linarith only [hy]) (by positivity))
  have hFlatHigh (x : E) (hx : x∈V) (hxT : r < t x) : ψ=ᶠ[𝓝 x] fun _=>1 := by
    have ht := hTC.continuousOn.continuousAt (e.open_target.mem_nhds hx)
    have hHi : ∀ᶠ y in 𝓝 x,r < t y := ht (Ioi_mem_nhds hxT)
    filter_upwards [hHi] with y hy
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ (show 0<2*r by positivity)).2
    change 1*(2*r)≤t y+r
    linarith only [hy]
  have hPS (x : E) (hx : x∈V) (hxK : x∉K) : fderiv ℝ ψ x=0 := by
    have hS : t x∉Icc (-r) r := fun hs=>
      hxK ⟨e.symm x,⟨hs,trivial⟩,e.toPartialEquiv.right_inv hx⟩
    by_cases ht : t x < -r
    · simp only [(hFlatLow x hx ht).fderiv_eq,fderiv_fun_const,Pi.zero_apply]
    · have ht' : r<t x := lt_of_not_ge fun h=>hS ⟨le_of_not_gt ht,h⟩
      simp only [(hFlatHigh x hx ht').fderiv_eq,fderiv_fun_const,Pi.zero_apply]
  obtain ⟨f,hf,hFp,hF0,_⟩ := actual_viterbo_globalizes_collar_profile_from_derivative_support
    ψ e.open_target hPre hK.isClosed hKV hψ hPS
  have hIn (x : E) (hx : x∈U) : f x∈Icc (0:ℝ) 1 := by
    rw [hFp (hKV (image_mono hAC hx))]
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hFr (x : E) (hx : x∈frontier U) : f x=0 ∨ f x=1 := by
    rw [frontier,hUK,hU.interior_eq] at hx
    obtain ⟨z,hz,rfl⟩ := hx.1
    have hLeft := hEInv z (hBs hz)
    have hn : z.1∉Ioo (-r) r := fun hs=>hx.2 ⟨z,⟨hs,trivial⟩,rfl⟩
    rw [hFp (e.toPartialEquiv.map_source (hBs hz))]
    change φ (e.symm (e z)).1=0 ∨ φ (e.symm (e z)).1=1
    rw [hLeft]
    by_cases h : z.1≤ -r
    · exact Or.inl (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by positivity)))
    · right
      apply Real.smoothTransition.one_of_one_le
      apply (le_div_iff₀ (show 0<2*r by positivity)).2
      have hr' : r≤z.1 := le_of_not_gt fun w=>hn ⟨lt_of_not_ge h,w⟩
      linarith only [hr']
  have hLoc (x : E) (hx : x∉closure U) : fderiv ℝ f x=0 := hF0 x (by rwa [←hUK])
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  have hUN : U.Nonempty := ⟨e (0,p),(0,p),⟨⟨by linarith,hr⟩,trivial⟩,rfl⟩
  have hLoS : (-(2*r),p)∈e.source := by rw [he]; exact ⟨⟨by linarith,by linarith⟩,trivial⟩
  have hHiS : (2*r,p)∈e.source := by rw [he]; exact ⟨⟨by linarith,by linarith⟩,trivial⟩
  have hLoT := e.toPartialEquiv.map_source hLoS
  have hHiT := e.toPartialEquiv.map_source hHiS
  have hZT : t (e (-(2*r),p)) < -r := by
    change (e.symm (e (-(2*r),p))).1 < -r
    rw [hEInv _ hLoS]
    linarith
  have hOT : r < t (e (2*r,p)) := by
    change r < (e.symm (e (2*r,p))).1
    rw [hEInv _ hHiS]
    linarith
  have hFn (x : E) (hx : x∈V) : f=ᶠ[𝓝 x] ψ :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hx) hFp
  have hZ : ∃ z,f=ᶠ[𝓝 z] fun _=>0 := ⟨_,(hFn _ hLoT).trans (hFlatLow _ hLoT hZT)⟩
  have hO : ∃ z,f=ᶠ[𝓝 z] fun _=>1 := ⟨_,(hFn _ hHiT).trans (hFlatHigh _ hHiT hOT)⟩
  obtain ⟨B,hB⟩ := hK.isBounded.subset_closedBall (0:E)
  let R := max B 0
  have hR : 0≤R := le_max_right _ _
  have hOutDisjoint : (closedBall (0:E) R)ᶜ⊆Uᶜ := by
    intro x hx hu
    apply hx
    exact closedBall_subset_closedBall (le_max_left _ _) (hB (image_mono hAC hu))
  obtain ⟨hOutPc,hOutN⟩ := actual_viterbo_norm_ball_exterior_preconnected hd R hR
  obtain ⟨g,heg,_,hExterior,hRange,hCarry,hZero⟩ :=
    actual_viterbo_collar_exact_primitive_orients_with_zero_outside_derivative f
      (hf.differentiable (by simp)) hU hUN hIn hFr hLoc
      hOutPc hOutN hOutDisjoint hZ hO
  have hBand (x : E) (hx : g x∈Ioo (0:ℝ) 1) : x∈V ∧ t x∈Ioo (-r) r := by
    obtain ⟨z,hz,rfl⟩ := hCarry x hx
    refine ⟨e.toPartialEquiv.map_source (hAs hz),?_⟩
    change (e.symm (e z)).1∈Ioo (-r) r
    rw [hEInv z (hAs hz)]
    exact hz.1
  have hStrict : StrictMonoOn φ (Ioo (-r) r) := by
    have hP : MapsTo b (Ioo (-r) r) (Ioo (0:ℝ) 1) := by
      intro x hx
      refine ⟨div_pos (by linarith only [hx.1]) (by positivity),?_⟩
      exact (div_lt_iff₀ (show 0<2*r by positivity)).2 (by linarith only [hx.2])
    exact actual_viterbo_strict_smooth_transition.comp
      (fun x _ y _ h=>(div_lt_div_iff_of_pos_right (show 0<2*r by positivity)).2 (by linarith only [h]))
      hP
  rcases heg with hfEq|hgEq
  · subst g
    exact ⟨R,f,ψ,φ,hR,hf,hFp,fun _=>rfl,hStrict.injOn,hRange,hExterior,hZero,hBand⟩
  · subst g
    refine ⟨R,(fun x=>1-f x),(fun x=>1-ψ x),(fun s=>1-φ s),hR,contDiff_const.sub hf,
      (fun x hx=>congrArg (fun y : ℝ=>1-y) (hFp hx)),(fun _=>rfl),?_,hRange,hExterior,hZero,hBand⟩
    intro a ha b hb h
    apply hStrict.injOn ha hb
    linarith only [h]

#print axioms actual_viterbo_strict_smooth_transition
#print axioms actual_viterbo_product_collar_has_normalized_transition_height
end CannasHarness.Smooth.Ch11ViterboActualCollarTransitionProfile
