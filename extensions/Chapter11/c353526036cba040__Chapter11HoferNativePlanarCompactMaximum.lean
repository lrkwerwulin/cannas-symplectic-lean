import CannasHarness.Chapter11HoferNativeBishopSameCayleyNonzeroSeamDichotomy

/-! Compact planar weak maximum using strictly subharmonic quadratic
perturbation and the true two coordinate second derivatives. The
interior open set and exterior boundary trace are supplied separately. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "l" => nativeCylinderPartial

theorem native_hofer_local_partial_smooth (f : P→ℝ) {U : Set P} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (v : P) : ContDiffOn ℝ ∞ (l f v) U :=
  (hf.fderiv_of_isOpen hU (show (∞:ℕ∞ω)+1≤∞ by simp)).clm_apply contDiffOn_const

private theorem native_hofer_local_scalar_max_second_nonpos (f : ℝ→ℝ) (x : ℝ)
    (hmax : IsLocalMax f x) (hC : ∀ᶠ y in 𝓝 x,ContinuousAt f y)
    (hD : ContinuousAt (deriv (deriv f)) x) : deriv (deriv f) x≤0 := by
  by_contra! hp
  have he : ∀ᶠ y in 𝓝 x,f y≤f x ∧ ContinuousAt f y ∧ 0<deriv (deriv f) y :=
    hmax.and (hC.and (hD (Ioi_mem_nhds hp)))
  obtain ⟨ε,hε,hE⟩ := Metric.eventually_nhds_iff.mp he
  let D := Icc (x-ε/2) (x+ε/2)
  have hD' (y : ℝ) (hy : y∈D) : f y≤f x ∧ ContinuousAt f y ∧ 0<deriv (deriv f) y := by
    apply hE
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hConv := strictConvexOn_of_deriv2_pos (convex_Icc (x-ε/2) (x+ε/2))
    (fun y hy=>(hD' y hy).2.1.continuousWithinAt)
    (fun y hy=>(hD' y (interior_subset hy)).2.2)
  have hL : x-ε/2∈D := ⟨le_rfl,by linarith⟩
  have hR : x+ε/2∈D := ⟨by linarith,le_rfl⟩
  have hLR : x-ε/2≠x+ε/2 := by intro h; linarith
  have h := hConv.2 hL hR hLR (show (0:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<1/2 by norm_num) (show (1:ℝ)/2+1/2=1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1:ℝ)/2*(x-ε/2)+1/2*(x+ε/2)=x by ring] at h
  linarith [(hD' _ hL).1,(hD' _ hR).1]

theorem native_hofer_local_actual_laplacian_nonpos_at_max (f : P→ℝ)
    {U : Set P} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (z : P) (hz : z∈U) (hmax : IsLocalMax f z) : nativeCylinderLaplacian f z≤0 := by
  have hP (v : P) : l (l f v) v z≤0 := by
    let γ : ℝ→P := fun s=>z+s • v
    have h0 : γ 0=z := by simp [γ]
    have hγ (s : ℝ) : HasDerivAt γ v s := by
      simpa only [γ,id_eq,one_smul] using ((hasDerivAt_id s).smul_const v).const_add z
    have hN : ∀ᶠ s in 𝓝 (0:ℝ),γ s∈U := by
      have h := (hγ 0).continuousAt (hU.mem_nhds (show γ 0∈U from h0.symm ▸ hz))
      exact h
    have hAxis (g : P→ℝ) (hg : ContDiffOn ℝ ∞ g U) (s : ℝ) (hs : γ s∈U) :
        HasDerivAt (g∘γ) (l g v (γ s)) s :=
      (((hg _ hs).contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hγ s)
    have hE : deriv (f∘γ)=ᶠ[𝓝 (0:ℝ)] (l f v)∘γ :=
      hN.mono (fun s hs=>(hAxis f hf s hs).deriv)
    have hZ : deriv (deriv (f∘γ))=ᶠ[𝓝 (0:ℝ)] (fun s=>l (l f v) v (γ s)) := by
      filter_upwards [hE.eventuallyEq_nhds,hN] with s hEs hs
      exact hEs.deriv_eq.trans (hAxis (l f v) (native_hofer_local_partial_smooth f hU hf v) s hs).deriv
    have hC : ContinuousAt (fun s=>l (l f v) v (γ s)) 0 :=
      (((native_hofer_local_partial_smooth _ hU (native_hofer_local_partial_smooth f hU hf v) v).continuousOn
        _ (h0.symm ▸ hz)).continuousAt (hU.mem_nhds (h0.symm ▸ hz))).comp (hγ 0).continuousAt
    have hM : IsLocalMax (f∘γ) 0 := by
      have hh : ∀ᶠ y in 𝓝 (γ 0),f y≤f (γ 0) := h0.symm ▸ hmax
      exact (hγ 0).continuousAt hh
    have hS := native_hofer_local_scalar_max_second_nonpos (f∘γ) 0 hM
      (hN.mono (fun s hs=>(hAxis f hf s hs).continuousAt)) (hC.congr_of_eventuallyEq hZ)
    rwa [hZ.eq_of_nhds,h0] at hS
  exact add_nonpos (hP domainS) (hP domainT)

theorem native_hofer_actual_laplacian_linear (f g : P→ℝ) (a b k : ℝ)
    {U : Set P} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (z : P) (hz : z∈U) :
    nativeCylinderLaplacian (fun w=>a*f w+b*g w+k) z=
      a*nativeCylinderLaplacian f z+b*nativeCylinderLaplacian g z := by
  have he (w : P) (hw : w∈U) (v : P) :
      l (fun y=>a*f y+b*g y+k) v w=a*l f v w+b*l g v w := by
    have hF := ((hf _ hw).contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
    have hG := ((hg _ hw).contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
    have hk := (((hF.hasFDerivAt.const_mul a).add (hG.hasFDerivAt.const_mul b)).add_const k).fderiv
    exact congrArg (fun A : P→L[ℝ]ℝ=>A v) hk
  have hD (v : P) :
      l (l (fun y=>a*f y+b*g y+k) v) v z=a*l (l f v) v z+b*l (l g v) v z := by
    have hE : l (fun y=>a*f y+b*g y+k) v=ᶠ[𝓝 z] fun w=>a*l f v w+b*l g v w :=
      mem_of_superset (hU.mem_nhds hz) (fun w hw=>he w hw v)
    have hF := (((native_hofer_local_partial_smooth f hU hf v) _ hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hG := (((native_hofer_local_partial_smooth g hU hg v) _ hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have he' := ((hF.hasFDerivAt.const_mul a).add (hG.hasFDerivAt.const_mul b)).fderiv
    change fderiv ℝ (l (fun y=>a*f y+b*g y+k) v) z v=_
    rw [hE.fderiv_eq]
    exact congrArg (fun A : P→L[ℝ]ℝ=>A v) he'
  unfold nativeCylinderLaplacian
  rw [hD,hD]
  ring

theorem native_hofer_translated_radius_sq_smooth (c : P) :
    ContDiff ℝ ∞ (fun z=>nativeHoferRadiusSq (z-c)) := by
  change ContDiff ℝ ∞ (fun z : P=>(z.1-c.1)^2+(z.2-c.2)^2)
  fun_prop

theorem native_hofer_translated_radius_sq_hasFDerivAt (c z : P) :
    HasFDerivAt (fun w=>nativeHoferRadiusSq (w-c))
      ((2*(z.1-c.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ+
        (2*(z.2-c.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hS := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=z)).sub_const c.1).pow 2
  have hT := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=z)).sub_const c.2).pow 2
  have eS : ∀ x : P,ContinuousLinearMap.fst ℝ ℝ ℝ x=x.1 := fun _=>rfl
  have eT : ∀ x : P,ContinuousLinearMap.snd ℝ ℝ ℝ x=x.2 := fun _=>rfl
  simpa only [nativeHoferRadiusSq,Prod.fst_sub,Prod.snd_sub,eS,eT,Pi.add_def,
    show 2-1=(1:ℕ) by decide,pow_one,two_nsmul,two_mul] using hS.add hT

theorem native_hofer_translated_radius_sq_laplacian (c z : P) :
    nativeCylinderLaplacian (fun w=>nativeHoferRadiusSq (w-c)) z=4 := by
  let Q := fun w=>nativeHoferRadiusSq (w-c)
  have hS : l Q domainS=fun w=>2*(w.1-c.1) := by
    funext w
    unfold nativeCylinderPartial
    rw [(native_hofer_translated_radius_sq_hasFDerivAt c w).fderiv]
    simp [domainS,smul_eq_mul]
  have hT : l Q domainT=fun w=>2*(w.2-c.2) := by
    funext w
    unfold nativeCylinderPartial
    rw [(native_hofer_translated_radius_sq_hasFDerivAt c w).fderiv]
    simp [domainT,smul_eq_mul]
  change fderiv ℝ (l Q domainS) z domainS+fderiv ℝ (l Q domainT) z domainT=4
  have eS : fderiv ℝ (fun w : P=>2*(w.1-c.1)) z=(2:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=z)).sub_const c.1 |>.const_mul 2).fderiv
  have eT : fderiv ℝ (fun w : P=>2*(w.2-c.2)) z=(2:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=z)).sub_const c.2 |>.const_mul 2).fderiv
  rw [hS,hT,eS,eT]
  norm_num [domainS,domainT,smul_eq_mul]

theorem native_hofer_compact_planar_weak_maximum (f : P→ℝ) (c : P) (L : ℝ) (hL : 0≤L)
    {A U : Set P} (hA : IsCompact A) (hU : IsOpen U) (hUA : U⊆A)
    (hQ : ∀ y∈A,nativeHoferRadiusSq (y-c)≤L)
    (hCont : ContinuousOn f A) (hSmooth : ContDiffOn ℝ ∞ f U)
    (hLap : ∀ y∈U,0≤nativeCylinderLaplacian f y)
    (hB : ∀ y∈A,y∉U→f y≤0) :
    ∀ y∈A,f y≤0 := by
  intro x hx
  by_contra! hxPos
  let e := f x/(1+L)
  let Q := fun w=>nativeHoferRadiusSq (w-c)
  let g := fun w=>1*f w+e*Q w+(-e*L)
  have hDen : 0<1+L := by linarith
  have he : 0<e := div_pos hxPos hDen
  have hg : ContinuousOn g A :=
    ((hCont.const_mul 1).add (((native_hofer_translated_radius_sq_smooth c).continuous.continuousOn).const_mul e)).add continuousOn_const
  have hGS : ContDiffOn ℝ ∞ g U :=
    ((contDiffOn_const.mul hSmooth).add (contDiffOn_const.mul (native_hofer_translated_radius_sq_smooth c).contDiffOn)).add contDiffOn_const
  obtain ⟨p,hp,hMax⟩ := hA.exists_isMaxOn ⟨x,hx⟩ hg
  have hfx : e*(1+L)=f x := div_mul_cancel₀ _ hDen.ne'
  have hQx : 0≤Q x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgPos : 0<g x := by
    change 0<1*f x+e*Q x+(-e*L)
    rw [←hfx]
    nlinarith [mul_nonneg he.le hQx]
  have hpg : 0<g p := hgPos.trans_le (hMax hx)
  have hpU : p∈U := by
    by_contra hn
    have h := hB p hp hn
    have hqp := mul_le_mul_of_nonneg_left (hQ p hp) he.le
    change 0<1*f p+e*Q p+(-e*L) at hpg
    linarith
  have hLoc : IsLocalMax g p := mem_of_superset (hU.mem_nhds hpU) (fun y hy=>hMax (hUA hy))
  have hGPos : 0<nativeCylinderLaplacian g p := by
    rw [native_hofer_actual_laplacian_linear f Q 1 e (-e*L) hU hSmooth
      (native_hofer_translated_radius_sq_smooth c).contDiffOn p hpU,
      native_hofer_translated_radius_sq_laplacian]
    linarith [hLap p hpU]
  exact hGPos.not_ge (native_hofer_local_actual_laplacian_nonpos_at_max g hU hGS p hpU hLoc)

#print axioms native_hofer_local_actual_laplacian_nonpos_at_max
#print axioms native_hofer_actual_laplacian_linear
#print axioms native_hofer_translated_radius_sq_laplacian
#print axioms native_hofer_compact_planar_weak_maximum
end CannasHarness.Smooth.Ch11HoferNativeBoundary
