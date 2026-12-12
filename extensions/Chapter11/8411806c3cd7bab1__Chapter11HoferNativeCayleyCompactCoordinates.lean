import CannasHarness.Chapter11HoferNativeCayleyConformalDerivatives
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! The genuine chart positions and actual Fréchet derivatives
converge on compact subsets of the closed canonical half-plane.
This is convergence of domain coordinates, not of the CR maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
noncomputable section
open Set Complex Filter Function
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM
abbrev NativeCayleyCartClosedLeft := {z : P // z.1≤0}
abbrev NativeCayleyNonNegParameter := ↥(Ici (0:ℝ))
local notation "HL" => NativeCayleyCartClosedLeft
local notation "NN" => NativeCayleyNonNegParameter

theorem native_cayley_prod_multiplier_continuous : Continuous nativeCayleyProdMultiplier := by
  have h (d : ℂ) : nativeCayleyProdMultiplier d =
      d.re • nativeCayleyProdMultiplier 1+d.im • nativeCayleyProdMultiplier Complex.I := by
    apply ContinuousLinearMap.ext
    intro v
    change nativeCayleyProdMultiplier d v=
      d.re • nativeCayleyProdMultiplier 1 v+d.im • nativeCayleyProdMultiplier Complex.I v
    rw [native_cayley_prod_multiplier_apply,native_cayley_prod_multiplier_apply,native_cayley_prod_multiplier_apply]
    rw [←Complex.equivRealProdCLM.map_smul,←Complex.equivRealProdCLM.map_smul,
      ←Complex.equivRealProdCLM.map_add]
    apply congrArg CE
    change Complex.equivRealProdCLM.symm v*d=(d.re:ℂ)*(Complex.equivRealProdCLM.symm v*1)+
      (d.im:ℂ)*(Complex.equivRealProdCLM.symm v*Complex.I)
    linear_combination -(Complex.equivRealProdCLM.symm v)*(Complex.re_add_im d)
  rw [show nativeCayleyProdMultiplier=fun d=>d.re • nativeCayleyProdMultiplier 1+
    d.im • nativeCayleyProdMultiplier Complex.I from funext h]
  exact (Complex.continuous_re.smul continuous_const).add (Complex.continuous_im.smul continuous_const)

private theorem native_cayley_compact_uniform_family
    {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {F : X→P→Y} (hF : Continuous (fun x : X×HL=>F x.1 x.2.val))
    {x : ℕ→X} {a : X} (hx : Tendsto x atTop (𝓝 a))
    {K : Set P} (hK : IsCompact K) (hHalf : ∀ z∈K,z.1≤0) :
    TendstoUniformlyOn (fun n=>F (x n)) (F a) atTop K := by
  let I : K→HL := fun z=>⟨z.val,hHalf z.val z.property⟩
  have hI : Continuous I := continuous_subtype_val.subtype_mk _
  let G : X→C(K,Y) := fun a₀=>⟨fun z=>F a₀ z.val,hF.comp (continuous_const.prodMk hI)⟩
  have hG : Continuous G :=
    ContinuousMap.continuous_of_continuous_uncurry G
      (hF.comp (continuous_fst.prodMk (hI.comp continuous_snd)))
  have hGT := hG.continuousAt.tendsto.comp hx
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hU := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hGT) univ isCompact_univ
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr (tendstoUniformlyOn_univ.mp hU)

theorem native_cayley_rescaled_compact_uniform_cartesian_jets
    {q : ℕ→ℂ} {h c : ℕ→ℝ} {q₀ : ℂ} {h₀ : ℝ} (hc₀ : ∀ n,0≤c n)
    (hq : Tendsto q atTop (𝓝 q₀)) (hh : Tendsto h atTop (𝓝 h₀))
    (hc : Tendsto c atTop (𝓝 0)) {K : Set P} (hK : IsCompact K) (hHalf : ∀ z∈K,z.1≤0) :
    TendstoUniformlyOn (fun n z=>(nativeCayleyDiskRescaled (q n) (h n) (c n) z,
      nativeCayleyProdMultiplier (nativeCayleyRescaledDeriv (q n) (c n) (Complex.equivRealProdCLM.symm z))))
      (fun z=>(nativeCayleyDiskRescaled q₀ h₀ 0 z,nativeCayleyProdMultiplier q₀)) atTop K := by
  let X := ℂ×ℝ×NN
  let F : X→P→P×(P→L[ℝ]P) := fun a z=>
    (nativeCayleyDiskRescaled a.1 a.2.1 a.2.2.val z,
      nativeCayleyProdMultiplier (nativeCayleyRescaledDeriv a.1 a.2.2.val (Complex.equivRealProdCLM.symm z)))
  let x : ℕ→X := fun n=>(q n,h n,⟨c n,hc₀ n⟩)
  let a : X := (q₀,h₀,⟨0,by simp⟩)
  have hcs : Tendsto (fun n=>(⟨c n,hc₀ n⟩ : NN)) atTop (𝓝 ⟨0,by simp⟩) := tendsto_subtype_rng.mpr hc
  have hx : Tendsto x atTop (𝓝 a) := hq.prodMk_nhds (hh.prodMk_nhds hcs)
  have hC : Continuous (fun w : X×HL=>(w.1.2.2.val:ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst.snd.snd)
  have hHH : Continuous (fun w : X×HL=>(w.1.2.1:ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst.snd.fst
  have hZ : Continuous (fun w : X×HL=>Complex.equivRealProdCLM.symm w.2.val) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hD : Continuous (fun w : X×HL=>nativeCayleyDenom w.1.2.2.val (Complex.equivRealProdCLM.symm w.2.val)) :=
    continuous_const.sub (hC.mul hZ)
  have hNz (w : X×HL) : nativeCayleyDenom w.1.2.2.val (Complex.equivRealProdCLM.symm w.2.val)≠0 :=
    native_cayley_denominator_ne_zero w.1.2.2.property w.2.property
  have hPair : Continuous (fun w : X×HL=>F w.1 w.2.val) :=
    (Complex.equivRealProdCLM.continuous.comp (continuous_fst.fst.mul (hHH.add (hZ.div hD hNz)))).prodMk
      (native_cayley_prod_multiplier_continuous.comp (continuous_fst.fst.div (hD.pow 2)
        (fun w=>pow_ne_zero _ (hNz w))))
  have hU := native_cayley_compact_uniform_family hPair hx hK hHalf
  have heq : F a=fun z=>(nativeCayleyDiskRescaled q₀ h₀ 0 z,nativeCayleyProdMultiplier q₀) := by
    funext z
    change (nativeCayleyDiskRescaled q₀ h₀ 0 z,
      nativeCayleyProdMultiplier (nativeCayleyRescaledDeriv q₀ 0 (Complex.equivRealProdCLM.symm z)))=_
    simp [nativeCayleyRescaledDeriv,nativeCayleyDenom]
  rw [heq] at hU
  exact hU

theorem native_cayley_radial_parameters_tendsto
    {r : ℝ} (hr : 0<r) {b : ℕ→P} {ρ : ℕ→ℝ} {p : P} {d : ℝ}
    (hρ₀ : ∀ n,0<ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 p)) (hp : p∈nativeRoundBoundary r)
    (hD : Tendsto (fun n=>nativeRoundBoundaryOffset r (ρ n) (b n)) atTop (𝓝 d)) :
    Tendsto (fun n=>nativeCayleyRadialDir (b n)) atTop
      (𝓝 (Complex.equivRealProdCLM.symm p/(r:ℂ))) ∧
    Tendsto (fun n=>(r-‖Complex.equivRealProdCLM.symm (b n)‖)/ρ n) atTop (𝓝 (d/r)) ∧
    Tendsto (fun n=>nativeCayleyScale r (ρ n)) atTop (𝓝 0) := by
  let s : ℕ→ℝ := fun n=>‖Complex.equivRealProdCLM.symm (b n)‖
  have hB := Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp hb
  have hS : Tendsto s atTop (𝓝 r) := native_round_circle_complex_norm hr hp ▸ hB.norm
  have hQ := hB.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hS) (ofReal_ne_zero.mpr hr.ne')
  have hSpos := hS.eventually (Ioi_mem_nhds hr)
  have hEq : (fun n=>Complex.equivRealProdCLM.symm (b n)/(s n:ℂ))=ᶠ[atTop]
      (fun n=>nativeCayleyRadialDir (b n)) := by
    filter_upwards [hSpos] with n hn
    have hNE : Complex.equivRealProdCLM.symm (b n)≠0 := norm_pos_iff.mp hn
    simp [nativeCayleyRadialDir,hNE,s]
  have hOff : (fun n=>(r-s n)/ρ n)=fun n=>2*nativeRoundBoundaryOffset r (ρ n) (b n)/(r+s n) := by
    funext n
    have hSn : 0<r+s n := add_pos_of_pos_of_nonneg hr (norm_nonneg _)
    rw [nativeRoundBoundaryOffset,native_round_radius_sq_of_prod]
    change _=2*((r^2-(s n)^2)/(2*ρ n))/(r+s n)
    field_simp [(hρ₀ n).ne',hSn.ne']; ring
  have hRS : Tendsto (fun n=>r+s n) atTop (𝓝 (r+r)) := tendsto_const_nhds.add hS
  have hO := ((tendsto_const_nhds (x:=(2:ℝ))).mul hD).div hRS (show r+r≠0 from (add_pos hr hr).ne')
  have hVal : 2*d/(r+r)=d/r := by field_simp [hr.ne', (add_pos hr hr).ne']; ring
  have hO' : Tendsto (fun n=>(r-s n)/ρ n) atTop (𝓝 (d/r)) := by rw [hOff,←hVal]; exact hO
  have hC : Tendsto (fun n=>nativeCayleyScale r (ρ n)) atTop (𝓝 0) := by
    simpa only [nativeCayleyScale,zero_div] using
      hρ.div_const (2*r)
  exact ⟨hQ.congr' hEq,hO',hC⟩

theorem native_cayley_limit_cartesian_normal {r : ℝ} (hr : 0<r) {p : P}
    (hp : p∈nativeRoundBoundary r) (d : ℝ) (z : P) :
    nativeRoundNormalEval p (nativeCayleyDiskRescaled (Complex.equivRealProdCLM.symm p/(r:ℂ)) (d/r) 0 z)
      =d+r*z.1 := by
  have hpS : p.1^2+p.2^2=r^2 := hp
  unfold nativeCayleyDiskRescaled nativeCayleyRescaled nativeCayleyDenom nativeRoundNormalEval
  simp only [ofReal_zero, zero_mul, sub_zero, div_one, Complex.equivRealProdCLM_apply,
    mul_re, mul_im, div_ofReal_re, div_ofReal_im, add_re, add_im, ofReal_re, ofReal_im, zero_add,
    Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
  calc
    _=(p.1^2+p.2^2)/r*(d/r+z.1) := by ring
    _=_ := by rw [hpS]; field_simp [hr.ne']

#print axioms native_cayley_rescaled_compact_uniform_cartesian_jets
#print axioms native_cayley_radial_parameters_tendsto
#print axioms native_cayley_limit_cartesian_normal
end CannasHarness.Smooth.Ch11HoferNativeBubble
