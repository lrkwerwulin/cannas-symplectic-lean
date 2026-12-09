import CannasHarness.CodexAIGCChapter30NativeMoserScaledPicardIFT

/-! A continuous local IVP already solving the actual equation is
identified with the smooth normalized Picard branch. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

noncomputable section
open scoped ContDiff Topology Interval
open Set Filter MeasureTheory

namespace CannasHarness.Smooth.Ch30NativeMoser

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

local notation "T" => NativePicardUnit

local instance : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc

private theorem nativeMulUnitTime_mem (s : ℝ) (t : T) :
    s*t.val ∈ Set.uIcc (0:ℝ) s := by
  by_cases h : 0 ≤ s
  · rw [Set.uIcc_of_le h]
    exact ⟨mul_nonneg h t.property.1,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 h⟩
  · have h' : s ≤ 0 := le_of_not_ge h
    rw [Set.uIcc_of_ge h']
    exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonpos_left t.property.2 h',
      mul_nonpos_of_nonpos_of_nonneg h' t.property.1⟩

/-- No parameter smoothness is assumed on the actual family. True
local trajectory derivatives and continuity at the zero-time base
point identify its germ with the smooth fixed-time Picard endpoint. -/
theorem nativeActualContinuousIVPGerm_contDiffAt (f : C(E,E)) (hf : ContDiff ℝ ∞ f)
    (Φ : E × ℝ → E) (x₀ : E) (hΦ : ContinuousAt Φ (x₀,0))
    (hsol : ∀ᶠ p in 𝓝 (x₀,(0:ℝ)), Φ (p.1,0) = p.1 ∧
      ∀ t ∈ Set.uIcc (0:ℝ) p.2,
        HasDerivAt (fun s => Φ (p.1,s)) (f (Φ (p.1,t))) t) :
    ContDiffAt ℝ ∞ Φ (x₀,0) := by
  classical
  let Good : E × ℝ → Prop := fun p => Φ (p.1,0) = p.1 ∧
    ∀ t ∈ Set.uIcc (0:ℝ) p.2,
      HasDerivAt (fun s => Φ (p.1,s)) (f (Φ (p.1,t))) t
  have hgood : ∀ᶠ p in 𝓝 (x₀,(0:ℝ)), Good p := hsol
  have hΦ₀ : Φ (x₀,0) = x₀ := hgood.self_of_nhds.1
  have hγ (p : E × ℝ) (hp : Good p) :
      Continuous (fun t : T => Φ (p.1,p.2*t.val)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have h := (hp.2 _ (nativeMulUnitTime_mem p.2 t)).continuousAt
    have hc : Continuous (fun t : T => p.2*t.val) :=
      continuous_const.mul continuous_subtype_val
    exact ContinuousAt.comp (g := fun s : ℝ => Φ (p.1,s))
      (f := fun t : T => p.2*t.val) (x := t) h hc.continuousAt
  let g : E × ℝ → C(T,E) := fun p =>
    if hp : Good p then ⟨fun t => Φ (p.1,p.2*t.val),hγ p hp⟩ else ContinuousMap.const T x₀
  have hge (p : E × ℝ) (hp : Good p) (t : T) : g p t = Φ (p.1,p.2*t.val) := by
    simp only [g,dif_pos hp,ContinuousMap.coe_mk]
  have hG : Tendsto g (𝓝 (x₀,(0:ℝ))) (𝓝 (ContinuousMap.const T x₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hin := hΦ (Metric.ball_mem_nhds (Φ (x₀,0)) hε)
    obtain ⟨δ,hδ,hδΦ⟩ := Metric.mem_nhds_iff.mp hin
    filter_upwards [hgood,Metric.ball_mem_nhds (x₀,(0:ℝ)) hδ] with p hp hpδ
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_lt_iff _ hε).mpr ?_
    intro t
    change ‖g p t - x₀‖ < ε
    rw [hge p hp t,← dist_eq_norm,← hΦ₀]
    apply hδΦ
    rw [Metric.mem_ball] at hpδ ⊢
    refine (show dist (p.1,p.2*t.val) (x₀,0) ≤ dist p (x₀,0) from ?_).trans_lt hpδ
    simp only [Prod.dist_eq]
    apply max_le_max le_rfl
    simp only [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg t.property.1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left t.property.2 (abs_nonneg p.2)
  obtain ⟨ψ,hψ,_,_,hu⟩ := nativePicardSmoothBranch f hf x₀
  let t₁ : T := ⟨1,by simp⟩
  let ev : C(T,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ t₁
  have hev : ContDiff ℝ ∞ ev := ContinuousLinearMap.contDiff
    (𝕜 := ℝ) (E := C(T,E)) (F := E) (n := ∞) ev
  have hsmooth : ContDiffAt ℝ ∞ (fun p => ψ p t₁) (x₀,0) :=
    hev.contDiffAt.comp (x₀,0) hψ
  apply hsmooth.congr_of_eventuallyEq
  have hs : Tendsto (fun p : E × ℝ => (p,g p)) (𝓝 (x₀,(0:ℝ)))
        (𝓝 ((x₀,(0:ℝ)),ContinuousMap.const T x₀)) := tendsto_id.prodMk_nhds hG
  filter_upwards [hgood,hs hu] with p hp huniq
  have heq (t : T) : g p t = p.1 + p.2 • (∫ τ in (0:ℝ)..t.val,
      f (g p (nativePicardUnitClamp τ))) := by
    let w : ℝ → E := fun τ => f (g p (nativePicardUnitClamp τ))
    let a : ℝ → E := fun τ => Φ (p.1,p.2*τ)
    have hw : Continuous w :=
      f.continuous.comp ((g p).continuous.comp nativePicardUnitClamp_continuous)
    have hda (τ : ℝ) (hτ : τ ∈ Set.uIcc (0:ℝ) t.val) :
        HasDerivAt a (p.2 • w τ) τ := by
      rw [Set.uIcc_of_le t.property.1] at hτ
      let r : T := ⟨τ,hτ.1,hτ.2.trans t.property.2⟩
      have hphys := hp.2 _ (nativeMulUnitTime_mem p.2 r)
      have hd : HasDerivAt (fun τ : ℝ => p.2*τ) p.2 τ := by
        simpa only [mul_one] using (hasDerivAt_id' τ).const_mul p.2
      have h := hphys.scomp τ hd
      have hweq : w τ = f (Φ (p.1,p.2*τ)) := by
        change f (g p (nativePicardUnitClamp r.val)) = _
        rw [nativePicardUnitClamp_val,hge p hp r]
      exact hweq.symm ▸ h
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hda
      ((hw.const_smul p.2).intervalIntegrable 0 t.val)
    rw [intervalIntegral.integral_smul] at hInt
    have hinit : a 0 = p.1 := by simpa only [a,mul_zero] using hp.1
    rw [hinit] at hInt
    rw [hge p hp t]
    change a t.val = p.1+p.2 • (∫ τ in (0:ℝ)..t.val, w τ)
    rw [hInt]; abel
  have hψg : ψ p = g p := huniq heq
  rw [hψg,hge p hp t₁]
  change Φ p = Φ (p.1,p.2*1)
  rw [mul_one]

end CannasHarness.Smooth.Ch30NativeMoser
