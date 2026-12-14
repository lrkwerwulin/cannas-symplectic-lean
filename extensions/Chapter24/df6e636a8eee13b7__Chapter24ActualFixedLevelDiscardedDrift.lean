import CannasHarness.Chapter24ActualCyclicProjectedDomain

/-! Cannas §24.2 b006: descend the original last-momentum derivative,
not a separately supplied velocity. Connectedness is only required in
the actual erased-position fibers at the chosen level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Function Filter
open scoped ContDiff Topology

namespace CannasHarness.Chapter24ActualFixedLevelDiscardedDrift
open Chapter24ActualDarbouxReductionRows Chapter24ActualCyclicRectangleFactor
  Chapter24ActualCyclicProjectedDomain

variable {n : ℕ}

/-- The book's actual fixed-level projection, with no chosen anchor. -/
def cyclicLevelBase (U : Set (Full n)) (c : ℝ) : Set (Reduced n) :=
  {r | ∃ a, fixedSlice a c r ∈ U}

/-- The literal original signed scalar drift at a full phase point. -/
def originalDiscardedDrift (H : Full n → ℝ) (z : Full n) : ℝ :=
  fderiv ℝ H z (lastMomentum : Full n)

private theorem momentumSlice_hasDerivAt (r : Reduced n) (a c : ℝ) :
    HasDerivAt (fun t => fixedSlice a t r) (lastMomentum : Full n) c := by
  exact HasFDerivAtFilter.prodMk
    (HasFDerivAtFilter.prodMk (hasDerivAt_const c r.1) (hasDerivAt_const c a))
    (HasFDerivAtFilter.prodMk (hasDerivAt_const c r.2) (hasDerivAt_id' c))

private theorem lastMomentum_is_anchor_derivative
    {U : Set (Full n)} (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (r : Reduced n) (a c : ℝ) (ha : fixedSlice a c r ∈ U) :
    originalDiscardedDrift H (fixedSlice a c r) =
      fderiv ℝ (anchorHamiltonian H a) (r,c) ((0,1) : Reduced n × ℝ) := by
  have hA : (fun t => H (fixedSlice a t r)) = anchorHamiltonian H a ∘ (fun t => (r,t)) := rfl
  have hH₁ := ((hH.differentiableOn (by simp) _ ha).differentiableAt
    (hU.mem_nhds ha)).hasFDerivAt.comp_hasDerivAt c (momentumSlice_hasDerivAt r a c)
  have hJ : HasDerivAt (fun t => (r,t)) ((0,1) : Reduced n × ℝ) c :=
    (hasDerivAt_const c r).prodMk (hasDerivAt_id' c)
  have hA₁ : ContDiffOn ℝ ∞ (anchorHamiltonian H a) ((anchorRealSection a) ⁻¹' U) := by
    have hs : ContDiff ℝ ∞ (anchorRealSection a : Reduced n × ℝ → Full n) :=
      (contDiff_fst.fst.prodMk contDiff_const).prodMk (contDiff_fst.snd.prodMk contDiff_snd)
    exact hH.comp hs.contDiffOn (fun _ hx => hx)
  have hs : IsOpen ((anchorRealSection a : Reduced n × ℝ → Full n) ⁻¹' U) := by
    exact hU.preimage
      ((continuous_fst.fst.prodMk continuous_const).prodMk (continuous_fst.snd.prodMk continuous_snd))
  have ha' : (r,c) ∈ ((anchorRealSection a : Reduced n × ℝ → Full n) ⁻¹' U) := ha
  have hA₂ := ((hA₁.differentiableOn (by simp) _ ha').differentiableAt
    (hs.mem_nhds ha')).hasFDerivAt.comp_hasDerivAt c hJ
  have hA₃ := hH₁.deriv
  change deriv (fun t => H (fixedSlice a t r)) c = originalDiscardedDrift H (fixedSlice a c r) at hA₃
  rw [hA,hA₂.deriv] at hA₃
  exact hA₃.symm

/-- Section-independent last momentum derivative even when nonselected
nearby levels might have disconnected erased-position fibers. -/
theorem originalDiscardedDrift_eq_across_actual_fixed_fiber
    {U : Set (Full n)} (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (lastPosition : Full n) = 0)
    (r : Reduced n) (c a b : ℝ)
    (hc : IsPreconnected (actualCyclicFiber U (r,c)))
    (ha : fixedSlice a c r ∈ U) (hb : fixedSlice b c r ∈ U) :
    originalDiscardedDrift H (fixedSlice a c r) = originalDiscardedDrift H (fixedSlice b c r) := by
  obtain ⟨O,_,hp,_,_,_,hd⟩ := actual_cyclic_sections_agree_near hU H hH hzero (r,c) a b
    (hc.ordConnected.uIcc_subset ha hb)
  rw [lastMomentum_is_anchor_derivative hU H hH r a c ha,
    lastMomentum_is_anchor_derivative hU H hH r b c hb,hd hp]

theorem originalDiscardedDrift_smoothOn_ambient
    {U : Set (Full n)} (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U) :
    ContDiffOn ℝ ∞ (originalDiscardedDrift H) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hH).2.clm_apply contDiffOn_const

/-- The unique actual drift on the full original projected open base.
A local smooth section suffices over every point; no single section or
smooth descended family over other momentum levels is required. -/
theorem actual_fixed_level_smooth_discarded_drift
    {U : Set (Full n)} (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (lastPosition : Full n) = 0)
    (c : ℝ) (hconn : ∀ r : Reduced n, IsPreconnected (actualCyclicFiber U (r,c))) :
    ∃ V : Reduced n → ℝ, ContDiffOn ℝ ∞ V (cyclicLevelBase U c) ∧
      (∀ r a, fixedSlice a c r ∈ U → V r = originalDiscardedDrift H (fixedSlice a c r)) ∧
      ∀ W : Reduced n → ℝ,
        (∀ r a, fixedSlice a c r ∈ U → W r = originalDiscardedDrift H (fixedSlice a c r)) →
        EqOn W V (cyclicLevelBase U c) := by
  classical
  let V : Reduced n → ℝ := fun r =>
    if hr : r ∈ cyclicLevelBase U c then
      originalDiscardedDrift H (fixedSlice (Classical.choose hr) c r) else 0
  have he (r : Reduced n) (a : ℝ) (ha : fixedSlice a c r ∈ U) :
      V r = originalDiscardedDrift H (fixedSlice a c r) := by
    have hr : r ∈ cyclicLevelBase U c := ⟨a,ha⟩
    rw [show V r = originalDiscardedDrift H (fixedSlice (Classical.choose hr) c r) from dif_pos hr]
    exact originalDiscardedDrift_eq_across_actual_fixed_fiber hU H hH hzero r c
      (Classical.choose hr) a (hconn r) (Classical.choose_spec hr) ha
  refine ⟨V,?_,he,?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    rintro r ⟨a,ha⟩
    have hs : ContDiff ℝ ∞ (fixedSlice a c : Reduced n → Full n) :=
      (contDiff_fst.prodMk contDiff_const).prodMk (contDiff_snd.prodMk contDiff_const)
    let O := (fixedSlice a c : Reduced n → Full n) ⁻¹' U
    have hO : IsOpen O := hU.preimage hs.continuous
    have hlocal : ContDiffOn ℝ ∞ (originalDiscardedDrift H ∘ fixedSlice a c) O :=
      (originalDiscardedDrift_smoothOn_ambient hU H hH).comp hs.contDiffOn (fun _ hq => hq)
    exact ⟨O,hO,ha,(hlocal.mono inter_subset_right).congr (fun q hq => he q a hq.2)⟩
  · rintro W hW r ⟨a,ha⟩
    exact (hW r a ha).trans (he r a ha).symm

/-- Full original tangent from the actual fixed-level reduced
Hamiltonian and descended drift, without any extension K across levels
or any supplied equality of derivatives on unknown charts. -/
theorem actual_fixed_level_hamilton_pairing
    {U : Set (Full n)} (hU : IsOpen U) (H : Full n → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z (lastPosition : Full n) = 0)
    (K V : Reduced n → ℝ) (c : ℝ)
    (hK : ∀ r a, fixedSlice a c r ∈ U → K r = H (fixedSlice a c r))
    (hV : ∀ r a, fixedSlice a c r ∈ U → V r = originalDiscardedDrift H (fixedSlice a c r))
    (r Y : Reduced n) (a : ℝ) (ha : fixedSlice a c r ∈ U)
    (hY : ∀ v, reducedDarboux Y v = fderiv ℝ K r v) (w : Full n) :
    fullDarboux ((Y.1,V r),(Y.2,0)) w = fderiv ℝ H (fixedSlice a c r) w := by
  have hloc : K =ᶠ[𝓝 r] restrictedHamiltonian H a c := by
    have ho : IsOpen ((fixedSlice a c : Reduced n → Full n) ⁻¹' U) :=
      hU.preimage (continuous_iff_continuousAt.mpr fun q => (fixedSlice_hasFDerivAt a c q).continuousAt)
    have hr : r ∈ ((fixedSlice a c : Reduced n → Full n) ⁻¹' U) := ha
    filter_upwards [ho.mem_nhds hr] with q hq
    exact hK q a hq
  have hHd := ((hH.differentiableOn (by simp) _ ha).differentiableAt (hU.mem_nhds ha)).hasFDerivAt
  have hD := restrictedHamiltonian_hasFDerivAt H a c r _ hHd
  have hsplit : w = fixedSliceL (retained w) + w.1.2 • (lastPosition : Full n) +
      w.2.2 • (lastMomentum : Full n) := by
    obtain ⟨⟨x,s⟩,⟨y,t⟩⟩ := w
    simp [fixedSliceL,retained,lastPosition,lastMomentum]
  change reducedDarboux Y (retained w) + V r * w.2.2 - w.1.2 * 0 = _
  rw [mul_zero,sub_zero,hY,hloc.fderiv_eq,hD.fderiv,hV r a ha]
  conv_rhs => rw [hsplit,map_add,map_add,map_smul,map_smul]
  simp only [ContinuousLinearMap.comp_apply,originalDiscardedDrift,hzero _ ha,smul_eq_mul,mul_zero,add_zero]
  rw [mul_comm (fderiv ℝ H (fixedSlice a c r) (lastMomentum : Full n))]

#print axioms originalDiscardedDrift_eq_across_actual_fixed_fiber
#print axioms originalDiscardedDrift_smoothOn_ambient
#print axioms actual_fixed_level_smooth_discarded_drift
#print axioms actual_fixed_level_hamilton_pairing
end CannasHarness.Chapter24ActualFixedLevelDiscardedDrift
