import CannasHarness.Chapter11ViterboActualNonresonantHamiltonianCutoff

/-! A convex cutoff of a genuine local Hamiltonian. A compact plateau
covers all points where the two input energies might fall on opposite
sides of the calibrated threshold. The level is preserved globally. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold NNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualConvexThresholdCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_actual_convex_plateau_cutoff {K W : Set E} (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K⊆W) :
    ∃ (U : Set E) (χ : E→ℝ), IsOpen U ∧ K⊆U ∧ ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ tsupport χ⊆W ∧ (∀ x : E,χ x∈Icc 0 1) ∧ EqOn χ 1 U := by
  obtain ⟨V₀,hV₀,hKV₀,hV₀W⟩ := hK.exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hKW)
  obtain ⟨V₁,hV₁,hKV₁,hVc₁⟩ := exists_isOpen_superset_and_isCompact_closure hK
  let V := V₀∩V₁
  have hV : IsOpen V := hV₀.inter hV₁
  have hKV : K⊆V := subset_inter hKV₀ hKV₁
  have hVcw : closure V⊆W := (closure_mono inter_subset_left).trans hV₀W
  have hVc : IsCompact (closure V) :=
    hVc₁.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
  obtain ⟨U,hU,hKU,hUV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  obtain ⟨χ,hχ,hχBound,hSup,hOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞)) (𝓘(ℝ,E)) hV isClosed_closure hUV
  have hTs : tsupport χ=closure V := by rw [tsupport,hSup]
  refine ⟨U,χ,hU,hKU,hχ.contDiff,?_,hTs ▸ hVcw,fun x=>hχBound (mem_range_self x),?_⟩
  · change IsCompact (tsupport χ)
    rwa [hTs]
  · intro x hx
    exact (hOne x).mp (subset_closure hx)

theorem actual_viterbo_convex_threshold_cutoff
    {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K⊆W)
    (g : E→ℝ) (hG : ContDiffOn ℝ ∞ g W) (ell : ℝ≥0) (c : ℝ)
    (hSide : ∀ x∉K,
      (g x<c ∧ ((ell:ℝ)/2)*‖x‖^2<c) ∨ (c<g x ∧ c<((ell:ℝ)/2)*‖x‖^2)) :
    ∃ (U : Set E) (f : E→ℝ),IsOpen U ∧ K⊆U ∧ ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧ tsupport f⊆W ∧
      EqOn (Ch11ViterboActualQuadraticTailGradient.actualViterboQuadraticTailHamiltonian ell f) g U ∧
      {x : E | Ch11ViterboActualQuadraticTailGradient.actualViterboQuadraticTailHamiltonian ell f x=c}
        ={x | g x=c} := by
  obtain ⟨U,χ,hU,hKU,hχ,hχK,hχW,hχB,hχOne⟩ := exists_actual_convex_plateau_cutoff hK hW hKW
  let Q : E→ℝ := fun x=>((ell:ℝ)/2)*‖x‖^2
  let f : E→ℝ := fun x=>χ x*(g x-Q x)
  have hQ : ContDiff ℝ ∞ Q := contDiff_const.mul (contDiff_norm_sq ℝ (E:=E))
  have hF : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈W
    · exact hχ.contDiffAt.mul ((hG.contDiffAt (hW.mem_nhds hx)).sub hQ.contDiffAt)
    · have hNot : x∉tsupport χ := fun h=>hx (hχW h)
      have hn : (tsupport χ)ᶜ∈𝓝 x :=
        (isClosed_closure : IsClosed (tsupport χ)).isOpen_compl.mem_nhds hNot
      have he : f=ᶠ[𝓝 x] (fun _ : E=>0) := by
        filter_upwards [hn] with y hy
        have hz : χ y=0 := by
          by_contra hne
          exact hy (subset_closure hne)
        change χ y*(g y-Q y)=0
        rw [hz,zero_mul]
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq he
  let H := Ch11ViterboActualQuadraticTailGradient.actualViterboQuadraticTailHamiltonian ell f
  have hAgree : EqOn H g U := by
    intro x hx
    change χ x*(g x-Q x)+Q x=g x
    have ho : χ x=1 := hχOne hx
    rw [ho,one_mul,sub_add_cancel]
  have hNot (x : E) (hx : x∉K) : H x≠c ∧ g x≠c := by
    have hE : H x-c=χ x*(g x-c)+(1-χ x)*(Q x-c) := by
      change χ x*(g x-Q x)+Q x-c=_
      ring
    have hb := hχB x
    have hχ0 : 0≤χ x := hb.1
    have hχ1 : 0≤1-χ x := sub_nonneg.mpr hb.2
    rcases hSide x hx with ⟨hg,hq⟩|⟨hg,hq⟩
    · have hG' : g x-c<0 := sub_neg.mpr hg
      have hQ' : Q x-c<0 := sub_neg.mpr hq
      have hLt : H x-c<0 := by
        rw [hE]
        by_cases hp : 0<χ x
        · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hp hG')
            (mul_nonpos_of_nonneg_of_nonpos hχ1 hQ'.le)
        · have ht : χ x=0 := le_antisymm (le_of_not_gt hp) hχ0
          simpa only [ht,zero_mul,sub_zero,one_mul,zero_add] using hQ'
      exact ⟨(sub_neg.mp hLt).ne,hg.ne⟩
    · have hG' : 0<g x-c := sub_pos.mpr hg
      have hQ' : 0<Q x-c := sub_pos.mpr hq
      have hGt : 0<H x-c := by
        rw [hE]
        by_cases hp : 0<χ x
        · exact add_pos_of_pos_of_nonneg (mul_pos hp hG') (mul_nonneg hχ1 hQ'.le)
        · have ht : χ x=0 := le_antisymm (le_of_not_gt hp) hχ0
          simpa only [ht,zero_mul,sub_zero,one_mul,zero_add] using hQ'
      exact ⟨(sub_pos.mp hGt).ne',hg.ne'⟩
  refine ⟨U,f,hU,hKU,hF,hχK.mul_right,tsupport_mul_subset_left.trans hχW,hAgree,?_⟩
  ext x
  change H x=c ↔ g x=c
  by_cases hx : x∈K
  · rw [hAgree (hKU hx)]
  · have he := hNot x hx
    exact ⟨fun h=>(he.1 h).elim,fun h=>(he.2 h).elim⟩

#print axioms actual_viterbo_convex_threshold_cutoff
end CannasHarness.Smooth.Ch11ViterboActualConvexThresholdCutoff
