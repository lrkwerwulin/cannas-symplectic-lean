import CannasHarness.Chapter11ViterboCompactPalaisSmale

/-! A compact operator plus a genuine positive degree-one nonlinear
tail has a uniform residual gap unless there is a nonzero actual
fixed point at infinity. This is the compactness alternative needed
for the flat radial Hamiltonian, not a linear spectral re-labeling. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology
open scoped NNReal

namespace CannasHarness.Smooth.Ch11ViterboNonlinearHomogeneousCompactness
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem viterbo_compact_homogeneous_nonlinear_gap
    (K : X→L[ℝ]X) (hK : IsCompactOperator K) (F : X→X)
    (hF : Continuous F) (hHom : ∀ (a : ℝ),0<a→∀x,F (a•x)=a•F x)
    (hNo : ∀x,F (K x)=x→x=0) :
    ∃ c : ℝ,0<c ∧ ∀x,c*‖x‖≤‖x-F (K x)‖ := by
  have hs : ∃ c : ℝ,0<c ∧ ∀ w : X,‖w‖=1→c≤‖w-F (K w)‖ := by
    by_contra! h
    let δ : ℕ→ℝ := fun n=>1/((n:ℝ)+1)
    have hδ (n : ℕ) : 0<δ n := div_pos zero_lt_one (by positivity)
    choose w hw hD using fun n : ℕ=>h (δ n) (hδ n)
    obtain ⟨C,hC,hCK⟩ := hK.image_closedBall_subset_compact 1
    have hwC (n : ℕ) : K (w n)∈C :=
      hCK ⟨w n,by simpa only [Metric.mem_closedBall,dist_zero_right,hw] using
        (le_refl (1:ℝ)),rfl⟩
    obtain ⟨z,_,σ,hσ,hKσ⟩ := hC.tendsto_subseq hwC
    have hR : Tendsto (fun n=>w n-F (K (w n))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hD n).le)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    let x := F z
    have hFσ := (hF.continuousAt : ContinuousAt F z).tendsto.comp hKσ
    have hwσ : Tendsto (w∘σ) atTop (𝓝 x) := by
      have hh := (hR.comp hσ.tendsto_atTop).add hFσ
      change Tendsto (fun n=>(w (σ n)-F (K (w (σ n))))+F (K (w (σ n)))) atTop (𝓝 (0+x)) at hh
      simpa only [sub_add_cancel,zero_add,Function.comp_def] using hh
    have hz : K x=z := tendsto_nhds_unique (K.continuous.continuousAt.tendsto.comp hwσ) hKσ
    have hNx : ‖x‖=1 := by
      have hNorm := continuous_norm.continuousAt.tendsto.comp hwσ
      have hOne : Tendsto (fun n=>‖w (σ n)‖) atTop (𝓝 1) := by
        simpa only [hw] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1))
      exact tendsto_nhds_unique hNorm hOne
    have hx0 : x=0 := hNo x (by rw [hz])
    rw [hx0,norm_zero] at hNx
    exact zero_ne_one hNx
  obtain ⟨c,hc,hS⟩ := hs
  refine ⟨c,hc,fun x=>?_⟩
  by_cases hx : x=0
  · subst x
    simp only [norm_zero,mul_zero,norm_nonneg]
  · let a := ‖x‖⁻¹
    have hxa : 0<‖x‖ := norm_pos_iff.mpr hx
    have ha : 0<a := inv_pos.mpr hxa
    have hsx : ‖a•x‖=1 := by
      rw [norm_smul,Real.norm_of_nonneg ha.le]
      exact inv_mul_cancel₀ hxa.ne'
    have he := hS (a•x) hsx
    rw [map_smul,hHom a ha,←smul_sub,norm_smul,Real.norm_of_nonneg ha.le] at he
    change c≤‖x‖⁻¹*‖x-F (K x)‖ at he
    rw [inv_mul_eq_div] at he
    exact (le_div_iff₀ hxa).mp he

theorem viterbo_compact_nonlinear_residual_subsequence
    (K : X→L[ℝ]X) (hK : IsCompactOperator K)
    (Q N F : X→X) (hQN : LeftInverse Q N) (hNQ : RightInverse Q N) (hQ : Continuous Q)
    {L : ℝ≥0} (hF : LipschitzWith L F) (hHom : ∀ (a : ℝ),0<a→∀x,F (a•x)=a•F x)
    (hNo : ∀x,F (K x)=x→x=0)
    {B : ℝ} (hB : ∀u,‖Q u-F u‖≤B) (u : ℕ→X)
    (hRes : Tendsto (fun n=>N (u n)-K (u n)) atTop (𝓝 0)) :
    ∃ x : X,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 x) ∧ N x=K x := by
  obtain ⟨c,hc,hGap⟩ := viterbo_compact_homogeneous_nonlinear_gap K hK F hF.continuous hHom hNo
  obtain ⟨R,hR⟩ := (Metric.isBounded_range_of_tendsto _ hRes).exists_norm_le
  have hBound (n : ℕ) : ‖u n‖≤(B+(L:ℝ)*R)/c := by
    have hE : u n-F (K (u n))=(Q (N (u n))-F (N (u n)))+(F (N (u n))-F (K (u n))) := by
      rw [hQN (u n)]
      abel
    have hD := hF.dist_le_mul (N (u n)) (K (u n))
    simp only [dist_eq_norm] at hD
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm ‖u n‖ c]
    refine (hGap (u n)).trans ?_
    rw [hE]
    exact (norm_add_le _ _).trans (add_le_add (hB _)
      (hD.trans (mul_le_mul_of_nonneg_left (hR _ ⟨n,rfl⟩) (NNReal.coe_nonneg L))))
  obtain ⟨C,hC,hCK⟩ := hK.image_closedBall_subset_compact ((B+(L:ℝ)*R)/c)
  have huC (n : ℕ) : K (u n)∈C :=
    hCK ⟨u n,by simpa only [Metric.mem_closedBall,dist_zero_right] using hBound n,rfl⟩
  obtain ⟨z,_,σ,hσ,hKσ⟩ := hC.tendsto_subseq huC
  have hNσ : Tendsto (fun n=>N (u (σ n))) atTop (𝓝 z) := by
    have hh := (hRes.comp hσ.tendsto_atTop).add hKσ
    change Tendsto (fun n=>(N (u (σ n))-K (u (σ n)))+K (u (σ n))) atTop (𝓝 (0+z)) at hh
    simpa only [sub_add_cancel,zero_add] using hh
  let x := Q z
  have hu : Tendsto (u∘σ) atTop (𝓝 x) := by
    have h := (hQ.continuousAt : ContinuousAt Q z).tendsto.comp hNσ
    change Tendsto (fun n=>Q (N (u (σ n)))) atTop (𝓝 x) at h
    have hh : (fun n=>Q (N (u (σ n))))=u∘σ := funext fun n=>hQN (u (σ n))
    rwa [hh] at h
  have he : K x=z := tendsto_nhds_unique (K.continuous.continuousAt.tendsto.comp hu) hKσ
  exact ⟨x,σ,hσ,hu,(hNQ z).trans he.symm⟩

#print axioms viterbo_compact_homogeneous_nonlinear_gap
#print axioms viterbo_compact_nonlinear_residual_subsequence
end CannasHarness.Smooth.Ch11ViterboNonlinearHomogeneousCompactness
