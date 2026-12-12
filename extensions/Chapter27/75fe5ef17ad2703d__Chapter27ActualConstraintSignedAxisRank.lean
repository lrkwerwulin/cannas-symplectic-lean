import CannasHarness.Chapter27ActualConstraintFixedChart

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch27ActualRegularLeaf

variable {E F Z : Type} {Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Two genuine smooth open charts that encode the SAME actual critical
slice transfer rank of a smooth constraint from one exact tangent slice
to the other. In particular, full rank in the fixed chart gives full
rank along the base coordinate of the true nonlinear signed chart. -/
theorem actual_constraint_rank_transfers_through_critical_slice
    (f : M → Y) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Y) ∞ f) (C : Set M)
    (p : M) (e : OpenPartialHomeomorph M E) (d : OpenPartialHomeomorph M (F × Z))
    (hpe : p ∈ e.source) (he0 : e p = 0)
    (hpd : p ∈ d.source) (hd0 : d p = 0)
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target)
    (hd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × Z) ∞ d d.source)
    (hdi : ContMDiffOn 𝓘(ℝ,F × Z) 𝓘(ℝ,E) ∞ d.symm d.target)
    (S : Submodule ℝ E)
    (hS : ∀ q ∈ e.source, q ∈ C ↔ e q ∈ S)
    (hZ : ∀ q ∈ d.source, q ∈ C ↔ (d q).2=0)
    (hA : Surjective ((fderiv ℝ (f ∘ e.symm) 0).comp S.subtypeL)) :
    Surjective ((fderiv ℝ (f ∘ d.symm) 0).comp (ContinuousLinearMap.inl ℝ F Z)) := by
  have heO : (0 : E)∈e.target := by simpa only [he0] using e.map_source hpe
  have hdO : (0 : F × Z)∈d.target := by simpa only [hd0] using d.map_source hpd
  have hp0 : e.symm (0 : E)=p := he0 ▸ e.left_inv hpe
  let U := e.target ∩ e.symm ⁻¹' d.source
  have hU : IsOpen U := e.symm.continuousOn.isOpen_inter_preimage e.open_target d.open_source
  have hU0 : (0 : E)∈U := ⟨heO,show e.symm (0 : E)∈d.source from hp0.symm ▸ hpd⟩
  let T : E → F × Z := d ∘ e.symm
  let J := fderiv ℝ T 0
  have hT0 : T 0 = 0 := (congrArg d hp0).trans hd0
  have hT : ContDiffOn ℝ ∞ T U :=
    (hd.comp (hi.mono inter_subset_left) (fun _ h => h.2)).contDiffOn
  have hJ : HasFDerivAt T J 0 :=
    ((hT 0 hU0).contDiffAt (hU.mem_nhds hU0)).differentiableAt (by simp) |>.hasFDerivAt
  let P := ContinuousLinearMap.snd ℝ F Z
  have hZS : (fun u : S => P (T u.1)) =ᶠ[𝓝 (0 : S)] fun _ => (0 : Z) := by
    have hS0 : ContinuousAt (S.subtypeL : S → E) 0 := S.subtypeL.continuous.continuousAt
    have hSU : ∀ᶠ u : S in 𝓝 (0 : S), (u : E)∈U := by
      exact hS0 (show U∈𝓝 (S.subtypeL 0) from (map_zero S.subtypeL).symm ▸ hU.mem_nhds hU0)
    filter_upwards [hSU] with u hu
    have hqe := e.map_target hu.1
    have hcrit : e.symm (u : E)∈C := (hS _ hqe).mpr (by rw [e.right_inv hu.1]; exact u.property)
    exact (hZ _ hu.2).mp hcrit
  have hDZS : HasFDerivAt (fun u : S => P (T u.1)) ((P.comp J).comp S.subtypeL) 0 := by
    have h1 := P.hasFDerivAt.comp (0 : E) hJ
    have h1' : HasFDerivAt (fun u : E => P (T u)) (P.comp J) (S.subtypeL 0) := by
      simpa only [map_zero,Function.comp_def] using h1
    exact h1'.comp (0 : S) S.subtypeL.hasFDerivAt
  have hDL : (P.comp J).comp S.subtypeL = 0 :=
    hDZS.fderiv.symm.trans (hZS.fderiv_eq.trans (hasFDerivAt_const (0 : Z) (0 : S)).fderiv)
  have hJR (u : S) : (J (u : E)).2=0 :=
    congrArg (fun L : S →L[ℝ] Z => L u) hDL
  let g₁ : E → Y := f ∘ e.symm
  let g₂ : F × Z → Y := f ∘ d.symm
  let A₁ := fderiv ℝ g₁ 0
  let A₂ := fderiv ℝ g₂ 0
  have hDiff : ContDiffOn ℝ ∞ g₂ d.target := (hf.comp_contMDiffOn hdi).contDiffOn
  have hA₂ : HasFDerivAt g₂ A₂ (T 0) := by
    rw [hT0]
    exact ((hDiff 0 hdO).contDiffAt (d.open_target.mem_nhds hdO)).differentiableAt (by simp) |>.hasFDerivAt
  have hG : g₂ ∘ T =ᶠ[𝓝 (0 : E)] g₁ := by
    filter_upwards [hU.mem_nhds hU0] with u hu
    exact congrArg f (d.left_inv hu.2)
  have hChain : A₂.comp J = A₁ := (hA₂.comp (0 : E) hJ).fderiv.symm.trans hG.fderiv_eq
  intro y
  obtain ⟨u,hu⟩ := hA y
  refine ⟨(J (u : E)).1,?_⟩
  change A₂ ((J (u : E)).1,0)=y
  have hPair : ((J (u : E)).1,0)=J (u : E) := Prod.ext rfl (hJR u).symm
  rw [hPair]
  exact (congrArg (fun L : E →L[ℝ] Y => L (u : E)) hChain).trans hu

#print axioms actual_constraint_rank_transfers_through_critical_slice
end CannasHarness.Smooth.Ch27ActualRegularLeaf
