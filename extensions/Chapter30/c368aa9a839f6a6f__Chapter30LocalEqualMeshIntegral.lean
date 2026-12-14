import CannasHarness.Chapter11ActualSmoothMeshParametricLimit

/-! The same genuine equal-mesh integration as the exact prior
compact-block proof, but with an OPEN strip containing only the actual
closed unit-clock product of the spatial domain. No extension of the
input beyond the strip, realization by a supplied integral, or
boundary differentiability hypothesis is needed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section
namespace Cannas.ActualCoisotropicAffine

open Set Filter CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped Topology ContDiff BigOperators

universe u
variable {V E : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "I" => Icc (0 : ℝ) 1

omit [NormedSpace ℝ V] in
theorem local_mesh_pointwise {F : V × ℝ → E} [CompleteSpace E] {T : Set (V × ℝ)}
    (hF : ContinuousOn F T) {x : V} (hx : ({x} : Set V) ×ˢ I ⊆ T) :
    Tendsto (fun n : ℕ => meshAverage (fun t => F (x,t)) (n+1)) atTop
      (𝓝 (jointMeshLimit F x)) :=
  (actual_joint_mesh_limit_uniform_on_compact (isCompact_singleton (x := x))
    (hF.mono hx)).tendsto_at (Set.mem_singleton x)

theorem local_mesh_spatial_contDiff {k k' : ℕ∞ω} {F : V × ℝ → E} {T : Set (V × ℝ)}
    (hT : IsOpen T) (hF : ContDiffOn ℝ k' F T) (hk : k+1 ≤ k') :
    ContDiffOn ℝ k (jointMeshSpatialDerivative F) T := by
  let J := ContinuousLinearMap.inl ℝ V ℝ
  exact ((ContinuousLinearMap.compL ℝ V (V × ℝ) E).flip J).contDiff.comp_contDiffOn
    (hF.fderiv_of_isOpen hT hk)

theorem local_finite_mesh_hasFDerivAt {F : V × ℝ → E} {T : Set (V × ℝ)}
    (hT : IsOpen T) (hF : DifferentiableOn ℝ F T) {x : V}
    (hx : ({x} : Set V) ×ˢ I ⊆ T) {n : ℕ} (hn : 0 < n) :
    HasFDerivAt (fun y => meshAverage (fun t => F (y,t)) n)
      (meshAverage (fun t => jointMeshSpatialDerivative F (x,t)) n) x := by
  refine (HasFDerivAt.fun_sum (u := Finset.range n) (fun i hi => ?_)).const_smul _
  have hxi : (x,meshPoint n i) ∈ T :=
    hx ⟨Set.mem_singleton x,actual_mesh_cell_left_mem hn (Finset.mem_range.1 hi)⟩
  exact actual_spatial_slice_hasFDerivAt ((hF _ hxi).differentiableAt (hT.mem_nhds hxi))

private theorem local_mesh_compact_neighborhood [FiniteDimensional ℝ V] {U : Set V}
    (hU : IsOpen U) {x : V} (hx : x ∈ U) :
    ∃ (B K : Set V), IsOpen B ∧ x ∈ B ∧ IsCompact K ∧ B ⊆ K ∧ K ⊆ U := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨Metric.ball x (r/2), Metric.closedBall x (r/2), Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hr), isCompact_closedBall _ _,
    Metric.ball_subset_closedBall, ?_⟩
  exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hb

variable [FiniteDimensional ℝ V] [CompleteSpace E]

theorem local_mesh_limit_continuousOn {F : V × ℝ → E} {U : Set V} {T : Set (V × ℝ)}
    (hU : IsOpen U) (hStrip : U ×ˢ I ⊆ T) (hF : ContinuousOn F T) :
    ContinuousOn (jointMeshLimit F) U := by
  intro x hx
  obtain ⟨B,K,hB,hxB,hK,hBK,hKU⟩ := local_mesh_compact_neighborhood hU hx
  have hKT : K ×ˢ I ⊆ T := fun z hz => hStrip ⟨hKU hz.1,hz.2⟩
  have hlim := (actual_joint_mesh_limit_uniform_on_compact hK (hF.mono hKT)).mono hBK
  have hn (n : ℕ) : ContinuousOn (fun y => meshAverage (fun t => F (y,t)) (n+1)) B := by
    unfold meshAverage
    refine (continuousOn_finsetSum _ (fun i hi => ?_)).const_smul _
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun y hy => hKT ⟨hBK hy,actual_mesh_cell_left_mem (Nat.succ_pos n) (Finset.mem_range.1 hi)⟩)
  exact ((hlim.continuousOn (Eventually.of_forall hn).frequently).continuousAt (hB.mem_nhds hxB)).continuousWithinAt

theorem local_mesh_limit_hasFDerivAt {F : V × ℝ → E} {U : Set V} {T : Set (V × ℝ)}
    (hU : IsOpen U) (hT : IsOpen T) (hStrip : U ×ˢ I ⊆ T)
    (hF : DifferentiableOn ℝ F T) (hD : ContinuousOn (jointMeshSpatialDerivative F) T)
    {x : V} (hx : x ∈ U) :
    HasFDerivAt (jointMeshLimit F) (jointMeshLimit (jointMeshSpatialDerivative F) x) x := by
  obtain ⟨B,K,hB,hxB,hK,hBK,hKU⟩ := local_mesh_compact_neighborhood hU hx
  have hKT : K ×ˢ I ⊆ T := fun z hz => hStrip ⟨hKU hz.1,hz.2⟩
  have hvalues := (actual_joint_mesh_limit_uniform_on_compact hK (hF.continuousOn.mono hKT)).mono hBK
  have hderivs := (actual_joint_mesh_limit_uniform_on_compact hK (hD.mono hKT)).mono hBK
  exact hasFDerivAt_of_tendstoUniformlyOn (s := B) hB hderivs
    (fun n y hy => local_finite_mesh_hasFDerivAt hT hF
      (fun z hz => hKT ⟨hBK ((Set.mem_singleton_iff.mp hz.1).symm ▸ hy),hz.2⟩) (Nat.succ_pos n))
    (fun y hy => hvalues.tendsto_at hy) hxB

theorem local_mesh_limit_contDiff_nat (n : ℕ) {U : Set V} {T : Set (V × ℝ)}
    (hU : IsOpen U) (hT : IsOpen T) (hStrip : U ×ˢ I ⊆ T) :
    ∀ {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
      {F : V × ℝ → F'}, ContDiffOn ℝ n F T → ContDiffOn ℝ n (jointMeshLimit F) U := by
  induction n with
  | zero =>
    intro D _ _ _ F hF
    exact contDiffOn_zero.2 (local_mesh_limit_continuousOn hU hStrip (contDiffOn_zero.1 hF))
  | succ n ih =>
    intro D _ _ _ F hF
    have hF' : ContDiffOn ℝ ((n : ℕ∞ω)+1) F T := by simpa only [Nat.cast_succ] using hF
    have hD : ContDiffOn ℝ n (jointMeshSpatialDerivative F) T :=
      local_mesh_spatial_contDiff hT hF' le_rfl
    have hdF : DifferentiableOn ℝ F T := hF'.differentiableOn (by positivity)
    have hJ (x : V) (hx : x ∈ U) := local_mesh_limit_hasFDerivAt hU hT hStrip hdF hD.continuousOn hx
    have hh : ContDiffOn ℝ ((n : ℕ∞ω)+1) (jointMeshLimit F) U :=
      (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
        ⟨fun x hx => (hJ x hx).differentiableAt.differentiableWithinAt,
          fun hn => (by simp at hn), (ih hD).congr (fun x hx => (hJ x hx).fderiv)⟩
    simpa only [Nat.cast_succ] using hh

theorem local_mesh_limit_contDiffOn {F : V × ℝ → E} {U : Set V} {T : Set (V × ℝ)}
    (hU : IsOpen U) (hT : IsOpen T) (hStrip : U ×ˢ I ⊆ T) (hF : ContDiffOn ℝ ∞ F T) :
    ContDiffOn ℝ ∞ (jointMeshLimit F) U :=
  contDiffOn_infty.2 fun n => local_mesh_limit_contDiff_nat n hU hT hStrip (contDiffOn_infty.1 hF n)

end Cannas.ActualCoisotropicAffine
