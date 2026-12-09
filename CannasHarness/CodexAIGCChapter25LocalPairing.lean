import CannasHarness.CodexAIGCUnnumbered25IntegratedWedge

/-! §25.3, physical PDF166:b008,b010–011, printed p.158.
The local two-dimensional test for the Atiyah–Bott pairing, using
nondegeneracy of the coefficient pairing, not its positive definiteness.
It separates local nonzero coefficients before principal-bundle extension
and integration. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace CannasHarness.Smooth.Ch25IntegratedWedge
open Ch25InvariantWedge

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

theorem pairedWedge_local_positive_test
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (κ : D →L[ℝ] D →L[ℝ] ℝ)
    (hκ : ∀ x, (∀ y, κ x y = 0) → x = 0)
    (a : LieValuedOneForm X X D) (p : X)
    (ha : ContinuousAt (show X → X →L[ℝ] D from a) p)
    (hn : (show X →L[ℝ] D from a p) ≠ 0) :
    ∃ b : X →L[ℝ] D, ∀ᶠ x in 𝓝 p,
      0 < Form.eval₂ (pairedWedge κ a (fun _ => b)) x e₀ e₁ := by
  let f : X →L[ℝ] D := a p
  have he : f e₀ ≠ 0 ∨ f e₁ ≠ 0 := by
    by_contra! h
    apply hn
    change f = 0
    ext z
    have hz : z = z 0 • e₀ + z 1 • e₁ := by
      ext i
      fin_cases i <;> simp [EuclideanSpace.single]
    change f z = 0
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, h.1, h.2, smul_zero, smul_zero, add_zero]
  have choose_pos {d : D} (hd : d ≠ 0) : ∃ c, 0 < κ d c := by
    have hne : ∃ c, κ d c ≠ 0 := by
      by_contra! h
      exact hd (hκ d h)
    obtain ⟨c,hc⟩ := hne
    rcases lt_or_gt_of_ne hc with hc | hc
    · exact ⟨-c, by rw [map_neg]; exact neg_pos.mpr hc⟩
    · exact ⟨c,hc⟩
  rcases he with h₀ | h₁
  · obtain ⟨c,hc⟩ := choose_pos h₀
    let b := (EuclideanSpace.proj (1 : Fin 2) : X →L[ℝ] ℝ).smulRight c
    refine ⟨b,?_⟩
    have hEval : ContinuousAt (fun x => κ ((show X →L[ℝ] D from a x) e₀) c) p :=
      (κ.flip c).continuous.continuousAt.comp (ha.clm_apply continuousAt_const)
    filter_upwards [hEval.preimage_mem_nhds (Ioi_mem_nhds hc)] with x hx
    rw [pairedWedge_eval]
    change 0 < κ (a x e₀) ((e₁ 1) • c) - κ (a x e₁) ((e₀ 1) • c)
    simp [EuclideanSpace.single]
    exact hx
  · obtain ⟨c,hc⟩ := choose_pos h₁
    let b := (EuclideanSpace.proj (0 : Fin 2) : X →L[ℝ] ℝ).smulRight (-c)
    refine ⟨b,?_⟩
    have hEval : ContinuousAt (fun x => κ ((show X →L[ℝ] D from a x) e₁) c) p :=
      (κ.flip c).continuous.continuousAt.comp (ha.clm_apply continuousAt_const)
    filter_upwards [hEval.preimage_mem_nhds (Ioi_mem_nhds hc)] with x hx
    rw [pairedWedge_eval]
    change 0 < κ (a x e₀) ((e₁ 0) • (-c)) - κ (a x e₁) ((e₀ 0) • (-c))
    simp [EuclideanSpace.single]
    exact hx

theorem pairedWedge_local_smooth_bump_test
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (κ : D →L[ℝ] D →L[ℝ] ℝ)
    (hκ : ∀ x, (∀ y, κ x y = 0) → x = 0)
    (a : LieValuedOneForm X X D) (p : X)
    (ha : ContinuousAt (show X → X →L[ℝ] D from a) p)
    (hn : (show X →L[ℝ] D from a p) ≠ 0)
    {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ b : LieValuedOneForm X X D,
      ContDiff ℝ ∞ (show X → X →L[ℝ] D from b) ∧
      HasCompactSupport (show X → X →L[ℝ] D from b) ∧
      tsupport (show X → X →L[ℝ] D from b) ⊆ U ∧
      (∀ x, 0 ≤ Form.eval₂ (pairedWedge κ a b) x e₀ e₁) ∧
      0 < Form.eval₂ (pairedWedge κ a b) p e₀ e₁ := by
  obtain ⟨c,hc⟩ := pairedWedge_local_positive_test κ hκ a p ha hn
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hc)
  let φ : ContDiffBump p := ⟨r/4,r/2,by linarith,by linarith⟩
  let b : X → X →L[ℝ] D := fun x => φ x • c
  have hsupport : Function.support b ⊆ Function.support φ := by
    intro x hx
    contrapose! hx
    exact by simp [b, Function.notMem_support.mp hx]
  have hts : tsupport b ⊆ Metric.closedBall p (r/2) :=
    (closure_mono hsupport).trans_eq φ.tsupport_eq
  have hsubset : Metric.closedBall p (r/2) ⊆ Metric.ball p r :=
    Metric.closedBall_subset_ball (by linarith)
  have hEq (x : X) : Form.eval₂ (pairedWedge κ a b) x e₀ e₁ =
      φ x * Form.eval₂ (pairedWedge κ a (fun _ => c)) x e₀ e₁ := by
    rw [pairedWedge_eval, pairedWedge_eval]
    change κ (a x e₀) (φ x • c e₁) - κ (a x e₁) (φ x • c e₀) = _
    rw [map_smul, map_smul]
    simp only [smul_eq_mul, mul_sub]
    rfl
  refine ⟨b,φ.contDiff.smul contDiff_const,?_,?_,?_,?_⟩
  · exact (isCompact_closedBall p (r/2)).of_isClosed_subset isClosed_closure hts
  · exact hts.trans (hsubset.trans (fun _ hx => (hrU hx).1))
  · intro x
    rw [hEq]
    by_cases hx : x ∈ Function.support φ
    · have hm : x ∈ Metric.ball p (r/2) := φ.support_eq ▸ hx
      exact mul_nonneg φ.nonneg ((hrU (Metric.ball_subset_ball (by linarith) hm)).2.le)
    · rw [Function.notMem_support.mp hx, zero_mul]
  · rw [hEq, φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by change 0 ≤ r/4; linarith)), one_mul]
    exact (hrU (Metric.mem_ball_self hr)).2

#print axioms pairedWedge_local_smooth_bump_test
#print axioms pairedWedge_local_positive_test
end CannasHarness.Smooth.Ch25IntegratedWedge
