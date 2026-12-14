import CannasHarness.Chapter11HoferNativeBishopActualBoundedDepthCayleyLimit

/-! The entire small closed-left window enters an actual fixed target
chart from a literal observation embedding. This uses the given
observed cap and origin convergence, not a conditional chart speed
bound, and does not differentiate the limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Function Metric Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem actual_native_bishop_common_closed_left_window_from_observation
    {M V : Type*} [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : M→V) (hEmb : IsEmbedding j) (Q : OpenPartialHomeomorph W (ℝ×M))
    (δ : ℝ) (hδ : 0<δ) (h0 : (0:W)∈Q.source)
    (y : ℕ→P→ℝ×M) (yLim : P→ℝ×M) (hy : Continuous yLim) (hCenter : yLim 0=Q 0)
    (hC : Tendsto (fun n=>( (y n 0).1,j (y n 0).2)) atTop (𝓝 ((yLim 0).1,j (yLim 0).2)))
    (hLip : ∀ n,LipschitzOnWith (8:NNReal) (fun z=>((y n z).1,j (y n z).2)) nativeBishopClosedCayleyLeft) :
    ∃ R>0,
      (∀ z∈closedBall (0:P) R∩nativeBishopClosedCayleyLeft,
        yLim z∈Q.target ∧ Q.symm (yLim z)∈ball (0:W) δ) ∧
      ∀ᶠ n in atTop,∀ z∈closedBall (0:P) R∩nativeBishopClosedCayleyLeft,
        y n z∈Q.target ∧ Q.symm (y n z)∈ball (0:W) δ := by
  let O := Q.target∩Q.symm ⁻¹' ball (0:W) δ
  let B : ℝ×M→ℝ×V := Prod.map id j
  have hB : IsEmbedding B := IsEmbedding.id.prodMap hEmb
  have hO : IsOpen O := Q.continuousOn_symm.isOpen_inter_preimage Q.open_target isOpen_ball
  have hP : yLim 0∈O := by
    rw [hCenter]
    refine ⟨Q.map_source h0,?_⟩
    change Q.symm (Q (0:W))∈ball (0:W) δ
    rw [Q.left_inv h0]
    exact mem_ball_self hδ
  obtain ⟨T,hT,hOT⟩ := hB.isInducing.isOpen_iff.mp hO
  have hBot : B (yLim 0)∈T := show yLim 0∈B ⁻¹' T from hOT.symm ▸ hP
  obtain ⟨ε,hε,hεT⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds hBot)
  obtain ⟨a,ha,haO⟩ := Metric.mem_nhds_iff.mp ((hy.continuousAt (x:=(0:P))).preimage_mem_nhds
    (hO.mem_nhds hP))
  let R := min (a/2) (ε/32)
  have hR : 0<R := lt_min (half_pos ha) (div_pos hε (by norm_num))
  have hRa : R<a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hRε : R≤ε/32 := min_le_right _ _
  have hC' : Tendsto (fun n=>B (y n 0)) atTop (𝓝 (B (yLim 0))) := hC
  have h0L : (0:P)∈nativeBishopClosedCayleyLeft := show (0:ℝ)≤0 from le_rfl
  refine ⟨R,hR,fun z hz=>haO (closedBall_subset_ball hRa hz.1),?_⟩
  filter_upwards [hC'.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with n hn
  intro z hz
  have hzR := mem_closedBall.mp hz.1
  have hD : dist (B (y n z)) (B (y n 0))≤(8:ℝ)*dist z 0 :=
    (lipschitzOnWith_iff_dist_le_mul.mp (hLip n)) z hz.2 0 h0L
  have hDn : dist (B (y n 0)) (B (yLim 0))<ε/2 := mem_ball.mp hn
  have hf : dist (B (y n z)) (B (yLim 0))<ε := by
    have hTri := dist_triangle (B (y n z)) (B (y n 0)) (B (yLim 0))
    linarith
  have hzT : B (y n z)∈T := hεT (mem_ball.mpr hf)
  exact show y n z∈O from hOT ▸ (show y n z∈B ⁻¹' T from hzT)

#print axioms actual_native_bishop_common_closed_left_window_from_observation
end CannasHarness.Smooth.Ch11HoferNativeBubble
