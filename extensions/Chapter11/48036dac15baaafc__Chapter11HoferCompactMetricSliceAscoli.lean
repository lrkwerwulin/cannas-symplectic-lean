import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! Actual compact metric Arzelà–Ascoli extraction and the local
stability of uniform convergence under continuous chart maps.
No candidate limit is part of the Ascoli input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section
open scoped Topology BoundedContinuousFunction
open Set Filter
namespace CannasHarness.Smooth.Ch11HoferNativeAscoli

/-- An actual uniformly convergent subsequence, with the limit
and every value in the original common compact set. -/
theorem actual_metric_slice_ascoli_subsequence
    {X B : Type*} [TopologicalSpace X] [CompactSpace X] [MetricSpace B]
    (f : ℕ→X→B) (hF : ∀ n,Continuous (f n)) (K : Set B) (hK : IsCompact K)
    (hRange : ∀ n t,f n t∈K) (hEqui : Equicontinuous f) :
    ∃ (φ : ℕ→ℕ) (g : C(X,B)), StrictMono φ ∧ (∀ t,g t∈K) ∧
      TendstoUniformly (fun n=>f (φ n)) g atTop := by
  classical
  let F : ℕ→X →ᵇ B := fun n=>BoundedContinuousFunction.mkOfCompact ⟨f n,hF n⟩
  let A := range F
  let k (g : A) : ℕ := Classical.choose g.property
  have hk (g : A) : F (k g)=g.val := Classical.choose_spec g.property
  have he : Equicontinuous ((↑) : A→X→B) := by
    have hFam : ((↑) : A→X→B)=f∘k := by
      funext g x
      change g.val x=F (k g) x
      rw [hk]
    rw [hFam]
    exact hEqui.comp k
  have hC : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli K hK A
      (fun w x hw=>by obtain ⟨n,rfl⟩ := hw; exact hRange n x) he
  obtain ⟨g,_,φ,hφ,hLim⟩ := hC.isSeqCompact
    (show ∀ n,F n∈closure A from fun n=>subset_closure (mem_range_self n))
  have hUni : TendstoUniformly (fun n=>f (φ n)) g atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hLim
  refine ⟨φ,g.toContinuousMap,hφ,?_,hUni⟩
  intro x
  exact hK.isClosed.mem_of_tendsto (hUni.tendsto_at x) (Eventually.of_forall (fun n=>hRange (φ n) x))

/-- A local bundle-chart coordinate function transfers uniform
convergence on some genuine open neighborhood. The small closed
target ball is intersected with the common compact total range;
there is no local compactness assumption on the larger metric type. -/
theorem actual_uniform_compose_near_compact_chart
    {B Q : Type*} [MetricSpace B] [PseudoMetricSpace Q]
    (F : ℕ→ℝ→B) (g : ℝ→B) (hg : Continuous g)
    {S J : Set ℝ} (hJS : J⊆S) (hJ : IsOpen J)
    (hLim : TendstoUniformlyOn F g atTop S)
    (K : Set B) (hK : IsCompact K)
    (hF : ∀ n, ∀ t∈S,F n t∈K) (hgK : ∀ t∈S,g t∈K)
    {W : Set B} (hW : IsOpen W) (f : B→Q) (hf : ContinuousOn f W)
    (t : ℝ) (ht : t∈J) (hgW : g t∈W) :
    ∃ U : Set ℝ, IsOpen U ∧ t∈U ∧ U⊆J ∧ (∀ x∈U,g x∈W) ∧
      (∀ᶠ n in atTop, ∀ x∈U,F n x∈W) ∧
      TendstoUniformlyOn (fun n x=>f (F n x)) (f∘g) atTop U := by
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hW (g t) hgW
  let U := J∩g ⁻¹'Metric.ball (g t) (r/3)
  let T := K∩Metric.closedBall (g t) (2*r/3)
  have hT : IsCompact T := hK.inter_right Metric.isClosed_closedBall
  have hTW : T⊆W := by
    intro q hq
    refine hBall ?_
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hq.2 (by linarith))
  have hG (x : ℝ) (hx : x∈U) : g x∈T := by
    have h : dist (g x) (g t)<r/3 := hx.2
    exact ⟨hgK x (hJS hx.1),le_of_lt (h.trans (by linarith))⟩
  have hFT : ∀ᶠ n in atTop, ∀ x∈U,F n x∈T := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hLim (r/3) (by positivity)] with n hn
    intro x hx
    have hc : dist (F n x) (g x)<r/3 := by rw [dist_comm]; exact hn x (hJS hx.1)
    have hx' : dist (g x) (g t)<r/3 := hx.2
    have hdist := dist_triangle (F n x) (g x) (g t)
    exact ⟨hF n x (hJS hx.1),by change dist (F n x) (g t)≤2*r/3; linarith⟩
  refine ⟨U,hJ.inter (Metric.isOpen_ball.preimage hg),⟨ht,Metric.mem_ball_self (by positivity)⟩,
    inter_subset_left,fun x hx=>hTW (hG x hx),hFT.mono (fun _ hn x hx=>hTW (hn x hx)),?_⟩
  have hUC := hT.uniformContinuousOn_of_continuous (hf.mono hTW)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  filter_upwards [hFT,Metric.tendstoUniformlyOn_iff.mp hLim δ hδ] with n hn1 hn2
  intro x hx
  exact hU (g x) (hG x hx) (F n x) (hn1 x hx) (hn2 x (hJS hx.1))

#print axioms actual_metric_slice_ascoli_subsequence
#print axioms actual_uniform_compose_near_compact_chart
end CannasHarness.Smooth.Ch11HoferNativeAscoli
