import CannasHarness.Chapter27ActualRegularScalarProjectionChart
import Mathlib.Analysis.Normed.Module.Connected
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
open Set Function Filter Topology Metric Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualRegularChart

section Product
variable {K M : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [TopologicalSpace M]

/-- Arbitrary small genuine regular projection box with path connected
and nonempty original levels on BOTH sides throughout its height range. -/
theorem actual_projection_chart_path_slices (f : M → ℝ) (p : M)
    (e : OpenPartialHomeomorph M (ℝ × K)) (hp : p ∈ e.source) (h0 : e p = 0)
    (heq : ∀ q ∈ e.source, f q = f p + (e q).1)
    (A : Set M) (hA : IsOpen A) (hpA : p ∈ A) :
    ∃ W : Set M, IsOpen W ∧ p∈W ∧ W⊆A ∧ W⊆e.source ∧
      ∃ δ>0, ∀ t : ℝ, |t-f p|<δ → IsPathConnected (W ∩ f ⁻¹' {t}) := by
  let Z := e.target ∩ e.symm ⁻¹' A
  have hZ : IsOpen Z := e.continuousOn_symm.isOpen_inter_preimage e.open_target hA
  have hZ0 : (0 : ℝ × K) ∈ Z := by
    change 0 ∈ e.target ∩ e.symm ⁻¹' A
    rw [← h0]
    exact ⟨e.map_source hp,by show e.symm (e p) ∈ A; rwa [e.left_inv hp]⟩
  obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp hZ 0 hZ0
  let W := e.source ∩ e ⁻¹' ball (0 : ℝ × K) r
  have hW : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hpW : p ∈ W := ⟨hp,by show e p∈ball 0 r; rw [h0]; exact mem_ball_self hr⟩
  have hWA : W ⊆ A := by
    intro q hq
    have hAq := (hR hq.2).2
    change e.symm (e q) ∈ A at hAq
    rwa [e.left_inv hq.1] at hAq
  refine ⟨W,hW,hpW,hWA,(fun _ hq => hq.1),r,hr,?_⟩
  intro t ht
  let a := t-f p
  let g : K → M := fun k => e.symm (a,k)
  have ha : a ∈ ball (0 : ℝ) r := by
    rwa [mem_ball,Real.dist_eq,sub_zero]
  have hk {k : K} (hk : k ∈ ball (0 : K) r) : (a,k) ∈ ball (0 : ℝ × K) r := by
    change (a,k) ∈ ball ((0 : ℝ),(0 : K)) r
    rw [← ball_prod_same]
    exact ⟨ha,hk⟩
  have hImg : W ∩ f ⁻¹' {t} = g '' ball (0 : K) r := by
    ext q
    constructor
    · intro hq
      have hB := hq.1.2
      change e q ∈ ball ((0 : ℝ),(0 : K)) r at hB
      rw [← ball_prod_same] at hB
      have hT : f q=t := mem_singleton_iff.mp hq.2
      have hF : (e q).1 = a := by dsimp [a]; linarith [heq q hq.1.1]
      refine ⟨(e q).2,hB.2,?_⟩
      change e.symm (a,(e q).2) = q
      rw [← hF]
      exact e.left_inv hq.1.1
    · rintro ⟨k,hb,rfl⟩
      have hkt := (hR (hk hb)).1
      have hks := e.map_target hkt
      refine ⟨⟨hks,?_⟩,?_⟩
      · change e (e.symm (a,k)) ∈ ball 0 r
        simpa only [e.right_inv hkt] using hk hb
      · apply mem_singleton_iff.mpr
        have hq := heq (e.symm (a,k)) hks
        rw [e.right_inv hkt] at hq
        change f (e.symm (a,k))=t
        dsimp [a] at hq
        linarith
  have hg : ContinuousOn g (ball 0 r) :=
    e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => (hR (hk h)).1)
  rw [hImg]
  exact (isPathConnected_ball hr).image' hg

omit [NormedSpace ℝ K] in
/-- At every actual point in the projection domain there are higher
and lower original values arbitrarily nearby. This holds even on
levels that are globally critical at some OTHER point. -/
theorem actual_projection_chart_both_sides (f : M → ℝ) (c : ℝ)
    (e : OpenPartialHomeomorph M (ℝ × K))
    (heq : ∀ q ∈ e.source, f q = c+(e q).1)
    (q : M) (hq : q∈e.source) :
    q ∈ closure {x : M | f x<f q} ∧ q ∈ closure {x : M | f q<f x} := by
  have hT := e.map_source hq
  constructor <;> rw [mem_closure_iff_nhds] <;> intro U hU
  · have hqU : U ∈ 𝓝 (e.symm (e q)) := by rwa [e.left_inv hq]
    have hT' := e.open_target.mem_nhds hT
    have hC := (e.continuousOn_symm (e q) hT).continuousAt hT'
    obtain ⟨r,hr,hRU⟩ := Metric.mem_nhds_iff.mp (inter_mem hT' (hC.preimage_mem_nhds hqU))
    let y := ((e q).1-r/2,(e q).2)
    have hy : y ∈ ball (e q) r := by
      change y ∈ ball ((e q).1,(e q).2) r
      rw [mem_ball,show dist y ((e q).1,(e q).2) = dist ((e q).1-r/2) (e q).1 from dist_prod_same_right,
        Real.dist_eq,abs_lt]
      exact ⟨by linarith,by linarith⟩
    have z := hRU hy
    refine ⟨e.symm y,z.2,?_⟩
    have hs := heq (e.symm y) (e.map_target z.1)
    rw [e.right_inv z.1] at hs
    change f (e.symm y)<f q
    dsimp [y] at hs
    linarith [heq q hq]
  · have hqU : U ∈ 𝓝 (e.symm (e q)) := by rwa [e.left_inv hq]
    have hT' := e.open_target.mem_nhds hT
    have hC := (e.continuousOn_symm (e q) hT).continuousAt hT'
    obtain ⟨r,hr,hRU⟩ := Metric.mem_nhds_iff.mp (inter_mem hT' (hC.preimage_mem_nhds hqU))
    let y := ((e q).1+r/2,(e q).2)
    have hy : y ∈ ball (e q) r := by
      change y ∈ ball ((e q).1,(e q).2) r
      rw [mem_ball,show dist y ((e q).1,(e q).2) = dist ((e q).1+r/2) (e q).1 from dist_prod_same_right,
        Real.dist_eq,abs_lt]
      exact ⟨by linarith,by linarith⟩
    have z := hRU hy
    refine ⟨e.symm y,z.2,?_⟩
    have hs := heq (e.symm y) (e.map_target z.1)
    rw [e.right_inv z.1] at hs
    change f q<f (e.symm y)
    dsimp [y] at hs
    linarith [heq q hq]
end Product

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Starting solely from regularity of the genuine scalar derivative
at p, supplies the actual local near-level path topology and both side
flags on the original open box. -/
theorem exists_actual_regular_local_level_topology (f : M → ℝ)
    (hf : ContMDiff IE IR ∞ f) (p : M) (hp : mfderiv IE IR f p ≠ 0)
    (A : Set M) (hA : IsOpen A) (hpA : p∈A) :
    ∃ W : Set M, IsOpen W ∧ p∈W ∧ W⊆A ∧
      (∀ q∈W, q ∈ closure {x : M | f x<f q} ∧ q ∈ closure {x : M | f q<f x}) ∧
      ∃ δ>0, ∀ t : ℝ, |t-f p|<δ → IsPathConnected (W ∩ f ⁻¹' {t}) := by
  obtain ⟨e,he,h0,heq⟩ := exists_actual_regular_scalar_projection_chart f hf p hp
  obtain ⟨W,hW,hpW,hWA,hWs,δ,hδ,H⟩ := actual_projection_chart_path_slices f p e he h0 heq A hA hpA
  exact ⟨W,hW,hpW,hWA,fun q hq => actual_projection_chart_both_sides f (f p) e heq q (hWs hq),δ,hδ,H⟩

#print axioms actual_projection_chart_path_slices
#print axioms actual_projection_chart_both_sides
#print axioms exists_actual_regular_local_level_topology
end CannasHarness.Smooth.Ch27ActualRegularChart
