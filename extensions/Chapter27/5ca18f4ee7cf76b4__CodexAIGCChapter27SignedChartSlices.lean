import CannasHarness.CodexAIGCChapter27SignedAllSlices
import Mathlib.Topology.OpenPartialHomeomorph.Basic

open Set Metric

namespace CannasHarness.Chapter27SignedChartSlices

open Chapter27SignedPositiveSlice Chapter27SignedAllSlices

private theorem pathConnected_prod_set {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} (hS : IsPathConnected S) (hT : IsPathConnected T) :
    IsPathConnected (S ×ˢ T) := by
  obtain ⟨x,hx,hxS⟩ := hS
  obtain ⟨y,hy,hyT⟩ := hT
  refine ⟨(x,y),⟨hx,hy⟩,?_⟩
  intro z hz
  have h₁ := hxS hz.1
  have h₂ := hyT hz.2
  exact ⟨h₁.somePath.prod h₂.somePath,
    fun t ↦ ⟨h₁.somePath_mem t,h₂.somePath_mem t⟩⟩

/-- An actual signed local chart supplies arbitrarily small open patches all of
whose nonempty level slices are path connected. -/
theorem signedChart_exists_open_pathConnected_slices
    {X K P N : Type*} [TopologicalSpace X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    (e : OpenPartialHomeomorph X (K × (P × N))) (p : X) (hp : p ∈ e.source)
    (h0 : e p = 0) (H : X → ℝ)
    (he : ∀ x ∈ e.source, H x - H p = ‖(e x).2.1‖ ^ 2 - ‖(e x).2.2‖ ^ 2)
    (hP : (∀ x : P, x = 0) ∨ 1 < Module.rank ℝ P)
    (hN : (∀ x : N, x = 0) ∨ 1 < Module.rank ℝ N)
    (W : Set X) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
      ∀ h : ℝ, {x ∈ U | H x = h}.Nonempty → IsPathConnected {x ∈ U | H x = h} := by
  have hp' : (0 : K × (P × N)) ∈ e.target ∩ e.symm ⁻¹' W := by
    rw [← h0]
    exact ⟨e.map_source hp, by simpa only [mem_preimage, e.left_inv hp] using hpW⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp (e.symm.isOpen_inter_preimage hW) 0 hp'
  have hrt : ball (0 : K × (P × N)) r ⊆ e.target := hrW.trans inter_subset_left
  let U : Set X := e.source ∩ e ⁻¹' ball 0 r
  refine ⟨U, e.isOpen_inter_preimage isOpen_ball, ⟨hp, by simp [h0, hr]⟩, ?_, ?_⟩
  · intro x hx
    have hh := (hrW hx.2).2
    change e.symm (e x) ∈ W at hh
    simpa only [e.left_inv hx.1] using hh
  · intro h hne
    let V : Set (K × (P × N)) := ball (0 : K) r ×ˢ signedSlice r r (h - H p)
    have hnorm (z : K × (P × N)) :
        z ∈ ball (0 : K × (P × N)) r ↔
          z.1 ∈ ball (0 : K) r ∧ ‖z.2.1‖ < r ∧ ‖z.2.2‖ < r := by
      simp only [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    have hVt : V ⊆ e.target := fun z hz ↦ hrt ((hnorm z).mpr ⟨hz.1,hz.2.1,hz.2.2.1⟩)
    have hVeq : {x ∈ U | H x = h} = e.symm '' V := by
      ext x
      constructor
      · intro hx
        have zz := (hnorm (e x)).mp hx.1.2
        refine ⟨e x, ⟨zz.1,zz.2.1,zz.2.2,?_⟩,e.left_inv hx.1.1⟩
        have hv := he x hx.1.1
        rw [hx.2] at hv; exact hv.symm
      · rintro ⟨y,hy,rfl⟩
        have ht := hVt hy
        have hi := e.right_inv ht
        have hs := e.map_target ht
        refine ⟨⟨hs,?_⟩,?_⟩
        · change e (e.symm y) ∈ ball 0 r
          rw [hi]
          exact (hnorm y).mpr ⟨hy.1,hy.2.1,hy.2.2.1⟩
        · have hv := he (e.symm y) hs
          rw [hi] at hv
          have hv' : ‖y.2.1‖ ^ 2 - ‖y.2.2‖ ^ 2 = h - H p := hy.2.2.2
          linarith
    have hVn : (signedSlice (P := P) (N := N) r r (h - H p)).Nonempty := by
      obtain ⟨x,hx⟩ := hne
      rw [hVeq] at hx
      obtain ⟨z,hz,_⟩ := hx
      exact ⟨z.2,hz.2⟩
    rw [hVeq]
    exact (pathConnected_prod_set ((convex_ball _ _).isPathConnected ⟨0,mem_ball_self hr⟩)
      (signedSlice_isPathConnected_of_nonempty r r _ hr hr hP hN hVn)).image'
        (e.symm.continuousOn.mono hVt)

end CannasHarness.Chapter27SignedChartSlices
