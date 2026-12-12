import CannasHarness.Chapter27ActualSignedQuadraticSliceSidedness
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
open Set Function Filter Topology Metric
namespace CannasHarness.Smooth.Ch27CriticalSlices

variable {F N P M : Type*} [TopologicalSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ N] [FiniteDimensional ℝ P]

/-- An actual Morse box base in the ORIGINAL space, with exact nearby
level-set intersections. The two available sides are evaluated at the
same signed model. Empty slices are identified as such and not called
path connected. -/
theorem actual_native_signed_chart_box_level_topology (f : M → ℝ) (p : M)
    (e : OpenPartialHomeomorph M (F × N × P))
    (hsrc : p ∈ e.source) (h0 : e p = 0)
    (heq : ∀ q ∈ e.source, f q = f p + ‖(e q).2.2‖^2 - ‖(e q).2.1‖^2)
    (hn : Module.finrank ℝ N ≠ 1) (hp : Module.finrank ℝ P ≠ 1)
    (A : Set M) (hA : IsOpen A) (hpA : p ∈ A) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ A ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ,
      |t-f p| < δ →
      ((W ∩ f ⁻¹' {t}) = ∅ ∨ IsPathConnected (W ∩ f ⁻¹' {t})) ∧
      (((W ∩ f ⁻¹' {t}).Nonempty) ↔
        t = f p ∨ (t < f p ∧ 0 < Module.finrank ℝ N) ∨
          (f p < t ∧ 0 < Module.finrank ℝ P)) := by
  let V := e.target ∩ e.symm ⁻¹' A
  have hV : IsOpen V := e.continuousOn_symm.isOpen_inter_preimage e.open_target hA
  have hv0 : (0 : F × N × P) ∈ V := by
    change 0 ∈ e.target ∩ e.symm ⁻¹' A
    rw [← h0]
    exact ⟨e.map_source hsrc,by show e.symm (e p) ∈ A; rwa [e.left_inv hsrc]⟩
  obtain ⟨r,hr,hVr⟩ := Metric.isOpen_iff.mp hV 0 hv0
  let C := signedCriticalBox (F := F) (N := N) (P := P) r
  have hCV : C ⊆ V := by simpa only [C,signedCriticalBox_eq_ball] using hVr
  have hCT : C ⊆ e.target := fun _ hz => (hCV hz).1
  have hC0 : (0 : F × N × P) ∈ C := by
    change (0 : F × N × P) ∈ signedCriticalBox r
    rw [signedCriticalBox_eq_ball]
    exact mem_ball_self hr
  let W := e.source ∩ e ⁻¹' C
  have hW : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source (signedCriticalBox_isOpen r)
  have hpW : p ∈ W := ⟨hsrc,by change e p ∈ C; rw [h0]; exact hC0⟩
  have hWA : W ⊆ A := by
    intro q hq
    have hAq := (hCV hq.2).2
    change e.symm (e q) ∈ A at hAq
    rwa [e.left_inv hq.1] at hAq
  refine ⟨W,hW,hpW,hWA,r^2,by positivity,?_⟩
  intro t ht
  let K := signedCriticalSlice (F := F) (N := N) (P := P) r (t-f p)
  have hImg : W ∩ f ⁻¹' {t} = e.symm '' K := by
    ext q
    constructor
    · rintro ⟨⟨hq,hs⟩,hf⟩
      change f q ∈ ({t} : Set ℝ) at hf
      have hfq : f q=t := mem_singleton_iff.mp hf
      have hq' : e q ∈ K := by
        refine ⟨hs,?_⟩
        change ‖(e q).2.2‖^2-‖(e q).2.1‖^2 = t-f p
        linarith [heq q hq]
      exact ⟨e q,hq',e.left_inv hq⟩
    · rintro ⟨z,hz,rfl⟩
      have hzT := hCT hz.1
      have hzS := e.map_target hzT
      refine ⟨⟨hzS,?_⟩,?_⟩
      · show e (e.symm z) ∈ C
        simpa only [e.right_inv hzT] using (show z ∈ C from hz.1)
      · apply mem_singleton_iff.mpr
        have hv := heq (e.symm z) hzS
        rw [e.right_inv hzT] at hv
        have hk := hz.2
        change ‖z.2.2‖^2-‖z.2.1‖^2=t-f p at hk
        linarith
  obtain ⟨hk,hne⟩ := signedCriticalSlice_actual_local_topology (F := F) r (t-f p) hr ht hn hp
  rw [hImg]
  refine ⟨?_,?_⟩
  · rcases hk with he | hp'
    · apply Or.inl
      change e.symm '' signedCriticalSlice r (t-f p) = ∅
      rw [he,image_empty]
    · exact Or.inr (hp'.image' (e.continuousOn_symm.mono (fun _ hz => hCT hz.1)))
  · simpa only [image_nonempty,sub_eq_zero,sub_neg,sub_pos,K] using hne

#print axioms actual_native_signed_chart_box_level_topology
end CannasHarness.Smooth.Ch27CriticalSlices
