import CannasHarness.CodexAIGCChapter27MomentSmoothQuadratic
import CannasHarness.CodexAIGCChapter27QuadraticZeroSlice

noncomputable section

open ChartedSpace Set Metric
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27MomentZeroSlice

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartFundamental Ch27MomentComponentChartHessian Ch27MomentSmoothQuadratic
open CannasHarness.Chapter27QuadraticZeroSlice

theorem exists_open_pathConnected_zeroSlice {X K N : Type*} [TopologicalSpace X]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup N] [NormedSpace ℝ N]
    (e : OpenPartialHomeomorph X (K × N)) (p : X) (hp : p ∈ e.source)
    (h0 : e p = 0) (H : X → ℝ) (Q : QuadraticForm ℝ N)
    (he : ∀ x ∈ e.source, H x - H p = Q (e x).2)
    (W : Set X) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧ IsPathConnected {x ∈ U | H x = H p} := by
  have hp' : (0 : K × N) ∈ e.target ∩ e.symm ⁻¹' W := by
    rw [← h0]
    exact ⟨e.map_source hp, by simpa only [mem_preimage, e.left_inv hp] using hpW⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp (e.symm.isOpen_inter_preimage hW) 0 hp'
  have hrt : ball (0 : K × N) r ⊆ e.target := hrW.trans inter_subset_left
  let U : Set X := e.source ∩ e ⁻¹' ball 0 r
  have hlevel : {x ∈ U | H x = H p} = e.symm '' zeroSlice (K := K) Q r := by
    ext x
    constructor
    · intro hx
      refine ⟨e x, ⟨hx.1.2, ?_⟩, e.left_inv hx.1.1⟩
      rw [← he x hx.1.1, hx.2, sub_self]
    · rintro ⟨y, hy, rfl⟩
      have ht := hrt hy.1
      have hs := e.map_target ht
      have hi := e.right_inv ht
      refine ⟨⟨hs, by simpa only [mem_preimage, hi] using hy.1⟩, sub_eq_zero.mp ?_⟩
      rw [he (e.symm y) hs, hi, hy.2]
  refine ⟨U, e.isOpen_inter_preimage isOpen_ball, ⟨hp, by simp [h0, hr]⟩, ?_, ?_⟩
  · intro x hx
    have hh := (hrW hx.2).2
    change e.symm (e x) ∈ W at hh
    simpa only [e.left_inv hx.1] using hh
  · rw [hlevel]
    exact (zeroSlice_isPathConnected (K := K) Q hr).image'
      (e.symm.continuousOn.mono (fun _ hx ↦ hrt hx.1))

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- For every open neighborhood of an actual critical point there is a smaller
open neighborhood whose intersection with the critical height is path connected. -/
theorem actualMomentComponent_exists_open_pathConnected_criticalSlice (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0)
      (W : Set M) (_hW : IsOpen W) (_hpW : p ∈ W),
      ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧ IsPathConnected {q ∈ U | μ q X = μ p X} := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p hp W hW hpW
  let H : M → ℝ := fun q ↦ μ q X
  let D := fderiv ℝ (fundamentalInChart ψ X p) ((chartAt E p) p)
  let K := D.ker
  let N := D.toLinearMap.range
  obtain ⟨κ,e,hκ,h0,he,he0,_,_,_,_,_,hvalue⟩ :=
    actualMomentComponent_smoothQuadraticCoordinates n ψ w μ hm hψ X p hp
  let B := fderiv ℝ (fderiv ℝ (H ∘ (κ.symm : K × N → M))) 0
  let A : (K × N) →ₗ[ℝ] Module.Dual ℝ (K × N) :=
    LinearMap.mk₂ ℝ (fun (u v : K × N) ↦ B u v)
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  let Q : QuadraticForm ℝ N :=
    (1 / 2 : ℝ) • (LinearMap.BilinMap.toQuadraticMap A).comp (LinearMap.inr ℝ K N)
  have hQ (z : N) : Q z = (1/2 : ℝ) * B (0,z) (0,z) := rfl
  have hp' : p ∈ (κ.trans e).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hκ, by simpa only [mem_preimage, h0] using he⟩
  have h0' : (κ.trans e) p = 0 := by
    change e (κ p) = 0
    rw [h0, he0]
  refine exists_open_pathConnected_zeroSlice (κ.trans e) p hp' h0' H Q ?_ W hW hpW
  intro q hq
  rw [hQ]
  exact (hvalue q hq).2

end CannasHarness.Smooth.Ch27MomentZeroSlice
