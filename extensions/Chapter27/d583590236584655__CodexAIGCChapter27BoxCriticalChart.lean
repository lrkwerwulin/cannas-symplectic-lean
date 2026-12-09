import CannasHarness.CodexAIGCChapter27CofinalProductChart
import CannasHarness.CodexAIGCChapter27CenteredQuadraticBox
import CannasHarness.CodexAIGCChapter27CriticalChartTransport
import CannasHarness.CodexAIGCChapter27SignedChartTransfer
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

set_option autoImplicit false
open Set Filter TopologicalSpace
open scoped Topology
namespace CannasHarness.Smooth.Ch27BoxCriticalChart
open Ch27CofinalProductChart Ch27QuadraticSlice Ch27SignedChartTransfer

variable {X E P N : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P]
    [NormedAddCommGroup N]

/-- An actual ambient centered signed chart supplies the old product-box
critical chart on a cofinal system of neighborhoods of its center. -/
theorem exists_cofinal_criticalChart_of_signed_height (f : X → ℝ) (x : X) (u : E)
    (a : OpenPartialHomeomorph X (E × P × N)) (hx : x ∈ a.source)
    (ha : a x = (u,0,0))
    (hheight : ∀ y ∈ a.target, f (a.symm y) - f x = signedHeight y.2)
    (O : Set X) (hO : O ∈ 𝓝 x) :
    ∃ (U : Opens X) (r rp rn : ℝ), x ∈ U ∧ (U : Set X) ⊆ O ∧
      0 < r ∧ 0 < rp ∧ 0 < rn ∧
      Nonempty (CriticalChart (P := E) (E := P) (F := N) f U rp rn (f x)) := by
  have hax : a x ∈ a.target := a.mapsTo hx
  have hpre : a.symm ⁻¹' O ∈ 𝓝 (a x) :=
    (a.tendsto_symm hx).eventually hO
  have hT : a.target ∩ a.symm ⁻¹' O ∈ 𝓝 (u,(0:P),(0:N)) :=
    ha ▸ inter_mem (a.open_target.mem_nhds hax) hpre
  obtain ⟨r,rp,rn,hr,hrp,hrn,_,hy,hs⟩ := centeredTangentBox_nhds_refinement u _ hT
  let A := Metric.ball u r
  let B := normalBox (E := P) (F := N) rp rn
  have hB : B = Metric.ball (0:P) rp ×ˢ Metric.ball (0:N) rn := by
    ext z
    simp [B, normalBox, Metric.mem_ball, dist_zero_right]
  have hbox : A ×ˢ B = centeredTangentBox u r rp rn := by
    rw [hB]
    rfl
  have hy' : a x ∈ A ×ˢ B := by rw [hbox, ha]; exact hy
  have hs' : A ×ˢ B ⊆ a.target ∩ a.symm ⁻¹' O := hbox ▸ hs
  have hoB : IsOpen B := by rw [hB]; exact Metric.isOpen_ball.prod Metric.isOpen_ball
  obtain ⟨U,hu,hU,e,he⟩ := exists_restrict_target_product a x hx O Metric.isOpen_ball hoB hy' hs'
  let g := OpenPartialHomeomorph.univBall u r
  have hgs : g.source = Set.univ := OpenPartialHomeomorph.univBall_source u r
  have hgt : g.target = A := OpenPartialHomeomorph.univBall_target u hr
  let front : E ≃ₜ A := ((Homeomorph.Set.univ E).symm.trans
    (Homeomorph.setCongr hgs.symm)).trans
      (g.toHomeomorphSourceTarget.trans (Homeomorph.setCongr hgt))
  let e' := e.trans (front.symm.prodCongr (Homeomorph.refl B))
  refine ⟨U,r,rp,rn,hu,hU,hr,hrp,hrn,⟨⟨e',?_⟩⟩⟩
  intro z
  obtain ⟨hz,hiz,_,hcoord⟩ := he z
  have hh := hheight (a z) hz
  rw [hiz, ← hcoord] at hh
  change f z - f x = quadraticHeight (e z).2.val at hh
  change f z = f x + quadraticHeight (e z).2.val
  linarith

end CannasHarness.Smooth.Ch27BoxCriticalChart
