import CannasHarness.Chapter28ActualMarkedSpacetimeRectangle
import CannasHarness.Chapter28ActualBookAmbientPrimitiveFromChart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualMarkedNativeCutoff
open CannasHarness.Chapter28ActualBookAmbientPrimitiveFromChart

/-- A literal compact time cutoff equal to one on the original
closed unit strip and supported strictly inside the true larger
time window, hence inside the integration supplier's time bounds. -/
theorem exists_actualMarkedTimeCutoff (ε:ℝ) (he:0<ε) (he₁:ε<1) :
    ∃b:ℝ→ℝ,∃K:Set ℝ,
      ContDiff ℝ ∞ b ∧ IsCompact K ∧ IsClosed K ∧ K⊆Ioo (-ε) (1+ε) ∧ K⊆Icc (-2:ℝ) 3 ∧
      (∀t∈Icc (0:ℝ) 1,b t=1) ∧ (∀t∉K,b t=0) := by
  let c : ℝ := (1/2)
  let r : ℝ := (1/2)+ε/2
  let ψ : ContDiffBump c := ⟨1/2,r,by norm_num,by dsimp [r]; linarith⟩
  let K := Metric.closedBall c r
  have hK : K⊆Ioo (-ε) (1+ε) := by
    intro t ht
    change dist t c≤r at ht
    rw [Real.dist_eq,abs_le] at ht
    dsimp [c,r] at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨ψ,K,ψ.contDiff,isCompact_closedBall c r,Metric.isClosed_closedBall,hK,?_,?_,?_⟩
  · intro t ht
    have hh := hK ht
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  · intro t ht
    apply ψ.one_of_mem_closedBall
    change dist t c≤1/2
    rw [Real.dist_eq,abs_le]
    dsimp [c]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro t ht
    apply ψ.zero_of_le_dist
    exact le_of_lt (lt_of_not_ge ht)

variable {T D Y E M:Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D T]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
local notation "Iₓ" => 𝓘(ℝ,D×Y)
local notation "I₀" => 𝓘(ℝ,E)
local notation "Iᵧ" => 𝓘(ℝ,Y)
local instance compactCutoffMixedAtlas : ChartedSpace (D×Y) (T×Y) := prodChartedSpace D T Y Y

/-- Transfer the cutoff through the actual native marked chart
and extend it by zero. Its compact support is the actual image
of a compact marked subcylinder, not a supplied global bump. -/
theorem exists_actualMarkedNativeCutoff
    (e:PartialDiffeomorph Iₓ I₀ (T×Y) M ∞)
    (b:Y→ℝ) (K V:Set Y) (hK:IsCompact K) (hV:V⊆K)
    (hSrc:∀t:T,∀y∈K,(t,y)∈e.source)
    (hb:ContDiff ℝ ∞ b) (hOne:∀y∈V,b y=1) (hZero:∀y∉K,b y=0) :
    ∃a:M→ℝ,
      let q := actualMarkedChartTransverseReadout e
      let K₀ := e '' ((univ:Set T)×ˢK)
      IsCompact K₀ ∧ K₀⊆e.target ∧ ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ a ∧
      (∀p∈e.target,a p=b (q p)) ∧ (∀p∉K₀,a p=0) ∧ (∀t:T,∀y∈V,a (e (t,y))=1) := by
  classical
  let q := actualMarkedChartTransverseReadout e
  let K₀ := e '' ((univ:Set T)×ˢK)
  let a : M→ℝ := fun p↦if p∈e.target then b (q p) else 0
  have hC : IsCompact K₀ := (isCompact_univ.prod hK).image_of_continuousOn
    (e.contMDiffOn_toFun.continuousOn.mono fun w hw↦hSrc w.1 w.2 hw.2)
  have hTarget : K₀⊆e.target := by
    rintro p ⟨w,hw,rfl⟩
    exact e.map_source (hSrc w.1 w.2 hw.2)
  have hOn (p:M) (hp:p∈e.target) : a p=b (q p) := if_pos hp
  have hOff (p:M) (hp:p∉K₀) : a p=0 := by
    by_cases h:p∈e.target
    · rw [hOn p h]
      apply hZero
      intro he
      exact hp ⟨e.symm p,⟨mem_univ _,he⟩,e.right_inv h⟩
    · exact if_neg h
  have hA : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ a := by
    intro p
    by_cases h:p∈e.target
    · have hq := ((actualMarkedChartTransverseReadout_smooth e) p h).contMDiffAt (e.open_target.mem_nhds h)
      exact (hb.contMDiff.contMDiffAt.comp p hq).congr_of_eventuallyEq (eventuallyEq_of_mem (e.open_target.mem_nhds h) hOn)
    · have hC' : p∈K₀ᶜ := fun hp↦h (hTarget hp)
      exact contMDiffAt_const.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hC.isClosed.isOpen_compl.mem_nhds hC') hOff)
  refine ⟨a,hC,hTarget,hA,hOn,hOff,?_⟩
  intro t y hy
  have hs := hSrc t y (hV hy)
  rw [hOn _ (e.map_source hs)]
  have hq : q (e (t,y))=y := congrArg (@Prod.snd T Y) (e.left_inv hs)
  rw [hq]
  exact hOne y hy

end CannasHarness.Chapter28ActualMarkedNativeCutoff
