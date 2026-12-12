import CannasHarness.Chapter28ActualMarkedQuadraticCutoff
import Mathlib.Geometry.Manifold.LocalDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualMarkedSpacetimeRectangle

variable {T D Y E M:Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D T]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₓ" => 𝓘(ℝ,D×Y)
local notation "I₀" => 𝓘(ℝ,E)
local instance cutoffMixedAtlas : ChartedSpace (D×Y) (T×Y) := prodChartedSpace D T Y Y

/-- A true open spacetime comparison neighborhood of the whole
compact marked center over the closed unit time interval contains
a common angle–transverse rectangle for a slightly larger closed
time interval. No uniform margin is assumed. -/
theorem exists_actualMarkedSpacetimeRectangle
    (e:PartialDiffeomorph Iₓ I₀ (T×Y) M ∞) (Ω:Set (ℝ×M)) (hΩ:IsOpen Ω)
    (hSrc:∀l:T,(l,0)∈e.source)
    (hAxis:∀s∈Icc (0:ℝ) 1,∀l:T,(s,e (l,0))∈Ω) :
    ∃ε>0, ε<1 ∧ ∃V:Set Y,
      IsOpen V ∧ (0:Y)∈V ∧
      ∀s∈Icc (-ε) (1+ε),∀l:T,∀y∈V,(l,y)∈e.source ∧ (s,e (l,y))∈Ω := by
  let p : (ℝ×T)×Y→T×Y := fun z↦(z.1.2,z.2)
  let f : (ℝ×T)×Y→ℝ×M := fun z↦(z.1.1,e (p z))
  let W := p ⁻¹' e.source
  let V₀ := W∩f ⁻¹' Ω
  have hp : Continuous p := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hW : IsOpen W := e.open_source.preimage hp
  have hf : ContinuousOn f W :=
    (continuous_fst.comp continuous_fst).continuousOn.prodMk
      (e.contMDiffOn_toFun.continuousOn.comp hp.continuousOn (fun _ h↦h))
  have hV₀ : IsOpen V₀ := hf.isOpen_inter_preimage hW hΩ
  let K := (Icc (0:ℝ) 1)×ˢ(univ:Set T)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hU : K×ˢ({0}:Set Y)⊆V₀ := by
    intro z hz
    have h0 : z.2=0 := mem_singleton_iff.mp hz.2
    refine ⟨?_,?_⟩
    · change (z.1.2,z.2)∈e.source
      rw [h0]
      exact hSrc z.1.2
    · change (z.1.1,e (z.1.2,z.2))∈Ω
      rw [h0]
      exact hAxis z.1.1 hz.1.1 z.1.2
  obtain ⟨S,V,hS,hV,hKS,h0V,hSV⟩ := generalized_tube_lemma hK isCompact_singleton hV₀ hU
  obtain ⟨A,B,hA,_,hIA,hTB,hAB⟩ := generalized_tube_lemma
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)) (show IsCompact (univ:Set T) from isCompact_univ) hS hKS
  have h0A : (0:ℝ)∈A := hIA ⟨le_rfl,zero_le_one⟩
  have h1A : (1:ℝ)∈A := hIA ⟨zero_le_one,le_rfl⟩
  obtain ⟨r₀,hr₀,hB₀⟩ := Metric.isOpen_iff.mp hA 0 h0A
  obtain ⟨r₁,hr₁,hB₁⟩ := Metric.isOpen_iff.mp hA 1 h1A
  let ε : ℝ := min (1/2) (min (r₀/2) (r₁/2))
  have hε : 0<ε := lt_min (by norm_num) (lt_min (half_pos hr₀) (half_pos hr₁))
  have hε₀ : ε<r₀ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  have hε₁ : ε<r₁ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁))
  have hE : ε<1 := (min_le_left _ _).trans_lt (by norm_num)
  have hIA' : Icc (-ε) (1+ε)⊆A := by
    intro s hs
    by_cases h0 : s<0
    · apply hB₀
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg h0]
      linarith [hs.1,hε₀]
    · by_cases h1 : 1<s
      · apply hB₁
        rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr h1)]
        linarith [hs.2,hε₁]
      · exact hIA ⟨le_of_not_gt h0,le_of_not_gt h1⟩
  refine ⟨ε,hε,hE,V,hV,h0V (mem_singleton _),?_⟩
  intro s hs l y hy
  have hPair : ((s,l),y)∈V₀ := hSV (show ((s,l),y)∈S×ˢV from ⟨hAB ⟨hIA' hs,hTB (mem_univ l)⟩,hy⟩)
  exact hPair

end CannasHarness.Chapter28ActualMarkedSpacetimeRectangle
