import CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeSaturatedTwoWindowGlue
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra

variable {G V E F M P:Type} [TopologicalSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph I₀ I₁ M P ∞

variable {a:G→M→M} {b:G→P→P} {μ:M→V} {ν:P→V}
  {Ω:Form E M 2} {Λ:Form F P 2} {L R:Set V}

/-- Pastes two actual arrows, not just two functions. Shared source
agreement gives shared inverse agreement because both true domains
and targets are saturated by the SAME original moment values. -/
theorem exists_actualNativeSaturatedComparison_glueTwo
    (e f:T) (he:ActualNativeSaturatedComparison a b μ ν Ω Λ L e)
    (hf:ActualNativeSaturatedComparison a b μ ν Ω Λ R f)
    (hEq:EqOn (e:M→P) f (e.source∩f.source)) :
    ∃g:T,ActualNativeSaturatedComparison a b μ ν Ω Λ (L∪R) g ∧
      EqOn g e e.source ∧ EqOn g f f.source := by
  classical
  let d : M→P := fun x↦if x∈e.source then e x else f x
  let v : P→M := fun y↦if y∈e.target then e.symm y else f.symm y
  have heD : EqOn d e e.source := fun _ hx↦if_pos hx
  have hfD : EqOn d f f.source := by
    intro x hx
    by_cases ht : x∈e.source
    · exact (heD ht).trans (hEq ⟨ht,hx⟩)
    · exact if_neg ht
  have heV : EqOn v e.symm e.target := fun _ hy↦if_pos hy
  have hfV : EqOn v f.symm f.target := by
    intro y hy
    by_cases ht : y∈e.target
    · let x := e.symm y
      have hx : x∈e.source := e.map_target ht
      have hxR : μ x∈R := (he.inverse_moment y ht).symm ▸ (hf.target_iff y).mp hy
      have hxF : x∈f.source := (hf.source_iff x).mpr hxR
      have hfX : f x=y := (hEq ⟨hx,hxF⟩).symm.trans (e.right_inv ht)
      exact (heV ht).trans ((f.left_inv hxF).symm.trans (congrArg (f.symm:P→M) hfX))
    · exact if_neg ht
  have hMd : ContMDiffOn I₀ I₁ ∞ d (e.source∪f.source) :=
    (e.contMDiffOn_toFun.congr heD).union_of_isOpen (f.contMDiffOn_toFun.congr hfD)
      e.open_source f.open_source
  have hMv : ContMDiffOn I₁ I₀ ∞ v (e.target∪f.target) :=
    (e.contMDiffOn_invFun.congr heV).union_of_isOpen (f.contMDiffOn_invFun.congr hfV)
      e.open_target f.open_target
  let g : T :=
    { toPartialEquiv :=
        { toFun := d
          invFun := v
          source := e.source∪f.source
          target := e.target∪f.target
          map_source' := by
            intro x hx
            rcases hx with hx|hx
            · exact Or.inl ((heD hx).symm ▸ e.map_source hx)
            · exact Or.inr ((hfD hx).symm ▸ f.map_source hx)
          map_target' := by
            intro y hy
            rcases hy with hy|hy
            · exact Or.inl ((heV hy).symm ▸ e.map_target hy)
            · exact Or.inr ((hfV hy).symm ▸ f.map_target hy)
          left_inv' := by
            intro x hx
            rcases hx with hx|hx
            · exact (congrArg v (heD hx)).trans ((heV (e.map_source hx)).trans (e.left_inv hx))
            · exact (congrArg v (hfD hx)).trans ((hfV (f.map_source hx)).trans (f.left_inv hx))
          right_inv' := by
            intro y hy
            rcases hy with hy|hy
            · exact (congrArg d (heV hy)).trans ((heD (e.map_target hy)).trans (e.right_inv hy))
            · exact (congrArg d (hfV hy)).trans ((hfD (f.map_target hy)).trans (f.right_inv hy)) }
      open_source := e.open_source.union f.open_source
      open_target := e.open_target.union f.open_target
      contMDiffOn_toFun := hMd
      contMDiffOn_invFun := hMv }
  have hS : g.source=μ ⁻¹' (L∪R) := by
    change e.source∪f.source=μ ⁻¹' (L∪R)
    rw [he.source_eq,hf.source_eq,preimage_union]
  have hT : g.target=ν ⁻¹' (L∪R) := by
    change e.target∪f.target=ν ⁻¹' (L∪R)
    rw [he.target_eq,hf.target_eq,preimage_union]
  refine ⟨g,⟨he.window_open.union hf.window_open,hS,hT,?_,?_,?_,?_⟩,heD,hfD⟩
  · intro c x hx
    change x∈e.source∪f.source at hx
    rcases hx with hx|hx
    · obtain ⟨ht,hE⟩ := he.action_source c x hx
      exact ⟨Or.inl ht,(heD ht).trans (hE.trans (congrArg (b c) (heD hx).symm))⟩
    · obtain ⟨ht,hF⟩ := hf.action_source c x hx
      exact ⟨Or.inr ht,(hfD ht).trans (hF.trans (congrArg (b c) (hfD hx).symm))⟩
  · intro c y hy
    change y∈e.target∪f.target at hy
    exact hy.elim (fun ht↦Or.inl (he.action_target c y ht)) (fun ht↦Or.inr (hf.action_target c y ht))
  · intro x hx
    change x∈e.source∪f.source at hx
    exact hx.elim
      (fun ht↦(congrArg ν (heD ht)).trans (he.physical_moment x ht))
      (fun ht↦(congrArg ν (hfD ht)).trans (hf.physical_moment x ht))
  · intro x hx
    change x∈e.source∪f.source at hx
    rcases hx with hx|hx
    · have hn : ∀ᶠ w in 𝓝 x,w∈e.source := e.open_source.mem_nhds hx
      have h : d=ᶠ[𝓝 x](e:M→P) := hn.mono (fun _ ht↦heD ht)
      exact (actualNativeSaturated_pullback_eventuallyEq d (e:M→P) Λ x h).trans (he.physical_form x hx)
    · have hn : ∀ᶠ w in 𝓝 x,w∈f.source := f.open_source.mem_nhds hx
      have h : d=ᶠ[𝓝 x](f:M→P) := hn.mono (fun _ ht↦hfD ht)
      exact (actualNativeSaturated_pullback_eventuallyEq d (f:M→P) Λ x h).trans (hf.physical_form x hx)

#print axioms exists_actualNativeSaturatedComparison_glueTwo
end CannasHarness.Chapter28ActualNativeSaturatedTwoWindowGlue
