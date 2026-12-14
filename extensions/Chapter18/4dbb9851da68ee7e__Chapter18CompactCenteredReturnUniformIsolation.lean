import CannasHarness.Chapter18CompactPeriodCenteredCubeArithmetic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Compact uniform exclusion works in two pieces. A genuine
local injectivity chart at the central zero time gives ONE
neighborhood valid for all nearby base points. On the compact
complement inside the normalized cube, the absence of central
returns persists by the tube lemma and Hausdorffness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11700000
noncomputable section
open Set Function Filter Topology TopologicalSpace
namespace CannasHarness.Smooth.Ch18NativePeriodLattice

variable {B V M : Type} [TopologicalSpace B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] [T2Space M]

theorem compact_uniform_normalized_return_isolation
    (S : Set B) (hS : IsOpen S) (c : B) (hc : c∈S)
    (A : B → V→L[ℝ]V) (hAc : ContinuousOn A S) (hAi : ∀ b∈S, Injective (A b))
    (F : B×V → M) (hF : ContinuousOn F (Prod.fst ⁻¹' S))
    (σ : B → M) (hσ : ContinuousOn σ S)
    (hZero : ∀ b∈S, F (b,0) = σ b)
    {J : Set (B×V)} (hJ : IsOpen J) (hJ0 : (c,0)∈J) (hJi : Set.InjOn F J)
    (K : Set V) (hK : IsCompact K)
    (hCentral : ∀ u∈K, F (c,A c u) = σ c → u=0) :
    ∃ O : Opens B, c∈O ∧ (O : Set B) ⊆ S ∧
      ∀ b∈O, ∀ u∈K, F (b,A b u) = σ b → u=0 := by
  let X : Set (B×V) := Prod.fst ⁻¹' S
  have hX : IsOpen X := hS.preimage continuous_fst
  let P : B×V → B×V := fun z => (z.1,A z.1 z.2)
  let Z : B×V → B×V := fun z => (z.1,0)
  have hP : ContinuousOn P X := continuous_fst.continuousOn.prodMk
    ((hAc.comp continuous_fst.continuousOn (fun _ hz => hz)).clm_apply continuous_snd.continuousOn)
  have hZ : Continuous Z := continuous_fst.prodMk continuous_const
  let N := (X ∩ P ⁻¹' J) ∩ Z ⁻¹' J
  have hNo : IsOpen N := (hP.isOpen_inter_preimage hX hJ).inter (hJ.preimage hZ)
  have hn₀ : (c,0) ∈ N := by
    refine ⟨⟨hc,?_⟩,hJ0⟩
    change (c,A c (0:V)) ∈ J
    rw [map_zero]
    exact hJ0
  have hN₀ : ({c} : Set B) ×ˢ ({0} : Set V) ⊆ N := by
    rintro ⟨b,u⟩ ⟨hb,hu⟩
    have hb' : b=c := Set.mem_singleton_iff.mp hb
    have hu' : u=0 := Set.mem_singleton_iff.mp hu
    subst b
    subst u
    exact hn₀
  obtain ⟨S₁,U,hS₁,hU,hc₁,hU₀,hTube₁⟩ := generalized_tube_lemma
    (isCompact_singleton (x := c)) (isCompact_singleton (x := (0:V))) hNo hN₀
  have hc₁' : c∈S₁ := hc₁ (mem_singleton c)
  have hU₀' : (0:V)∈U := hU₀ (mem_singleton (0:V))
  let K' := K ∩ Uᶜ
  have hK' : IsCompact K' := hK.inter_right hU.isClosed_compl
  let R : B×V → M×M := fun z => (F (P z),σ z.1)
  have hR : ContinuousOn R X :=
    (hF.comp hP (fun _ hz => hz)).prodMk (hσ.comp continuous_fst.continuousOn (fun _ hz => hz))
  let N' := X ∩ R ⁻¹' (diagonal M)ᶜ
  have hNo' : IsOpen N' := hR.isOpen_inter_preimage hX isClosed_diagonal.isOpen_compl
  have hN₀' : ({c} : Set B) ×ˢ K' ⊆ N' := by
    rintro ⟨b,u⟩ ⟨hb,hu⟩
    have hbc : b=c := Set.mem_singleton_iff.mp hb
    subst b
    refine ⟨hc,?_⟩
    change ¬ F (c,A c u) = σ c
    intro h
    have hv : u=0 := hCentral u hu.1 h
    exact hu.2 (hv.symm ▸ hU₀')
  obtain ⟨S₂,U₂,hS₂,_,hc₂,hK₂,hTube₂⟩ := generalized_tube_lemma
    (isCompact_singleton (x := c)) hK' hNo' hN₀'
  let O : Opens B := ⟨(S₁ ∩ S₂) ∩ S,(hS₁.inter hS₂).inter hS⟩
  refine ⟨O,⟨⟨hc₁',hc₂ (mem_singleton c)⟩,hc⟩,inter_subset_right,?_⟩
  intro b hb u hu hEq
  by_cases hUu : u∈U
  · have hn := hTube₁ (show (b,u)∈S₁ ×ˢ U from ⟨hb.1.1,hUu⟩)
    have hp : (b,A b u)∈J := hn.1.2
    have hz : (b,(0:V))∈J := hn.2
    have he : (b,A b u) = (b,(0:V)) := hJi hp hz (hEq.trans (hZero b hb.2).symm)
    apply hAi b hb.2
    rw [map_zero]
    exact congrArg Prod.snd he
  · have hn := hTube₂ (show (b,u)∈S₂ ×ˢ U₂ from ⟨hb.1.2,hK₂ ⟨hu,hUu⟩⟩)
    have hne : ¬ F (b,A b u) = σ b := hn.2
    exact False.elim (hne hEq)

#print axioms compact_uniform_normalized_return_isolation
end CannasHarness.Smooth.Ch18NativePeriodLattice
