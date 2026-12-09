import NativeCoisotropicMoserPencil
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Compactness.Compact

/-! Uniform whole-zero-level nondegeneracy for the moment-preserving
relative Moser interpolation of Lemma 30.6. The result is modelwise:
the ambient equivariant collar and relative-primitive flow are separate. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section
open Set
namespace NativeCoisotropicMoserPencil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {A : Type*} [TopologicalSpace A]

/-- Joint continuous interpolation preserves nondegeneracy throughout a
single open neighborhood of the compact level for the entire time interval. -/
theorem uniform_bijective_pencil_near_compact
    (e : E ≃L[ℝ] Dual E) (K : Set A) (hK : IsCompact K)
    (B₀ B₁ : A → TwoTensor E) (hB₀ : Continuous B₀) (hB₁ : Continuous B₁)
    (hCenter : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Bijective (pencil (B₀ x) (B₁ x) t)) :
    ∃ U : Set A, IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (pencil (B₀ x) (B₁ x) t) := by
  let inv : Dual E →L[ℝ] E := e.symm.toContinuousLinearMap
  let f (q : A × ℝ) : E →L[ℝ] E := inv.comp (pencil (B₀ q.1) (B₁ q.1) q.2)
  have hf : Continuous f := by
    letI : SeminormedAddCommGroup (TwoTensor E) := ContinuousLinearMap.toSeminormedAddCommGroup
    letI : IsTopologicalAddGroup (TwoTensor E) := SeminormedAddCommGroup.toIsTopologicalAddGroup
    have ha : Continuous (fun q : A × ℝ ↦ (1 : ℝ) - q.2) :=
      continuous_const.sub continuous_snd
    have hb : Continuous (fun q : A × ℝ ↦ (1-q.2) • B₀ q.1) :=
      ha.smul (hB₀.comp continuous_fst)
    have hc : Continuous (fun q : A × ℝ ↦ q.2 • B₁ q.1) :=
      continuous_snd.smul (hB₁.comp continuous_fst)
    exact ((ContinuousLinearMap.compL ℝ E (Dual E) E inv).continuous).comp (hb.add hc)
  let O := f ⁻¹' {u : E →L[ℝ] E | IsUnit u}
  have hO : IsOpen O := Units.isOpen.preimage hf
  have hSeg : K ×ˢ Icc (0 : ℝ) 1 ⊆ O := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change IsUnit (f (x,t))
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    exact e.symm.bijective.comp (hCenter x hx t ht)
  obtain ⟨U,V,hU,_,hKU,hIV,hUV⟩ := generalized_tube_lemma hK isCompact_Icc hO hSeg
  refine ⟨U,hU,hKU,fun x hx t ht ↦ ?_⟩
  have hh : IsUnit (f (x,t)) := hUV ⟨hx,hIV ht⟩
  have h := ContinuousLinearMap.isUnit_iff_bijective.mp hh
  refine ⟨fun a b he ↦ h.1 (congrArg inv he),?_⟩
  intro α
  obtain ⟨v,hv⟩ := h.2 (inv α)
  exact ⟨v,e.symm.injective hv⟩

/-- Substitute the native common-moment, same-level comparison into the
compact relative tube criterion. This does not require agreeing mixed
normal components at the zero level. -/
theorem uniform_coisotropic_pencil [FiniteDimensional ℝ E]
    (e : E ≃L[ℝ] Dual E) (K : Set A) (hK : IsCompact K)
    (B₀ B₁ : A → TwoTensor E) (hB₀ : Continuous B₀) (hB₁ : Continuous B₁)
    (hCenter : ∀ x ∈ K, ∃ (Ω : E ≃L[ℝ] Dual E) (dμ : Dual E) (X N : E),
      B₀ x = Ω.toContinuousLinearMap ∧ dμ N = 1 ∧
      (∀ a b, Ω a b = -Ω b a) ∧ (∀ a b, B₁ x a b = -B₁ x b a) ∧
      Ω X = dμ ∧ B₁ x X = dμ ∧
      (∀ v w, dμ v = 0 → dμ w = 0 → B₁ x v w = Ω v w)) :
    ∃ U : Set A, IsOpen U ∧ K ⊆ U ∧
      ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective (pencil (B₀ x) (B₁ x) t) := by
  apply uniform_bijective_pencil_near_compact e K hK B₀ B₁ hB₀ hB₁
  intro x hx t _
  obtain ⟨Ω,dμ,X,N,hΩ,hN,h₀,h₁,hm₀,hm₁,htan⟩ := hCenter x hx
  rw [hΩ]
  exact pencil_bijective_of_common_level Ω (B₁ x) dμ X N hN h₀ h₁ hm₀ hm₁ htan t

end NativeCoisotropicMoserPencil
