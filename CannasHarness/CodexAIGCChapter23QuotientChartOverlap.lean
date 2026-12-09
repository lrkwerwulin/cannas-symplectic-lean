import CannasHarness.CodexAIGCChapter23NativeOrbitQuotientChart

/-! Cannas da Silva §23.2 PDF152:b006:
the actual native orbit quotient charts have smooth overlap maps, computed
by the identity slice, one saturated product inverse, and parameter
projection. The complement models have a common Euclidean dimension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23ProperSlice
open Ch23MomentImage

section Overlap
variable {D G E X K₁ K₂ : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂]
  [MulAction G X]
local notation "B" => Quotient (MulAction.orbitRel G X)
local notation "π" => Quotient.mk (MulAction.orbitRel G X)

omit [NormedSpace ℝ K₁] [NormedSpace ℝ K₂] in
/-- The concrete overlap map between actual native quotient charts
is the second product component of the other inverse at the identity slice. -/
theorem nativeOrbitQuotientTransition_eq
    (d₁ : OpenPartialHomeomorph (G × K₁) X) (d₂ : OpenPartialHomeomorph (G × K₂) X)
    (c₁ : OpenPartialHomeomorph B K₁) (c₂ : OpenPartialHomeomorph B K₂)
    (hi₁ : ∀ w ∈ c₁.target, c₁.symm w = π (d₁ (1,w)))
    (hs₂ : π ⁻¹' c₂.source = d₂.target)
    (hc₂ : ∀ x ∈ d₂.target, c₂ (π x) = (d₂.symm x).2) :
    EqOn (c₁.symm.trans c₂) (fun w ↦ (d₂.symm (d₁ (1,w))).2)
      (c₁.symm.trans c₂).source := by
  intro w hw
  have hmem : π (d₁ (1,w)) ∈ c₂.source := by
    rw [← hi₁ w hw.1]
    exact hw.2
  have hm₂ : d₁ (1,w) ∈ d₂.target := by
    rw [← hs₂]
    exact hmem
  change c₂ (c₁.symm w) = (d₂.symm (d₁ (1,w))).2
  rw [hi₁ w hw.1,hc₂ _ hm₂]

omit [ChartedSpace D G] [ChartedSpace E X] [NormedSpace ℝ K₁] [NormedSpace ℝ K₂] in
private theorem right_mem_trans (d₁ : OpenPartialHomeomorph (G × K₁) X)
    (d₂ : OpenPartialHomeomorph (G × K₂) X)
    (c₁ : OpenPartialHomeomorph B K₁) (c₂ : OpenPartialHomeomorph B K₂)
    (hi₁ : ∀ w ∈ c₁.target, c₁.symm w = π (d₁ (1,w)))
    (hs₂ : π ⁻¹' c₂.source = d₂.target) :
    MapsTo (fun w ↦ d₁ (1,w)) (c₁.symm.trans c₂).source d₂.target := by
  intro w hw
  rw [← hs₂]
  change π (d₁ (1,w)) ∈ c₂.source
  rw [← hi₁ w hw.1]
  exact hw.2

/-- Smoothness on the entire actual overlap source. Applying the same theorem
with the two charts interchanged gives the inverse transition. -/
theorem nativeOrbitQuotientTransition_contDiffOn
    (d₁ : OpenPartialHomeomorph (G × K₁) X) (d₂ : OpenPartialHomeomorph (G × K₂) X)
    (c₁ : OpenPartialHomeomorph B K₁) (c₂ : OpenPartialHomeomorph B K₂)
    (hd₁ : d₁.source = univ ×ˢ c₁.target)
    (hi₁ : ∀ w ∈ c₁.target, c₁.symm w = π (d₁ (1,w)))
    (hs₂ : π ⁻¹' c₂.source = d₂.target)
    (hc₂ : ∀ x ∈ d₂.target, c₂ (π x) = (d₂.symm x).2)
    (hD₁ : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K₁)) 𝓘(ℝ,E) ∞ d₁ d₁.source)
    (hD₂ : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,K₂)) ∞ d₂.symm d₂.target) :
    ContDiffOn ℝ ∞ (c₁.symm.trans c₂ : K₁ → K₂) (c₁.symm.trans c₂).source := by
  let R := (c₁.symm.trans c₂).source
  let i : K₁ → G × K₁ := fun w ↦ (1,w)
  have hi : ContMDiff 𝓘(ℝ,K₁) (𝓘(ℝ,D).prod 𝓘(ℝ,K₁)) ∞ i :=
    contMDiff_const.prodMk contMDiff_id
  have h₁ : ContMDiffOn 𝓘(ℝ,K₁) 𝓘(ℝ,E) ∞ (d₁ ∘ i) R := by
    apply hD₁.comp hi.contMDiffOn
    intro w hw
    rw [hd₁]
    exact ⟨mem_univ _,hw.1⟩
  have h₂ := hD₂.comp h₁ (right_mem_trans d₁ d₂ c₁ c₂ hi₁ hs₂)
  have hπ₂ : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,K₂)) 𝓘(ℝ,K₂) ∞ (Prod.snd : G × K₂ → K₂) :=
    contMDiff_snd
  exact (hπ₂.comp_contMDiffOn h₂).contDiffOn.congr
    (nativeOrbitQuotientTransition_eq d₁ d₂ c₁ c₂ hi₁ hs₂ hc₂)

omit [NormedSpace ℝ K₁] in
/-- V186's stated inverse by the actual slice point is the quotient
of the identity slot in its literal saturated product. -/
theorem nativeOrbitQuotientIdentitySlice_eq
    (s : K₁ → X)
    (d : OpenPartialHomeomorph (G × K₁) X) (c : OpenPartialHomeomorph B K₁)
    (hd : d.source = univ ×ˢ c.target)
    (he : EqOn d (fun z : G × K₁ ↦ z.1 • s z.2) d.source)
    (hi : ∀ w ∈ c.target, c.symm w = π (s w)) :
    ∀ w ∈ c.target, c.symm w = π (d (1,w)) := by
  intro w hw
  have hz : ((1 : G),w) ∈ d.source := hd.symm ▸ ⟨mem_univ _,hw⟩
  have hh : d (1,w) = (1 : G) • s w := he hz
  rw [hh,one_smul]
  exact hi w hw

#print axioms nativeOrbitQuotientIdentitySlice_eq
#print axioms nativeOrbitQuotientTransition_eq
#print axioms nativeOrbitQuotientTransition_contDiffOn
end Overlap

section Models
variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual complement to any injective orbit differential has the
same Euclidean model, independent of the point and complement. -/
def orbitComplementModel (L : D →ₗ[ℝ] E) (hL : Function.Injective L) (K : Submodule ℝ E)
    (hK : IsCompl L.range K) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ D)) ≃L[ℝ] K := by
  have h1 := (LinearEquiv.ofInjective L hL).finrank_eq
  have h2 := (Submodule.prodEquivOfIsCompl _ _ hK).finrank_eq
  rw [Module.finrank_prod, ← h1] at h2
  have hk : Module.finrank ℝ K = Module.finrank ℝ E - Module.finrank ℝ D := by omega
  exact ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin,hk])

#print axioms orbitComplementModel
end Models

section Recode
variable {B H K₁ K₂ : Type*} [TopologicalSpace B]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂]

/-- Recode a native quotient chart by a continuous linear model
equivalence, without changing the source or the quotient topology. -/
def recodeOrbitChart (A : H ≃L[ℝ] K₁) (c : OpenPartialHomeomorph B K₁) :
    OpenPartialHomeomorph B H :=
  c.trans A.symm.toHomeomorph.toOpenPartialHomeomorph

theorem recodeOrbitChart_source (A : H ≃L[ℝ] K₁) (c : OpenPartialHomeomorph B K₁) :
    (recodeOrbitChart A c).source = c.source := by
  rw [recodeOrbitChart, OpenPartialHomeomorph.trans_source]
  simp [Homeomorph.toOpenPartialHomeomorph]

theorem recodeOrbitChart_target (A : H ≃L[ℝ] K₁) (c : OpenPartialHomeomorph B K₁) :
    (recodeOrbitChart A c).target = A ⁻¹' c.target := by
  rw [recodeOrbitChart, OpenPartialHomeomorph.trans_target]
  simp [Homeomorph.toOpenPartialHomeomorph]

theorem recodeOrbitChart_apply (A : H ≃L[ℝ] K₁) (c : OpenPartialHomeomorph B K₁) (x : B) :
    recodeOrbitChart A c x = A.symm (c x) := rfl

theorem recodeOrbitChart_symm (A : H ≃L[ℝ] K₁) (c : OpenPartialHomeomorph B K₁) (x : H) :
    (recodeOrbitChart A c).symm x = c.symm (A x) := rfl

/-- The checked overlap remains smooth on the actual recoded overlap
when both charts use their common Euclidean model. -/
theorem recodeOrbitChart_transition_contDiffOn
    (A : H ≃L[ℝ] K₁) (C : H ≃L[ℝ] K₂)
    (c₁ : OpenPartialHomeomorph B K₁) (c₂ : OpenPartialHomeomorph B K₂)
    (hs : ContDiffOn ℝ ∞ (c₁.symm.trans c₂ : K₁ → K₂) (c₁.symm.trans c₂).source) :
    ContDiffOn ℝ ∞
      ((recodeOrbitChart A c₁).symm.trans (recodeOrbitChart C c₂) : H → H)
      ((recodeOrbitChart A c₁).symm.trans (recodeOrbitChart C c₂)).source := by
  let t := (recodeOrbitChart A c₁).symm.trans (recodeOrbitChart C c₂)
  have hmaps : MapsTo A t.source (c₁.symm.trans c₂).source := by
    intro w hw
    have ht : w ∈ (recodeOrbitChart A c₁).target := hw.1
    have hs' : (recodeOrbitChart A c₁).symm w ∈ (recodeOrbitChart C c₂).source := hw.2
    rw [recodeOrbitChart_target] at ht
    rw [recodeOrbitChart_symm, recodeOrbitChart_source] at hs'
    exact ⟨ht,hs'⟩
  exact C.symm.contDiff.comp_contDiffOn (hs.comp A.contDiff.contDiffOn hmaps)

#print axioms recodeOrbitChart_source
#print axioms recodeOrbitChart_target
#print axioms recodeOrbitChart_apply
#print axioms recodeOrbitChart_symm
#print axioms recodeOrbitChart_transition_contDiffOn
end Recode

end CannasHarness.Smooth.Ch23ProperSlice
