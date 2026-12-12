import CannasHarness.Chapter27ActualRegularBandScalarTranslation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27RegularBandProduct
open Ch27RegularBandLift Ch27NativeCompactFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual homeomorphism of the whole original CLOSED regular band
with the initial actual level times the interval. Forward is the true
time-(u-a) map, inverse reads original f and flows back by a-f(x).
All derivative, compact-continuation and genuine scalar-translation
inputs are derived; no supplied projection chart/flow witness.
Applicable also to empty bands and singleton regular-value bands. -/
theorem exists_actual_compact_regular_band_product (f : M → ℝ)
    (hf : ContMDiff IE IR ∞ f) (a b : ℝ) (hab : a ≤ b)
    (hreg : ∀ x : M, f x ∈ Icc a b → scalarNativeDifferential (E := E) f x ≠ 0) :
    ∃ H : ({x : M | f x = a} × Icc a b) ≃ₜ {x : M | f x ∈ Icc a b},
      (∀ z, f (H z).1 = z.2.1) ∧ ∀ z, (H.symm z).2.1 = f z.1 := by
  obtain ⟨V,P,_hV,htrans⟩ := exists_actual_compact_regular_band_translation_flow f hf a b hab hreg
  let A := {x : M | f x = a}
  let T := Icc a b
  let B := {x : M | f x ∈ T}
  let F₀ : A × T → M := fun z => P.eval (z.1.1,z.2.1-a)
  let G₀ : B → M := fun z => P.eval (z.1,a-f z.1)
  have ha : a ∈ T := ⟨le_rfl,hab⟩
  have hF (z : A × T) : f (F₀ z) = z.2.1 := by
    have hz1 : f z.1.1 = a := z.1.2
    have ht : f z.1.1 + (z.2.1-a) = z.2.1 := by rw [hz1]; ring
    exact (htrans _ (hz1.symm ▸ ha) _ (ht.symm ▸ z.2.2)).trans ht
  have hG (z : B) : f (G₀ z) = a := by
    have ht : f z.1 + (a-f z.1) = a := by ring
    exact (htrans _ z.2 _ (ht.symm ▸ ha)).trans ht
  let F : A × T → B := fun z => ⟨F₀ z,by
    change f (F₀ z) ∈ T
    rw [hF]
    exact z.2.2⟩
  let G : B → A × T := fun z => (⟨G₀ z,hG z⟩,⟨f z.1,z.2⟩)
  have hGF (z : A × T) : G (F z) = z := by
    apply Prod.ext
    · apply Subtype.ext
      change P.eval (P.eval (z.1.1,z.2.1-a),a-f (F₀ z)) = z.1.1
      rw [hF,← P.time_add,show a-z.2.1+(z.2.1-a)=0 by ring,P.zero]
    · apply Subtype.ext
      exact hF z
  have hFG (z : B) : F (G z) = z := by
    apply Subtype.ext
    change P.eval (P.eval (z.1,a-f z.1),f z.1-a) = z.1
    rw [← P.time_add,show f z.1-a+(a-f z.1)=0 by ring,P.zero]
  have hfc₀ : Continuous F₀ :=
    P.joint.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
  have hgc₀ : Continuous G₀ :=
    P.joint.comp (continuous_subtype_val.prodMk
      (continuous_const.sub (hf.continuous.comp continuous_subtype_val)))
  have hfc : Continuous F := hfc₀.subtype_mk _
  have hgc : Continuous G :=
    (hgc₀.subtype_mk _).prodMk ((hf.continuous.comp continuous_subtype_val).subtype_mk _)
  let H : (A × T) ≃ₜ B := ⟨⟨F,G,hGF,hFG⟩,hfc,hgc⟩
  exact ⟨H,hF,fun _ => rfl⟩

/-- Actual time-difference mutual homeomorphisms of any two levels
in the original closed regular band. This is not a claim that the
individual levels are connected. -/
theorem exists_actual_compact_regular_band_level_homeomorph (f : M → ℝ)
    (hf : ContMDiff IE IR ∞ f) (a b c d : ℝ) (hab : a ≤ b)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (hreg : ∀ x : M, f x ∈ Icc a b → scalarNativeDifferential (E := E) f x ≠ 0) :
    ∃ V : SmoothVectorField E M, ∃ P : ActualNativeCompleteFlow V,
      ∃ H : {x : M | f x = c} ≃ₜ {x : M | f x = d},
        (∀ x, (H x).1 = P.eval (x.1,d-c)) ∧
        ∀ x, (H.symm x).1 = P.eval (x.1,c-d) := by
  obtain ⟨V,P,_hV,htrans⟩ := exists_actual_compact_regular_band_translation_flow f hf a b hab hreg
  let F : {x : M | f x = c} → {x : M | f x = d} := fun z => ⟨P.eval (z.1,d-c),by
    have h₂ : f z.1 + (d-c) = d := by rw [z.2]; ring
    exact (htrans _ (z.2.symm ▸ hc) _ (h₂.symm ▸ hd)).trans h₂⟩
  let G : {x : M | f x = d} → {x : M | f x = c} := fun z => ⟨P.eval (z.1,c-d),by
    have h₂ : f z.1 + (c-d) = c := by rw [z.2]; ring
    exact (htrans _ (z.2.symm ▸ hd) _ (h₂.symm ▸ hc)).trans h₂⟩
  have hl : LeftInverse G F := by
    intro z
    apply Subtype.ext
    change P.eval (P.eval (z.1,d-c),c-d) = z.1
    rw [← P.time_add,show c-d+(d-c)=0 by ring,P.zero]
  have hr : RightInverse G F := by
    intro z
    apply Subtype.ext
    change P.eval (P.eval (z.1,c-d),d-c) = z.1
    rw [← P.time_add,show d-c+(c-d)=0 by ring,P.zero]
  have hFc : Continuous F := (P.joint.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  have hGc : Continuous G := (P.joint.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  exact ⟨V,P,⟨⟨F,G,hl,hr⟩,hFc,hGc⟩,fun _ => rfl,fun _ => rfl⟩

#print axioms exists_actual_compact_regular_band_product
#print axioms exists_actual_compact_regular_band_level_homeomorph
end CannasHarness.Smooth.Ch27RegularBandProduct
