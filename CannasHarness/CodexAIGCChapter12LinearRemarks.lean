import CannasHarness.CodexAIGCLinearAndRecurrence
import CannasHarness.CodexAIGCAlmostComplex

/-! Additional exact linear statements in §12.2. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff
namespace CannasHarness.Book

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The two conditions immediately following Definition 12.2. -/
theorem ch12_compatible_iff_preserves_and_tames
    (Ω : LinearMap.BilinForm ℝ V) (hΩ : Ω.IsAlt)
    (J : V →ₗ[ℝ] V) (hJ : IsLinearComplexStructure J) :
    IsCompatibleComplexStructure Ω J ↔
      (∀ u v, Ω (J u) (J v) = Ω u v) ∧ (∀ u, u ≠ 0 → 0 < Ω u (J u)) := by
  have hs (u v : V) : Ω u v = -Ω v u := by
    have hh := hΩ (u + v)
    simp only [map_add, LinearMap.add_apply, hΩ u, hΩ v, zero_add, add_zero] at hh
    linarith
  constructor
  · rintro ⟨_, hsym, hp⟩
    refine ⟨fun u v => ?_, hp⟩
    rw [hsym (J u) v, hJ u, map_neg, ← hs u v]
  · rintro ⟨hpres, hp⟩
    refine ⟨hJ, fun u v => ?_, hp⟩
    have hh := hpres u (J v)
    rw [hJ v, map_neg, ← hs v (J u)] at hh
    exact hh.symm

/-- Pull a bilinear form back in both slots. -/
private def ch12PullBilin (G : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) :
    LinearMap.BilinForm ℝ V where
  toFun u := (G (J u)).comp J
  map_add' := by intro u v; ext z; simp
  map_smul' := by intro c u; ext z; simp

/-- Averaging an inner product makes the prescribed complex structure
orthogonal, and yields a symplectic form compatible with that J. -/
theorem ch12_exists_compatible_form_of_metric
    (J : V →ₗ[ℝ] V) (hJ : IsLinearComplexStructure J) (G₀ : Smooth.PositiveInnerProduct V) :
    ∃ G : Smooth.PositiveInnerProduct V, ∃ Ω : LinearMap.BilinForm ℝ V,
      (∀ u v, G.bilinear (J u) (J v) = G.bilinear u v) ∧
      (∀ u v, Ω u v = G.bilinear (J u) v) ∧
      Ω.IsAlt ∧ Ω.Nondegenerate ∧ IsCompatibleComplexStructure Ω J := by
  let G := G₀.bilinear + ch12PullBilin G₀.bilinear J
  have hG (u v : V) : G u v = G₀.bilinear u v + G₀.bilinear (J u) (J v) := rfl
  have hs (u v : V) : G u v = G v u := by
    rw [hG, hG, G₀.symmetric u v, G₀.symmetric (J u) (J v)]
  have hGpos (u : V) (hu : u ≠ 0) : 0 < G u u := by
    have hJu : J u ≠ 0 := by
      intro h
      have hh := hJ u
      rw [h, map_zero] at hh
      exact hu (neg_eq_zero.mp hh.symm)
    rw [hG]
    exact add_pos (G₀.positive u hu) (G₀.positive (J u) hJu)
  have hpres (u v : V) : G (J u) (J v) = G u v := by
    rw [hG, hG, hJ u, hJ v]
    simp only [map_neg, LinearMap.neg_apply, neg_neg, add_comm]
  let Ω : LinearMap.BilinForm ℝ V := LinearMap.comp G J
  have hΩ (u v : V) : Ω u v = G (J u) v := rfl
  have hind (u v : V) : Ω u (J v) = G u v := (hΩ u (J v)).trans (hpres u v)
  have hsk (u v : V) : Ω u v = -Ω v u := by
    have hh := hpres u (J v)
    rw [hJ v, map_neg, ← hΩ, hs u (J v), ← hΩ] at hh
    linarith
  have halt : Ω.IsAlt := by
    intro u
    have h := hsk u u
    linarith
  have hnd : Ω.Nondegenerate := by
    constructor
    · intro u hzero
      by_contra hu
      have h := hGpos u hu
      rw [← hind, hzero] at h
      exact lt_irrefl (0 : ℝ) h
    · intro u hzero
      by_contra hu
      have hz := hsk u (J u)
      rw [hzero, neg_zero, hind] at hz
      exact (hGpos u hu).ne' hz
  refine ⟨⟨G, hs, hGpos⟩, Ω, hpres, hΩ, halt, hnd, hJ, ?_, ?_⟩
  · intro u v
    rw [hind, hind, hs]
  · intro u hu
    rw [hind]
    exact hGpos u hu

/-- A coordinate inner product is available in each finite-dimensional
real vector space. -/
theorem ch12_exists_initial_metric [FiniteDimensional ℝ V] :
    Nonempty (Smooth.PositiveInnerProduct V) := by
  classical
  let b := Module.finBasis ℝ V
  let G : LinearMap.BilinForm ℝ V := {
    toFun u := {
      toFun v := ∑ i, b.repr u i * b.repr v i
      map_add' := by intro v w; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c v; simp [Finset.mul_sum, mul_left_comm] }
    map_add' := by intro u v; ext w; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intro c u; ext w; simp [Finset.mul_sum, mul_assoc] }
  have hG (u v : V) : G u v = ∑ i, b.repr u i * b.repr v i := rfl
  refine ⟨⟨G, fun u v => by simp only [hG, mul_comm], ?_⟩⟩
  intro u hu
  rw [hG]
  obtain ⟨i, hi⟩ : ∃ i, b.repr u i ≠ 0 := by
    by_contra! h
    apply hu
    apply b.repr.injective
    ext j
    simp [h j]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

/-- The converse in §12.2 Remark 4, on the original vector-space
models. This does not assert closedness for fields of forms on a manifold. -/
theorem ch12_complex_has_compatible_symplectic [FiniteDimensional ℝ V]
    (J : V →ₗ[ℝ] V) (hJ : IsLinearComplexStructure J) :
    ∃ Ω : LinearMap.BilinForm ℝ V, Ω.IsAlt ∧ Ω.Nondegenerate ∧ IsCompatibleComplexStructure Ω J := by
  obtain ⟨G₀⟩ := ch12_exists_initial_metric (V := V)
  obtain ⟨_, Ω, _, _, hΩ, hnd, hc⟩ := ch12_exists_compatible_form_of_metric J hJ G₀
  exact ⟨Ω,hΩ,hnd,hc⟩

/-- Fiberwise identity for the positive polar factor from §12.2.
The existence and regularity of the polar factors are not assumptions
hidden in the conclusion: this lemma uses explicit given factors. -/
theorem ch12_polar_induced_metric (G : Smooth.PositiveInnerProduct V)
    (Ω : LinearMap.BilinForm ℝ V) (J P : V →ₗ[ℝ] V)
    (hA : ∀ u v, Ω u v = G.bilinear (J (P u)) v)
    (horth : ∀ u v, G.bilinear (J u) (J v) = G.bilinear u v) :
    ∀ u v, Ω u (J v) = G.bilinear (P u) v := by
  intro u v
  exact (hA u (J v)).trans (horth (P u) v)

section SmoothFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- §12.2 Remark 2, in a fixed smooth linear trivialization on the
given parameter domain. This is a typechecked proposition, not a
proof of smooth parameter dependence or bundle gluing. -/
def ch12_smooth_compatible_family_statement (s : Set ℝ)
    (W g : ℝ → (E →L[ℝ] E →L[ℝ] ℝ)) : Prop :=
  ContDiffOn ℝ ∞ W s → ContDiffOn ℝ ∞ g s →
  (∀ t ∈ s, (∀ u : E, W t u u = 0) ∧
    (∀ u : E, (∀ v : E, W t u v = 0) → u = 0)) →
  (∀ t ∈ s, (∀ u v : E, g t u v = g t v u) ∧
    (∀ u : E, u ≠ 0 → 0 < g t u u)) →
  ∃ J : ℝ → (E →L[ℝ] E), ContDiffOn ℝ ∞ J s ∧
    ∀ t ∈ s, (∀ u : E, J t (J t u) = -u) ∧
    (∀ u v : E, W t u (J t v) = W t v (J t u)) ∧
    ∀ u : E, u ≠ 0 → 0 < W t u (J t u)

end SmoothFamily

#print axioms ch12_polar_induced_metric
#print axioms ch12_smooth_compatible_family_statement
#print axioms ch12_compatible_iff_preserves_and_tames
#print axioms ch12_exists_compatible_form_of_metric
#print axioms ch12_exists_initial_metric
#print axioms ch12_complex_has_compatible_symplectic

end CannasHarness.Book
