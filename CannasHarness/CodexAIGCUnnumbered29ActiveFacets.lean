import CannasHarness.CodexAIGCUnnumbered29CommonFace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! §29.3: active facet exhaustion at vertices and free action on the actual zero level. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

open Set
namespace CannasHarness.Delzant
variable {n d : ℕ}

private theorem ch29Eval_step (v : Fin d → Fin n → ℤ) (p : Fin n → ℝ)
    (a : Fin n → ℝ) (e : Fin n → Fin n → ℝ) (r : Fin d) :
    dualProjection v (p + ∑ j, a j • e j) r =
      dualProjection v p r + ∑ j, a j * dualProjection v (e j) r := by
  simp only [dualProjection, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]

/-- At every actual vertex the selected normal basis exhausts the active
facets. If a further active row were strictly negative on two primitive
edges, its facet would have affine dimension at most n−2. -/
theorem ch29ActiveFacets_eq_range_of_delzant
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (p : Fin n → ℝ) (hp : p ∈ (halfspacePolytope v bounds).extremePoints ℝ) :
    ∃ (face : Fin n ↪ Fin d) (c : Module.Basis (Fin n) ℤ (Fin n → ℤ)),
      (∀ i, v (face i) = c i) ∧
      ∀ r, dualProjection v p r = bounds r ↔ r ∈ range face := by
  classical
  let Δ := halfspacePolytope v bounds
  let F (r : Fin d) := {q ∈ Δ | dualProjection v q r = bounds r}
  obtain ⟨edges,b,hb⟩ := hD.2 p hp
  let e (j : Fin n) := ch28CastVector (b j)
  have hg := ch28ActiveDirectionCone_iff_nonneg_sum_of_edges v bounds p hp edges b hb
  obtain ⟨face,ha,hoff,hd⟩ := ch28SupportingRows_of_edges v bounds p hp edges b hb
  have he (j : Fin n) : e j ∈ ch28ActiveDirectionCone v bounds p := by
    obtain ⟨q,t,hq,ht,rfl⟩ := hb j
    exact ch28ActiveDirectionCone_of_step v bounds p _ t ht
      ((edges j).property.1.2.1.subset hq)
  have hqC (q : Fin n → ℝ) (hq : q ∈ Δ) :
      ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ q = p + ∑ j, a j • e j := by
    have hq' : q-p ∈ ch28ActiveDirectionCone v bounds p := by
      apply ch28ActiveDirectionCone_of_step v bounds p _ 1 one_pos
      simpa using hq
    obtain ⟨a,ha',hs⟩ := (hg _).mp hq'
    exact ⟨a,ha',by rw [hs]; abel⟩
  have hPair (r : Fin d) (j : Fin n) : dualProjection v (e j) r =
      (ch28EdgeEvaluation b (v r) j : ℝ) := by
    rw [ch28EdgeEvaluation_apply]
    simp only [dualProjection, Int.cast_sum, Int.cast_mul, e, ch28CastVector]
  have hn (r : Fin d) (hr : dualProjection v p r = bounds r) :
      ∃ i, dualProjection v (e i) r < 0 := by
    by_contra! hz
    have h0 : ch28EdgeEvaluation b (v r) = ch28EdgeEvaluation b 0 := by
      rw [map_zero]
      funext j
      have heq := le_antisymm (he j r hr) (hz j)
      rw [hPair] at heq
      exact_mod_cast heq
    have h1 : v r = 0 := (ch28EdgeEvaluation b).injective h0
    have hprim := hF.2.2 r 0 ⟨0, by simpa using h1⟩
    norm_num at hprim
  have hcoeff (r : Fin d) (hr : dualProjection v p r = bounds r)
      (a : Fin n → ℝ) (hpa : ∀ i, 0 ≤ a i) :
      dualProjection v (p + ∑ j, a j • e j) r = bounds r ↔
        ∀ j, dualProjection v (e j) r < 0 → a j = 0 := by
    have heval (j : Fin n) : dualProjection v (e j) r ≤ 0 := he j r hr
    rw [ch29Eval_step, hr, add_eq_left]
    constructor
    · intro hh j hj
      have hj0 := (Finset.sum_eq_zero_iff_of_nonpos
        (fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hpa k) (heval k))).mp hh j (Finset.mem_univ _)
      exact (mul_eq_zero.mp hj0).resolve_right hj.ne
    · intro hh
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : dualProjection v (e j) r < 0
      · rw [hh j hj, zero_mul]
      · rw [le_antisymm (heval j) (le_of_not_gt hj), mul_zero]
  have hone (r : Fin d) (hr : dualProjection v p r = bounds r)
      (i j : Fin n) (hi : dualProjection v (e i) r < 0)
      (hj : dualProjection v (e j) r < 0) : j = i := by
    by_contra hij
    let s := (Finset.univ.erase i).erase j
    let M := Submodule.span ℝ (↑(s.image e) : Set (Fin n → ℝ))
    have hpF : p ∈ F r := ⟨hp.1,hr⟩
    have hle : vectorSpan ℝ (F r) ≤ M := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hpF]
      apply Submodule.span_le.mpr
      rintro _ ⟨q,hq,rfl⟩
      obtain ⟨a,ha',hqa⟩ := hqC q hq.1
      have hh : ∀ k, dualProjection v (e k) r < 0 → a k = 0 :=
        (hcoeff r hr a ha').mp (hqa ▸ hq.2)
      change q - p ∈ M
      rw [hqa, add_sub_cancel_left]
      have hs : (∑ k ∈ s, a k • e k) = ∑ k, a k • e k :=
        Finset.sum_subset (Finset.subset_univ _) (fun k _ hk ↦ by
          by_cases hkj : k = j
          · rw [hkj, hh j hj, zero_smul]
          · have hki : k = i := by
              by_contra hki
              exact hk (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩⟩)
            rw [hki, hh i hi, zero_smul])
      rw [← hs]
      exact Submodule.sum_mem M fun k hk ↦ Submodule.smul_mem M _ <|
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hk))
    have hf : IsFacet Δ (F r) := hF.2.1 _ |>.mp ⟨r,rfl⟩
    have hdim := Submodule.finrank_mono hle
    have hm : Module.finrank ℝ M ≤ (s.image e).card := finrank_span_finset_le_card _
    have hcard := Finset.card_image_le (s := s) (f := e)
    have hs : s.card + 2 = n := by
      have hs₁ := Finset.card_erase_add_one (Finset.mem_univ i)
      have hs₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
      rw [Finset.card_univ, Fintype.card_fin] at hs₁
      change s.card + 1 = _ at hs₂
      omega
    have hf' := hf.2.2
    omega
  have hRange (r : Fin d) (hr : dualProjection v p r = bounds r) : r ∈ range face := by
    obtain ⟨i,hi⟩ := hn r hr
    refine ⟨i, ?_⟩
    apply hF.1
    change F (face i) = F r
    ext q
    constructor <;> intro hq
    all_goals
      obtain ⟨a,ha',hqa⟩ := hqC q hq.1
      refine ⟨hq.1, ?_⟩
      rw [hqa]
    · apply (hcoeff r hr a ha').2
      intro j hj
      rw [hone r hr i j hi hj]
      exact (hcoeff (face i) (ha i) a ha').1 (hqa ▸ hq.2) i (hd i)
    · apply (hcoeff (face i) (ha i) a ha').2
      intro j hj
      have hji : j = i := by
        by_contra hne
        have hz := hoff i j hne
        exact hj.ne hz
      rw [hji]
      exact (hcoeff r hr a ha').1 (hqa ▸ hq.2) i hi
  obtain ⟨c,hc⟩ := ch28VertexNormalsBasis_of_edgeEvaluation v face b hF.2.2
    (fun i j hji ↦ by have H := hoff i j hji; rw [hPair] at H; exact_mod_cast H)
    (fun i ↦ by have H := hd i; rw [hPair] at H; exact_mod_cast H)
  exact ⟨face,c,hc,fun r ↦ ⟨hRange r, by rintro ⟨i,rfl⟩; exact ha i⟩⟩

/-- The kernel of the book's torus projection acts freely at every point of
the book's actual zero level, with no additional incidence hypothesis. -/
theorem ch29FreeLevel_of_delzant
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (z : Fin d → ℂ) (hz : z ∈ zeroLevel v bounds) (a : Fin d → Circle)
    (ha : torusProjection v a = 1) (hfix : diagonalAction a z = z) : a = 1 := by
  obtain ⟨x,hx⟩ := hz
  have hxD : x ∈ halfspacePolytope v bounds := by
    intro i
    change dualProjection v x i ≤ bounds i
    rw [congrFun hx i]
    change bounds i - Real.pi * ‖z i‖ ^ 2 ≤ bounds i
    exact sub_le_self _ (by positivity)
  obtain ⟨p,hp,hret⟩ := ch29Exists_vertex_with_active_superset v bounds x hD.1 hxD
  obtain ⟨face,c,hc,hact⟩ := ch29ActiveFacets_eq_range_of_delzant v bounds hD hF p hp
  exact ch29FreeLevel_of_active_subset v bounds x z hx.symm face c hc
    (fun i hi ↦ (hact i).mp (hret i hi)) a ha hfix

/-- The literal stabilizer over an actual vertex maps bijectively onto the
residual torus, under only the Delzant and primitive-facet hypotheses. -/
theorem ch29VertexStabilizer_bijOn_of_vertex
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (p : Fin n → ℝ) (hp : p ∈ (halfspacePolytope v bounds).extremePoints ℝ)
    (z : Fin d → ℂ) (hz : ambientMoment bounds z = dualProjection v p) :
    BijOn (torusProjection v) {a : Fin d → Circle | diagonalAction a z = z} univ := by
  obtain ⟨face,c,hc,hact⟩ := ch29ActiveFacets_eq_range_of_delzant v bounds hD hF p hp
  exact ch29VertexStabilizer_bijOn_of_active_eq v bounds p z hz face c hc hact

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29ActiveFacets_eq_range_of_delzant

#print axioms CannasHarness.Delzant.ch29FreeLevel_of_delzant
#print axioms CannasHarness.Delzant.ch29VertexStabilizer_bijOn_of_vertex
