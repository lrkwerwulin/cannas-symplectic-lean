import CannasHarness.CodexAIGCUnnumbered28ConeGeneration

/-! §28.3, printed p. 180: the actual opposite supporting facets, and the torus claim. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

open Set

namespace CannasHarness.Delzant
variable {n d : ℕ}

private theorem ch28Row_sum {m : ℕ} {ι : Type*} (v : Fin m → Fin n → ℤ)
    (a : Fin m) (s : Finset ι) (f : ι → Fin n → ℝ) :
    dualProjection v (∑ j ∈ s, f j) a = ∑ j ∈ s, dualProjection v (f j) a := by
  simp only [dualProjection, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem ch28Row_smul {m : ℕ} (v : Fin m → Fin n → ℤ)
    (a : Fin m) (x : Fin n → ℝ) (t : ℝ) :
    dualProjection v (t • x) a = t * dualProjection v x a := by
  simp only [dualProjection, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem ch28Row_add {m : ℕ} (v : Fin m → Fin n → ℤ)
    (a : Fin m) (x y : Fin n → ℝ) :
    dualProjection v (x + y) a = dualProjection v x a + dualProjection v y a := by
  simp only [dualProjection, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- At every actual Delzant vertex, select distinct active rows whose
evaluations on the primitive edge directions form a negative diagonal. -/
theorem ch28SupportingRows_of_edges
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (p : Fin n → ℝ)
    (hp : p ∈ (halfspacePolytope v bounds).extremePoints ℝ)
    (edges : Fin n ≃ {e : Set (Fin n → ℝ) // IsEdge (halfspacePolytope v bounds) e ∧ p ∈ e})
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i : Fin n, ∃ (q : Fin n → ℝ) (t : ℝ),
      q ∈ (edges i).1 ∧ 0 < t ∧ q = p + t • ch28CastVector (b i)) :
    ∃ face : Fin n ↪ Fin d,
      (∀ i, dualProjection v p (face i) = bounds (face i)) ∧
      (∀ i j, j ≠ i → dualProjection v (ch28CastVector (b j)) (face i) = 0) ∧
      (∀ i, dualProjection v (ch28CastVector (b i)) (face i) < 0) := by
  classical
  let e (i : Fin n) := ch28CastVector (b i)
  let C := ch28ActiveDirectionCone v bounds p
  let v' (a : Fin d) := if dualProjection v p a = bounds a then v a else 0
  have hv' (a : Fin d) (ha : dualProjection v p a = bounds a) :
      ∀ z, dualProjection v' z a = dualProjection v z a := by
    intro z
    have hv : v' a = v a := if_pos ha
    unfold dualProjection
    rw [hv]
  have hz' (a : Fin d) (ha : dualProjection v p a ≠ bounds a) :
      ∀ z, dualProjection v' z a = 0 := by
    intro z
    have hv : v' a = 0 := if_neg ha
    simp [dualProjection, hv]
  have hmask : halfspacePolytope v' 0 = C := by
    ext x
    constructor
    · intro hx a ha
      have h := hx a
      simpa only [hv' a ha, Pi.zero_apply] using h
    · intro hx a
      by_cases ha : dualProjection v p a = bounds a
      · simpa only [hv' a ha, Pi.zero_apply] using hx a ha
      · change dualProjection v' x a ≤ 0
        rw [hz' a ha]
  have hgen := ch28ActiveDirectionCone_iff_nonneg_sum_of_edges v bounds p hp edges b hb
  have he (i : Fin n) : e i ∈ C := by
    obtain ⟨q,t,hq,ht,rfl⟩ := hb i
    exact ch28ActiveDirectionCone_of_step v bounds p _ t ht
      ((edges i).property.1.2.1.subset hq)
  have hrow (i : Fin n) : ∃ a : Fin d, dualProjection v p a = bounds a ∧
      (∀ j, j ≠ i → dualProjection v (e j) a = 0) ∧ dualProjection v (e i) a < 0 := by
    let s := Finset.univ.erase i
    let x := ∑ j ∈ s, e j
    have hx : x ∈ C := by
      intro a ha
      rw [show x = ∑ j ∈ s, e j from rfl, ch28Row_sum]
      exact Finset.sum_nonpos (fun j _ ↦ he j a ha)
    let w : Fin 1 → Fin n → ℤ :=
      fun _ ↦ (ch28EdgeEvaluation b).symm (Pi.single i 1)
    have hw (j : Fin n) : dualProjection w (e j) 0 = if j = i then 1 else 0 := by
      have h := congrFun ((ch28EdgeEvaluation b).apply_symm_apply (Pi.single i 1)) j
      have hproj : dualProjection w (e j) 0 =
          (ch28EdgeEvaluation b (w 0) j : ℝ) := by
        rw [ch28EdgeEvaluation_apply]
        simp only [dualProjection, Int.cast_sum, Int.cast_mul, e, ch28CastVector]
      rw [hproj]
      change ((ch28EdgeEvaluation b ((ch28EdgeEvaluation b).symm (Pi.single i 1)) j : ℤ) : ℝ) = _
      rw [h]
      by_cases hji : j = i
      · subst j; simp
      · simp [hji]
    have hwC (y : Fin n → ℝ) (hy : y ∈ C) : 0 ≤ dualProjection w y 0 := by
      obtain ⟨a, ha, rfl⟩ := (hgen y).mp hy
      rw [ch28Row_sum]
      apply Finset.sum_nonneg
      intro j _
      change 0 ≤ dualProjection w (a j • e j) 0
      rw [ch28Row_smul, hw]
      split <;> simp [ha j]
    have hwx : dualProjection w x 0 = 0 := by
      rw [show x = ∑ j ∈ s, e j from rfl, ch28Row_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [hw, if_neg (Finset.ne_of_mem_erase hj)]
    by_contra! hn
    have hneg : -e i ∈ ch28ActiveDirectionCone v' 0 x := by
      intro a ha
      by_cases hap : dualProjection v p a = bounds a
      · have hax : dualProjection v x a = 0 := by
          simpa only [hv' a hap, Pi.zero_apply] using ha
        have hsum : (∑ j ∈ s, dualProjection v (e j) a) = 0 := by
          simpa only [x, ch28Row_sum] using hax
        have hoff (j : Fin n) (hji : j ≠ i) : dualProjection v (e j) a = 0 :=
          (Finset.sum_eq_zero_iff_of_nonpos (fun j _ ↦ he j a hap)).mp hsum j
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
        have hi := hn a hap hoff
        have hi0 := (he i) a hap
        have hz : dualProjection v (e i) a = 0 := le_antisymm hi0 hi
        have hrel : dualProjection v' (e i) a = 0 := by
          simpa only [hv' a hap] using hz
        rw [show -e i = (-1 : ℝ) • e i by simp, ch28Row_smul, hrel, mul_zero]
      · change dualProjection v' (-e i) a ≤ 0
        rw [hz' a hap]
    obtain ⟨t, ht, ht'⟩ :=
      (ch28ActiveDirectionCone_iff_exists_step v' 0 x (-e i) (hmask.symm ▸ hx)).mp hneg
    have hc := hwC _ (hmask ▸ ht')
    rw [ch28Row_add, ch28Row_smul, hwx, show -e i = (-1 : ℝ) • e i by simp,
      ch28Row_smul, hw, if_pos rfl] at hc
    linarith
  choose f hf hoff hneg using hrow
  refine ⟨⟨f, ?_⟩, hf, hoff, hneg⟩
  intro i j hij
  by_contra hne
  have h0 := hoff j i hne
  rw [← hij] at h0
  exact (ne_of_lt (hneg i)) h0

private theorem ch28Edge_point_eq_nonnegative_step
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (p : Fin n → ℝ)
    (hp : p ∈ (halfspacePolytope v bounds).extremePoints ℝ)
    (E : Set (Fin n → ℝ)) (hE : IsEdge (halfspacePolytope v bounds) E) (hpE : p ∈ E)
    (e : Fin n → ℝ) (hne : e ≠ 0)
    (hstep : ∃ t : ℝ, 0 < t ∧ p + t • e ∈ E)
    (q : Fin n → ℝ) (hq : q ∈ E) :
    ∃ s : ℝ, 0 ≤ s ∧ q = p + s • e := by
  obtain ⟨t,ht,htE⟩ := hstep
  have heC := ch28ActiveDirectionCone_of_step v bounds p e t ht (hE.2.1.subset htE)
  have hspan : e ∈ vectorSpan ℝ E := by
    have htspan : t • e ∈ vectorSpan ℝ E := by
      simpa only [vsub_eq_sub, add_sub_cancel_left] using
        (vsub_mem_vectorSpan ℝ htE hpE)
    simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using
      Submodule.smul_mem (vectorSpan ℝ E) t⁻¹ htspan
  have eqspan : ℝ ∙ e = vectorSpan ℝ E :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by simpa using hspan))
      ((finrank_span_singleton hne).trans hE.2.2.symm)
  have hqspan : q - p ∈ ℝ ∙ e := by
    rw [eqspan]
    exact vsub_mem_vectorSpan ℝ hq hpE
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hqspan
  have hqs : q = p + s • e := by rw [hs]; simp
  have hs0 : 0 ≤ s := by
    by_contra! hsneg
    have hn : -e ∈ ch28ActiveDirectionCone v bounds p := by
      apply ch28ActiveDirectionCone_of_step v bounds p (-e) (-s) (neg_pos.mpr hsneg)
      simpa only [smul_neg, neg_smul, neg_neg, ← hqs] using hE.2.1.subset hq
    exact hne (ch28ActiveDirectionCone_pointed v bounds p e hp heC hn)
  exact ⟨s,hs0,hqs⟩

/-- Actual Delzant hypotheses imply the opposite-facet matching, with no
separate incidence assumption. -/
theorem ch28OppositeFacetMatching_of_delzant
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) :
    Ch28OppositeFacetMatching v bounds := by
  let Δ := halfspacePolytope v bounds
  have hc : IsCompact Δ := by
    obtain ⟨s, -, hs⟩ := hD.1
    change IsCompact (halfspacePolytope v bounds)
    rw [hs]
    exact s.finite_toSet.isCompact_convexHull ℝ
  have hn : Δ.Nonempty := by
    obtain ⟨s, hs, he⟩ := hD.1
    change (halfspacePolytope v bounds).Nonempty
    rw [he]
    obtain ⟨p,hp⟩ := hs
    exact ⟨p, subset_convexHull ℝ _ hp⟩
  obtain ⟨p,hp⟩ := hc.extremePoints_nonempty hn
  refine ⟨p,hp,fun edges ↦ ?_⟩
  obtain ⟨canonical, b, hB⟩ := hD.2 p hp
  let perm : Fin n ≃ Fin n := edges.trans canonical.symm
  have hpE (i : Fin n) : canonical (perm i) = edges i := canonical.apply_symm_apply _
  let b' := b.reindex perm.symm
  have hb' (i : Fin n) : ∃ (q : Fin n → ℝ) (t : ℝ),
      q ∈ (edges i).1 ∧ 0 < t ∧ q = p + t • ch28CastVector (b' i) := by
    obtain ⟨q,t,hq,ht,he⟩ := hB (perm i)
    refine ⟨q,t,?_,ht,?_⟩
    · rwa [hpE] at hq
    · rw [show b' i = b (perm i) by simp [b']]
      exact he
  obtain ⟨face,ha,hoff,hd⟩ := ch28SupportingRows_of_edges v bounds p hp edges b' hb'
  have hwrite (j : Fin n) (q : Fin n → ℝ) (hq : q ∈ (edges j).1) :
      ∃ s : ℝ, 0 ≤ s ∧ q = p + s • ch28CastVector (b' j) := by
    apply ch28Edge_point_eq_nonnegative_step v bounds p hp _ (edges j).2.1 (edges j).2.2
    · intro E
      apply b'.ne_zero j
      funext k
      have Ek := congrFun E k
      change ((b' j k : ℤ) : ℝ) = 0 at Ek
      exact_mod_cast Ek
    · obtain ⟨z,t,hz,ht,he⟩ := hb' j
      exact ⟨t,ht,he ▸ hz⟩
    · exact hq
  refine ⟨face,ha,?_,?_⟩
  · intro i j hji q hq
    obtain ⟨s, -, rfl⟩ := hwrite j q hq
    rw [ch28Row_add, ch28Row_smul, hoff i j hji, mul_zero, add_zero, ha]
  · intro i q hq hqp
    obtain ⟨s, hs, he⟩ := hwrite i q hq
    have hsp : 0 < s := lt_of_le_of_ne hs (by
      intro h0
      exact hqp (by simpa [← h0] using he))
    rw [he, ch28Row_add, ch28Row_smul, ha]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hsp (hd i))

/-- The torus projection in §28.3 is onto and has connected kernel, from
the actual Delzant and primitive-facet hypotheses. -/
theorem ch28TorusProjection_surjective_connectedKernel_of_delzant
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    Function.Surjective (torusProjection v) ∧
      IsConnected {z : Fin d → Circle | torusProjection v z = 1} :=
  ch28TorusProjection_surjective_connectedKernel_of_delzant_matching v bounds hD hF
    (ch28OppositeFacetMatching_of_delzant v bounds hD)

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch28SupportingRows_of_edges

#print axioms CannasHarness.Delzant.ch28OppositeFacetMatching_of_delzant
#print axioms CannasHarness.Delzant.ch28TorusProjection_surjective_connectedKernel_of_delzant
