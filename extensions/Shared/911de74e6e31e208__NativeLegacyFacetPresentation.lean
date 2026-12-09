import CannasHarness.NativeAbstractFacetPresentation

set_option autoImplicit false
noncomputable section
open Set
namespace CannasHarness.Delzant

private theorem nativeEmpty_isFacet_iff {n : ℕ} (K : Set (Fin n → ℝ)) :
    IsFacet K (∅ : Set (Fin n → ℝ)) ↔ n = 1 := by
  have hspan : vectorSpan ℝ (∅ : Set (Fin n → ℝ)) = ⊥ := vectorSpan_empty ℝ _
  constructor
  · intro h
    have he := h.2.2
    rw [hspan,finrank_bot,zero_add] at he
    exact he.symm
  · intro hn
    unfold IsFacet
    refine ⟨convex_empty,⟨empty_subset _,by simp⟩,?_⟩
    rw [hspan,finrank_bot,zero_add,hn]

/-- Adapt the genuine nonempty-facet presentation to the historical
predicate. Its one-dimensional case includes the empty face, so precisely
one strictly inactive primitive row is added there. The represented
polytope, and all of its genuine facets, are unchanged. -/
theorem nativeAbstractDelzant_legacy_presentation {n : ℕ}
    {K : Set (Fin n → ℝ)} (hD : IsDelzant K) :
    ∃ (d : ℕ) (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ),
      K = halfspacePolytope v c ∧ IsFacetPresentation v c := by
  classical
  obtain ⟨d,v,c,hK,hinj,hfaces,hprim⟩ := nativeAbstractDelzant_nonempty_facet_presentation hD
  by_cases hdim : n = 1
  · subst n
    let w : Fin 1 → ℤ := fun _ ↦ 1
    let f := (nativeAbstractRowEval w).toContinuousLinearMap
    obtain ⟨s,hs,hsK⟩ := hD.1
    have hcpt : IsCompact K := hsK.symm ▸ s.finite_toSet.isCompact_convexHull ℝ
    have hne : K.Nonempty := hsK.symm ▸ (Finset.coe_nonempty.mpr hs).mono (subset_convexHull ℝ _)
    obtain ⟨p,hp,hpmax⟩ := hcpt.exists_isMaxOn hne f.continuous.continuousOn
    let b := f p + 1
    have hstrict (x : Fin 1 → ℝ) (hx : x ∈ K) : f x < b :=
      lt_of_le_of_lt (hpmax hx) (by simp [b])
    let v' := Fin.snoc (α := fun _ : Fin (d+1) ↦ Fin 1 → ℤ) v w
    let c' := Fin.snoc (α := fun _ : Fin (d+1) ↦ ℝ) c b
    have hK' : K = halfspacePolytope v' c' := by
      ext x
      constructor
      · intro hx i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [dualProjection,v',c',f,nativeAbstractRowEval] using (hstrict x hx).le
        · have hxj := (hK ▸ hx) j
          simpa [dualProjection,v',c'] using hxj
      · intro hx
        have h : x ∈ halfspacePolytope v c := by
          intro j
          simpa [dualProjection,v',c'] using hx (Fin.castSucc j)
        exact hK.symm ▸ h
    let A (i : Fin d) := {x ∈ K | dualProjection v x i = c i}
    let A' (i : Fin (d + 1)) := {x ∈ K | dualProjection v' x i = c' i}
    have hcast (i : Fin d) : A' i.castSucc = A i := by
      ext x
      simp [A',A,dualProjection,v',c']
    have hlast : A' (Fin.last d) = ∅ := by
      ext x
      constructor
      · intro hx
        have hEq : f x = b := by simpa [A',dualProjection,v',c',f,nativeAbstractRowEval] using hx.2
        exact ((hstrict x hx.1).ne hEq).elim
      · simp
    have hneA (i : Fin d) : (A i).Nonempty := ((hfaces _).mp ⟨i,rfl⟩).2
    refine ⟨d+1,v',c',hK',?_⟩
    unfold IsFacetPresentation
    dsimp only
    rw [← hK']
    change Function.Injective A' ∧ (∀ e, e ∈ range A' ↔ IsFacet K e) ∧ _
    refine ⟨?_,?_,?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun _ ↦ rfl) (fun j' hj ↦ ?_) j
        rw [hlast,hcast] at hj
        exact ((hneA j').ne_empty hj.symm).elim
      · refine Fin.lastCases (fun hi ↦ ?_) (fun j' h ↦ ?_) j
        · rw [hcast,hlast] at hi
          exact ((hneA i').ne_empty hi).elim
        · rw [hcast,hcast] at h
          exact congrArg Fin.castSucc (hinj h)
    · intro F
      constructor
      · rintro ⟨i,rfl⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [hlast]
          exact (nativeEmpty_isFacet_iff K).mpr rfl
        · rw [hcast]
          exact ((hfaces _).mp ⟨j,rfl⟩).1
      · intro hF
        by_cases hf : F.Nonempty
        · obtain ⟨i,he⟩ := (hfaces F).mpr ⟨hF,hf⟩
          exact ⟨i.castSucc,(hcast i).trans he⟩
        · exact ⟨Fin.last d,hlast.trans (Set.not_nonempty_iff_eq_empty.mp hf).symm⟩
    · intro i
      refine Fin.lastCases ?_ (fun j k h ↦ ?_) i
      · intro k
        rintro ⟨u,hu⟩
        have h := congrFun hu (0 : Fin 1)
        have hh : (1 : ℤ) = k * u 0 := by simpa [v',w,Pi.smul_apply,smul_eq_mul] using h
        exact Int.isUnit_iff.mp (isUnit_of_dvd_unit ⟨_,hh⟩ isUnit_one)
      · exact hprim j k (by simpa [v'] using h)
  · refine ⟨d,v,c,hK,?_⟩
    unfold IsFacetPresentation
    dsimp only
    rw [← hK]
    refine ⟨hinj,?_,hprim⟩
    intro F
    rw [hfaces]
    refine ⟨And.left,fun h ↦ ⟨h,?_⟩⟩
    by_contra hne
    have h0 : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    exact hdim ((nativeEmpty_isFacet_iff K).mp (h0 ▸ h))

end CannasHarness.Delzant
