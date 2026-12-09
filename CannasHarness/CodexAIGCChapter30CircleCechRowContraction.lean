import CannasHarness.CodexAIGCChapter30CircleLocallyFiniteFormSum
import CannasHarness.CodexAIGCChapter30CircleTotalDifferentials

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff Topology BigOperators
open Set Filter

namespace CannasHarness.Smooth.Ch30Chern
variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
  {U : ι → Set B} {k : ℕ}

variable (rho : SmoothPartitionOfUnity ι 𝓘(ℝ,E) B (univ : Set B))
  (hU : ∀ i, IsOpen (U i)) (hsub : rho.IsSubordinate U)

/-- Insert the partition index first in the genuine pair cochain. -/
def rowH1 (A : PairForms (E := E) U k) : PatchForms (E := E) U k :=
  fun i => ⟨fun x => ∑ᶠ r, rho r x • (A r i).form x,
    subordinate_finsum_form_smoothOn rho hU (hU i) hsub
      (fun r => (A r i).form) (fun r => (A r i).smooth)⟩

/-- Insert the partition index first in the genuine triple cochain. -/
def rowH2 (A : TripleForms (E := E) U k) : PairForms (E := E) U k :=
  fun i j => ⟨fun x => ∑ᶠ r, rho r x • (A r i j).form x,
    subordinate_finsum_form_smoothOn rho hU ((hU i).inter (hU j)) hsub
      (fun r => (A r i j).form) (fun r => ((A r i j).restrict
        (fun _ hx => ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩)).smooth)⟩

/-- Insert the partition index first in the genuine quadruple cochain. -/
def rowH3 (A : QuadForms (E := E) U k) : TripleForms (E := E) U k :=
  fun i j l => ⟨fun x => ∑ᶠ r, rho r x • (A r i j l).form x,
    subordinate_finsum_form_smoothOn rho hU (((hU i).inter (hU j)).inter (hU l)) hsub
      (fun r => (A r i j l).form) (fun r => ((A r i j l).restrict
        (fun _ hx => ⟨⟨⟨hx.1,hx.2.1.1⟩,hx.2.1.2⟩,hx.2.2⟩)).smooth)⟩

omit [IsManifold 𝓘(ℝ,E) ∞ B] in
private theorem rowWeighted_finsum_eq (x : B) (a : ι → TangentSpace 𝓘(ℝ,E) x [⋀^Fin k]→L[ℝ] ℝ) :
    (∑ᶠ r, rho r x • a r) = ∑ r ∈ rho.finsupport x, rho r x • a r := by
  apply finsum_eq_sum_of_support_subset
  rw [rho.coe_finsupport]
  intro r hr
  by_contra hn
  exact hr (by simp only [Function.mem_support, not_not] at hn; simp [hn])

/-- The horizontal Čech homotopy identity in degree one, on the actual pair overlap. -/
theorem cechRowHomotopy_one (A : PairForms (E := E) U k) (i j : ι)
    (x : ↥(U i ∩ U j)) :
    (delta0 (rowH1 rho hU hsub A) i j).form x +
      (rowH2 rho hU hsub (delta1 A) i j).form x = (A i j).form x := by
  change ((∑ᶠ r, rho r x • (A r j).form x) - (∑ᶠ r, rho r x • (A r i).form x)) +
    (∑ᶠ r, rho r x • ((A i j).form x - (A r j).form x + (A r i).form x)) =
    (A i j).form x
  simp only [rowWeighted_finsum_eq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ r ∈ rho.finsupport x, rho r x • (A i j).form x := by
      apply Finset.sum_congr rfl
      intro r _
      rw [smul_add, smul_sub]
      abel
    _ = _ := by rw [← Finset.sum_smul, rho.sum_finsupport (x : B) (Set.mem_univ _), one_smul]

/-- The horizontal Čech homotopy identity in degree two, on the actual triple overlap. -/
theorem cechRowHomotopy_two (A : TripleForms (E := E) U k) (i j l : ι)
    (x : ↥(triple U i j l)) :
    (delta1 (rowH2 rho hU hsub A) i j l).form x +
      (rowH3 rho hU hsub (delta2 A) i j l).form x = (A i j l).form x := by
  change ((∑ᶠ r, rho r x • (A r j l).form x) - (∑ᶠ r, rho r x • (A r i l).form x) +
      (∑ᶠ r, rho r x • (A r i j).form x)) +
    (∑ᶠ r, rho r x • ((A i j l).form x - (A r j l).form x + (A r i l).form x - (A r i j).form x)) =
    (A i j l).form x
  simp only [rowWeighted_finsum_eq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ r ∈ rho.finsupport x, rho r x • (A i j l).form x := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [smul_sub, smul_add]
      abel
    _ = _ := by rw [← Finset.sum_smul, rho.sum_finsupport (x : B) (Set.mem_univ _), one_smul]

omit [IsManifold 𝓘(ℝ,E) ∞ B] in
/-- Local representative choices away from Uᵣ∩V do not affect the weighted section on V. -/
theorem rowWeighted_congr {V : Set B} (hs : rho.IsSubordinate U) (A D : ι → Form E B k)
    (h : ∀ r, ∀ x ∈ U r ∩ V, A r x = D r x) :
    ∀ x ∈ V, (∑ᶠ r, rho r x • A r x) = ∑ᶠ r, rho r x • D r x := by
  intro x hx
  have he : (fun r => rho r x • A r x) = fun r => rho r x • D r x := by
    funext r
    by_cases hr : rho r x = 0
    · rw [hr, zero_smul, zero_smul]
    · have hr' : x ∈ U r := hs r (subset_closure hr)
      rw [h r x ⟨hr',hx⟩]
  rw [he]

#print axioms rowWeighted_congr
#print axioms cechRowHomotopy_one
#print axioms cechRowHomotopy_two
end CannasHarness.Smooth.Ch30Chern
