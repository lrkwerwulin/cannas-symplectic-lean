import CannasHarness.HW23ActualStockBorelBundle
import Mathlib.Topology.UnitInterval

/-! HW23(2c), an actual singular-edge prerequisite for the nontrivial Borel projection.
Using the genuine principal chart trivializations, lift the given continuous clock,
not just the two endpoints. No connectedness of the fiber, covering-map hypothesis,
or general homotopy lifting theorem is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

noncomputable section
open Set Topology Bundle
open scoped Bundle unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelGivenPathLift

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualStockBorelBundle
open scoped CannasHarness.Smooth.HW23ActualStockBorelBundle

section FiniteClock

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {p : Z → B} {ι : Type*}

/-- Starting at an actual point of a fiber, paste the horizontal lifts in a finite
closed subdivision of the given unit interval. Each segment uses the preceding
segment's ending fiber coordinate in its own trivialization. -/
theorem exists_genuineTrivialization_pathLift (charts : ι → Trivialization F p)
    (γ : C(I,B)) (hcover : ∀ s : I, ∃ i, γ s ∈ (charts i).baseSet)
    (x : Z) (hx : p x = γ 0) :
    ∃ L : C(I,Z), L 0 = x ∧ ∀ s, p (L s) = γ s := by
  classical
  obtain ⟨t,h0,hmono,⟨N,hN⟩,hwindow⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i ↦ γ ⁻¹' (charts i).baseSet)
      (fun i ↦ (charts i).open_baseSet.preimage γ.continuous)
      (fun s _ ↦ mem_iUnion.mpr (hcover s))
  have prefixLift (n : ℕ) :
      ∃ g : I → Z, ContinuousOn g (Iic (t n)) ∧ g 0 = x ∧
        ∀ s ≤ t n, p (g s) = γ s := by
    induction n with
    | zero =>
      refine ⟨fun _ ↦ x,continuous_const.continuousOn,rfl,?_⟩
      intro s hs
      have hs' : s = 0 := le_antisymm (h0 ▸ hs) bot_le
      subst s
      exact hx
    | succ n ih =>
      obtain ⟨g,hgcont,hgzero,hgproj⟩ := ih
      obtain ⟨i,hi⟩ := hwindow n
      let T := charts i
      let S := Icc (t n) (t (n+1))
      have hstep : t n ≤ t (n+1) := hmono (Nat.le_succ n)
      have hbase (s : I) (hs : s ∈ S) : γ s ∈ T.baseSet := hi hs
      let ℓ : I → Z := fun s ↦ T.lift (g (t n)) (γ s)
      have hℓcont : ContinuousOn ℓ S := by
        change ContinuousOn (T.toOpenPartialHomeomorph.symm ∘ fun s : I ↦ (γ s,(T (g (t n))).2)) S
        exact T.continuousOn_invFun.comp
          (γ.continuous.prodMk continuous_const).continuousOn
          (fun s hs ↦ T.mem_target.2 (hbase s hs))
      have hℓproj (s : I) (hs : s ∈ S) : p (ℓ s) = γ s :=
        T.proj_lift (hbase s hs)
      have hleftbase : p (g (t n)) ∈ T.baseSet := by
        rw [hgproj _ le_rfl]
        exact hbase _ ⟨le_rfl,hstep⟩
      have hseam : ℓ (t n) = g (t n) :=
        (congrArg (T.lift (g (t n))) (hgproj _ le_rfl).symm).trans
          (T.lift_self hleftbase)
      let f : I → Z := fun s ↦ if s ≤ t n then g s else ℓ s
      have hleft (s : I) (hs : s ∈ Iic (t n)) : f s = g s := if_pos hs
      have hright (s : I) (hs : s ∈ S) : f s = ℓ s := by
        change (if s ≤ t n then g s else ℓ s) = _
        split_ifs with h
        · have he : s = t n := le_antisymm h hs.1
          subst s
          exact hseam.symm
        · rfl
      have hcont : ContinuousOn f (Iic (t n) ∪ S) :=
        (hgcont.congr hleft).union_of_isClosed (hℓcont.congr hright) isClosed_Iic isClosed_Icc
      have hsub : Iic (t (n+1)) ⊆ Iic (t n) ∪ S := by
        intro s hs
        by_cases h : s ≤ t n
        · exact Or.inl h
        · exact Or.inr ⟨le_of_not_ge h,hs⟩
      refine ⟨f,hcont.mono hsub,(hleft 0 (show (0 : I) ≤ t n from bot_le)).trans hgzero,?_⟩
      intro s hs
      by_cases h : s ≤ t n
      · rw [hleft s h]
        exact hgproj s h
      · rw [hright s ⟨le_of_not_ge h,hs⟩]
        exact hℓproj s ⟨le_of_not_ge h,hs⟩
  obtain ⟨g,hgcont,hg0,hgproj⟩ := prefixLift N
  have hNt : t N = 1 := hN N le_rfl
  have hdom : Iic (t N) = univ := by
    rw [hNt]
    exact eq_univ_of_forall fun s ↦ show s ≤ (1 : I) from le_top
  rw [hdom,continuousOn_univ] at hgcont
  refine ⟨⟨g,hgcont⟩,hg0,fun s ↦ hgproj s ?_⟩
  rw [hNt]
  exact le_top

end FiniteClock

section Actual

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]
  {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
  (covers : ∀ b, ∃ i, b ∈ opens i)

include opens charts covers in
/-- Every given continuous base path lifts at exactly the same parameter values
starting at any prescribed point of the actual diagonal Borel quotient. -/
theorem actualBorelProjection_lift_given_path
    (γ : C(I,OrbitSpace G P)) (q : BorelSpace G P E)
    (hq : borelProjection G P E q = γ 0) :
    ∃ L : C(I,BorelSpace G P E), L 0 = q ∧
      ∀ s, borelProjection G P E (L s) = γ s := by
  let J := actualBorelTotalHomeo G P E
  let x := J.symm q
  have hp : x.proj = γ 0 := by
    calc
      x.proj = borelProjection G P E (J x) := (actualBorelTotalHomeo_over_base G P E x).symm
      _ = borelProjection G P E q := congrArg (borelProjection G P E) (J.apply_symm_apply q)
      _ = γ 0 := hq
  obtain ⟨g,hg0,hg⟩ := exists_genuineTrivialization_pathLift
    (fun i ↦ actualBorelFiberTrivialization G P E (charts i))
    γ (fun s ↦ covers (γ s)) x hp
  refine ⟨(⟨J,J.continuous⟩ : C(ActualBorelTotal G P E,BorelSpace G P E)).comp g,?_,?_⟩
  · change J (g 0) = q
    rw [hg0]
    exact J.apply_symm_apply q
  · intro s
    exact (actualBorelTotalHomeo_over_base G P E (g s)).trans (hg s)

include opens charts covers in
/-- Restriction to a literal pair stays in the exact inverse image, including at the endpoints. -/
theorem actualBorelProjection_lift_given_path_in
    {A : Set (OrbitSpace G P)} (γ : C(I,OrbitSpace G P)) (hA : ∀ s, γ s ∈ A)
    (q : BorelSpace G P E) (hq : borelProjection G P E q = γ 0) :
    ∃ L : C(I,borelProjection G P E ⁻¹' A), (L 0).val = q ∧
      ∀ s, borelProjection G P E (L s).val = γ s := by
  obtain ⟨L,h0,hproj⟩ := actualBorelProjection_lift_given_path G P E opens charts covers γ q hq
  have hLA (s : I) : L s ∈ borelProjection G P E ⁻¹' A := by
    change borelProjection G P E (L s) ∈ A
    rw [hproj]
    exact hA s
  exact ⟨⟨fun s ↦ ⟨L s,hLA s⟩,L.continuous.subtype_mk hLA⟩,h0,hproj⟩

end Actual

#print axioms exists_genuineTrivialization_pathLift
#print axioms actualBorelProjection_lift_given_path
#print axioms actualBorelProjection_lift_given_path_in
end CannasHarness.Smooth.HW23ActualBorelGivenPathLift
