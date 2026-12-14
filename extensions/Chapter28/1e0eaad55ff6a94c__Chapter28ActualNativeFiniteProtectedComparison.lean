import CannasHarness.Chapter28ActualNativeProtectedSeams

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeFiniteProtectedComparison
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition
open CannasHarness.Chapter28ActualNativeProtectedSeams

variable {G V E F M P:Type} [TopologicalSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph I₀ I₁ M P ∞
variable {a:G→M→M} {b:G→P→P} {μ:M→V} {ν:P→V}
  {Ω:Form E M 2} {Λ:Form F P 2}
local notation "Atlas" => ActualNativeComparisonAtlas (E:=E) (F:=F) (M:=M) (P:=P) ℕ a b μ ν Ω Λ

/-- A finite history of genuine partial diffeomorphisms. Each
stage is saturated over precisely the old-window prefix, and
later stages do not change any of the earlier source values. -/
structure ActualNativeFiniteComparisonChain (A:Atlas) (patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)) (n:ℕ) where
  arrow : ℕ→T
  checked : ∀k≤n,ActualNativeSaturatedComparison a b μ ν Ω Λ
    (actualNativeComparisonPrefix A.windows k) (arrow k)
  agrees_previous : ∀k<n,EqOn (arrow (k+1)) (arrow k) (arrow k).source
  new_piece : ∀k<n,EqOn (arrow (k+1))
    ((actualNativeAttachmentGauge A patches (k+1)).gauge.symm∘A.arrows (k+1))
    (A.arrows (k+1)).source
  protected_matches : ∀k≤n,ActualNativeProtectedOn A patches k (arrow k)

/-- The finite construction consumes only actual checked local
seams and explicit isolation of simultaneously used supports. It
does not ask for a global comparison or a global coboundary. -/
theorem exists_actualNativeFiniteComparisonChain (A:Atlas) (patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)) (n:ℕ) :
    (∀k<n,ActualNativeSeamDisjoint A patches (k+1)) →
    (∀k<n,ActualNativeSeamCovers A patches k) →
    Nonempty (ActualNativeFiniteComparisonChain A patches n) := by
  induction n with
  | zero =>
    intro _ _
    refine ⟨⟨fun _↦A.arrows 0,?_,?_,?_,?_⟩⟩
    · intro k hk
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact A.checked 0
    · exact fun k hk↦(Nat.not_lt_zero k hk).elim
    · exact fun k hk↦(Nat.not_lt_zero k hk).elim
    · intro k hk i hi x _
      obtain rfl := Nat.eq_zero_of_le_zero hk
      obtain rfl := Nat.eq_zero_of_le_zero hi
      rfl
  | succ n ih =>
    intro hD hC
    obtain ⟨K⟩ := ih (fun k hk↦hD k (Nat.lt_succ_of_lt hk)) (fun k hk↦hC k (Nat.lt_succ_of_lt hk))
    have hn := Nat.lt_succ_self n
    obtain ⟨e,he,hOld,hNew,hProtect⟩ := exists_actualNativeProtectedSeamStep A patches n (K.arrow n)
      (K.checked n le_rfl) (K.protected_matches n le_rfl) (hD n hn) (hC n hn)
    let f : ℕ→T := Function.update K.arrow (n+1) e
    have hs : f (n+1)=e := Function.update_self _ _ _
    have hl (k:ℕ) (hk:k≤n) : f k=K.arrow k :=
      Function.update_of_ne (show k≠n+1 by omega) _ _
    refine ⟨⟨f,?_,?_,?_,?_⟩⟩
    · intro k hk
      by_cases h:k=n+1
      · subst k
        rw [hs]
        exact he
      · have hk' : k≤n := by omega
        rw [hl k hk']
        exact K.checked k hk'
    · intro k hk
      by_cases h:k=n
      · subst k
        rw [hs,hl n le_rfl]
        exact hOld
      · have hk' : k<n := by omega
        rw [hl _ (Nat.succ_le_of_lt hk'),hl _ hk'.le]
        exact K.agrees_previous k hk'
    · intro k hk
      by_cases h:k=n
      · subst k
        rw [hs]
        exact hNew
      · have hk' : k<n := by omega
        rw [hl _ (Nat.succ_le_of_lt hk')]
        exact K.new_piece k hk'
    · intro k hk
      by_cases h:k=n+1
      · subst k
        rw [hs]
        exact hProtect
      · have hk' : k≤n := by omega
        rw [hl k hk']
        exact K.protected_matches k hk'

omit [TopologicalSpace V] in
theorem actualNativeComparisonPrefix_mono (W:ℕ→Set V) {i k:ℕ} (h:i≤k) :
    actualNativeComparisonPrefix W i⊆actualNativeComparisonPrefix W k := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact Subset.rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le h with hk|rfl
    · exact fun _ hv↦Or.inl (ih (Nat.le_of_lt_succ hk) hv)
    · exact Subset.rfl

theorem ActualNativeFiniteComparisonChain.source_monotone
    {A:Atlas} {patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)} {n:ℕ} (K:ActualNativeFiniteComparisonChain A patches n) {i k:ℕ} (hi:i≤k) (hk:k≤n) :
    (K.arrow i).source⊆(K.arrow k).source := by
  rw [(K.checked i (hi.trans hk)).source_eq,(K.checked k hk).source_eq]
  exact preimage_mono (actualNativeComparisonPrefix_mono A.windows hi)

theorem ActualNativeFiniteComparisonChain.target_monotone
    {A:Atlas} {patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)} {n:ℕ} (K:ActualNativeFiniteComparisonChain A patches n) {i k:ℕ} (hi:i≤k) (hk:k≤n) :
    (K.arrow i).target⊆(K.arrow k).target := by
  rw [(K.checked i (hi.trans hk)).target_eq,(K.checked k hk).target_eq]
  exact preimage_mono (actualNativeComparisonPrefix_mono A.windows hi)

/-- The comparison on any earlier original domain is still
literally the same forward map after any number of attachments. -/
theorem ActualNativeFiniteComparisonChain.agrees_with_earlier
    {A:Atlas} {patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)} {n:ℕ} (K:ActualNativeFiniteComparisonChain A patches n)
    {i k:ℕ} (hi:i≤k) (hk:k≤n) : EqOn (K.arrow k) (K.arrow i) (K.arrow i).source := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact fun _ _↦rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hi with hi'|rfl
    · intro x hx
      have hj := Nat.le_of_lt_succ hi'
      have hk' := (Nat.le_succ k).trans hk
      exact (K.agrees_previous k (Nat.lt_of_succ_le hk) (K.source_monotone hj hk' hx)).trans (ih hj hk' hx)
    · exact fun _ _↦rfl

/-- An actual newly attained moment outside the old prefix
witnesses strict enlargement of BOTH original domains. -/
theorem ActualNativeFiniteComparisonChain.gains_actual_point
    {A:Atlas} {patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)} {n:ℕ} (K:ActualNativeFiniteComparisonChain A patches n) {k:ℕ} (hk:k<n)
    (x:M) (hnew:μ x∈A.windows (k+1)) (hold:μ x∉actualNativeComparisonPrefix A.windows k) :
    x∈(K.arrow (k+1)).source ∧ x∉(K.arrow k).source ∧
    A.arrows (k+1) x∈(K.arrow (k+1)).target ∧ A.arrows (k+1) x∉(K.arrow k).target := by
  have h₀ := K.checked k hk.le
  have h₁ := K.checked (k+1) (Nat.succ_le_of_lt hk)
  have hn : μ x∈actualNativeComparisonPrefix A.windows (k+1) := Or.inr hnew
  have hv := (A.checked (k+1)).physical_moment x (((A.checked (k+1)).source_iff x).mpr hnew)
  refine ⟨(h₁.source_iff x).mpr hn,fun h↦hold ((h₀.source_iff x).mp h),
    (h₁.target_iff _).mpr (hv.symm ▸ hn),?_⟩
  intro h
  exact hold (hv ▸ (h₀.target_iff _).mp h)

#print axioms exists_actualNativeFiniteComparisonChain
#print axioms ActualNativeFiniteComparisonChain.agrees_with_earlier
#print axioms ActualNativeFiniteComparisonChain.gains_actual_point
end CannasHarness.Chapter28ActualNativeFiniteProtectedComparison
