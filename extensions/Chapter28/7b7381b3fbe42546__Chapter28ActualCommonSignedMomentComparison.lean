import CannasHarness.Chapter28ActualAffineMixedChartEquivariance

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Topology Function BigOperators
namespace CannasHarness.Chapter28ActualCommonSignedMomentComparison
open CannasHarness.Chapter28ActualMixedOrbitCenterSaturation

section NativeTopological
variable {Z M N : Type} [TopologicalSpace Z] [TopologicalSpace M] [TopologicalSpace N]
variable (C₀ : OpenPartialHomeomorph Z M) (C₁ : OpenPartialHomeomorph Z N)

/-- The actual comparison on the common mixed chart domain. This
identifies open neighborhoods without choosing a new inverse or
a replacement orbit-space chart. -/
def actualCommonSignedComparison : OpenPartialHomeomorph M N := C₀.symm.trans C₁

theorem actualCommonSignedComparison_source_iff (x:M) :
    x∈(actualCommonSignedComparison C₀ C₁).source ↔
      x∈C₀.target ∧ C₀.symm x∈C₁.source := by
  rw [actualCommonSignedComparison,OpenPartialHomeomorph.trans_source]
  rfl

theorem actualCommonSignedComparison_at_chart (z:Z) (hz₀:z∈C₀.source) (hz₁:z∈C₁.source) :
    C₀ z∈(actualCommonSignedComparison C₀ C₁).source ∧
      actualCommonSignedComparison C₀ C₁ (C₀ z)=C₁ z := by
  have hi := C₀.left_inv hz₀
  refine ⟨(actualCommonSignedComparison_source_iff C₀ C₁ _).mpr
    ⟨C₀.map_source hz₀,hi.symm ▸ hz₁⟩,?_⟩
  change C₁ (C₀.symm (C₀ z))=C₁ z
  rw [hi]

theorem actualCommonSignedComparison_entire_center {G : Type} (axis:G→Z) (b₀:G→M) (b₁:G→N)
    (hAxis₀:∀g,axis g∈C₀.source) (hAxis₁:∀g,axis g∈C₁.source)
    (hB₀:∀g,C₀ (axis g)=b₀ g) (hB₁:∀g,C₁ (axis g)=b₁ g) :
    ∀g,b₀ g∈(actualCommonSignedComparison C₀ C₁).source ∧
      actualCommonSignedComparison C₀ C₁ (b₀ g)=b₁ g := by
  intro g
  rw [←hB₀ g,←hB₁ g]
  exact actualCommonSignedComparison_at_chart C₀ C₁ (axis g) (hAxis₀ g) (hAxis₁ g)

/-- If both actual charts intertwine the same actual mixed action,
the genuine comparison intertwines the original two actions on
its domain. This also proves stability of that domain. -/
theorem actualCommonSignedComparison_equivariant (s:Z→Z) (a₀:M→M) (a₁:N→N)
    (hSrc₀:∀z∈C₀.source,s z∈C₀.source) (hSrc₁:∀z∈C₁.source,s z∈C₁.source)
    (hEq₀:∀z∈C₀.source,C₀ (s z)=a₀ (C₀ z)) (hEq₁:∀z∈C₁.source,C₁ (s z)=a₁ (C₁ z)) :
    ∀x∈(actualCommonSignedComparison C₀ C₁).source,
      a₀ x∈(actualCommonSignedComparison C₀ C₁).source ∧
      actualCommonSignedComparison C₀ C₁ (a₀ x)=a₁ (actualCommonSignedComparison C₀ C₁ x) := by
  intro x hx
  obtain ⟨hT,hS⟩ := (actualCommonSignedComparison_source_iff C₀ C₁ x).mp hx
  let z := C₀.symm x
  have hz : z∈C₀.source := C₀.map_target hT
  have h0 : C₀ z=x := C₀.right_inv hT
  have h1 : actualCommonSignedComparison C₀ C₁ x=C₁ z := rfl
  obtain ⟨hs,hw⟩ := actualCommonSignedComparison_at_chart C₀ C₁ (s z) (hSrc₀ z hz) (hSrc₁ z hS)
  rw [hEq₀ z hz,h0] at hs
  rw [hEq₀ z hz,h0,hEq₁ z hS,←h1] at hw
  exact ⟨hs,hw⟩

end NativeTopological

variable {G J K V M N : Type} [Fintype K]
  [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (C₀ : OpenPartialHomeomorph (SignedCell G J K) M)
  (C₁ : OpenPartialHomeomorph (SignedCell G J K) N)
variable (μ₀ : M→(V→L[ℝ]ℝ)) (μ₁ : N→(V→L[ℝ]ℝ)) (p₀:M) (p₁:N)
variable (f:J→V) (u:(K→ℤ)→V) (γ:ℝ)

/-- Exact moment equality of the actual partial comparison on
the complete source. The matching free and signed quadratic
readouts are enough to prove full covector equality, not only
equality of selected coordinate values. This is topological,
not a claim that the comparison already preserves both tensors. -/
theorem actualCommonSignedComparison_moment
    (hBase:μ₀ p₀=μ₁ p₁) (hSpan:Submodule.span ℝ (range f∪range u)=⊤)
    (hF₀:∀z∈C₀.source,∀j,μ₀ (C₀ z) (f j)-μ₀ p₀ (f j)=z.2.1 j)
    (hF₁:∀z∈C₁.source,∀j,μ₁ (C₁ z) (f j)-μ₁ p₁ (f j)=z.2.1 j)
    (hW₀:∀z∈C₀.source,∀b:K→ℤ,μ₀ (C₀ z) (u b)-μ₀ p₀ (u b)=
      -(γ*∑i:K,(b i:ℝ)*Complex.normSq (z.2.2 i)))
    (hW₁:∀z∈C₁.source,∀b:K→ℤ,μ₁ (C₁ z) (u b)-μ₁ p₁ (u b)=
      -(γ*∑i:K,(b i:ℝ)*Complex.normSq (z.2.2 i))) :
    ∀x∈(actualCommonSignedComparison C₀ C₁).source,
      μ₁ (actualCommonSignedComparison C₀ C₁ x)=μ₀ x := by
  intro x hx
  obtain ⟨hT,hS⟩ := (actualCommonSignedComparison_source_iff C₀ C₁ x).mp hx
  let z := C₀.symm x
  have hz : z∈C₀.source := C₀.map_target hT
  have hz0 : C₀ z=x := C₀.right_inv hT
  have hz1 : actualCommonSignedComparison C₀ C₁ x=C₁ z := rfl
  let δ := (μ₀ (C₀ z)-μ₀ p₀)-(μ₁ (C₁ z)-μ₁ p₁)
  have hKer : range f∪range u⊆δ.ker := by
    rintro t (⟨j,rfl⟩|⟨b,rfl⟩)
    · change (μ₀ (C₀ z) (f j)-μ₀ p₀ (f j))-(μ₁ (C₁ z) (f j)-μ₁ p₁ (f j))=0
      rw [hF₀ z hz,hF₁ z hS,sub_self]
    · change (μ₀ (C₀ z) (u b)-μ₀ p₀ (u b))-(μ₁ (C₁ z) (u b)-μ₁ p₁ (u b))=0
      rw [hW₀ z hz,hW₁ z hS,sub_self]
  have hAll : (⊤:Submodule ℝ V)≤δ.ker := by
    rw [←hSpan]
    exact Submodule.span_le.mpr hKer
  have hδ : δ=0 := by
    ext v
    exact hAll (show v∈(⊤:Submodule ℝ V) from Submodule.mem_top)
  have hM : μ₀ (C₀ z)-μ₀ p₀=μ₁ (C₁ z)-μ₁ p₁ := sub_eq_zero.mp hδ
  rw [hz0,←hz1,hBase] at hM
  exact (sub_left_inj.mp hM).symm

end CannasHarness.Chapter28ActualCommonSignedMomentComparison

