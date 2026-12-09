import CannasHarness.CodexAIGCChapter29NativeHirzebruchGlobalSmooth

/-! The literal projection of any actual smooth family upstairs
is smooth into the globally installed quotient. In particular
this includes every true free reduction-disk parameterization. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology TopologicalSpace
open CannasHarness.Smooth CannasHarness.Smooth.Ch25Hopf
open CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth
local notation "CP₁" => HopfProjective 1
local notation "Iₕ" => 𝓘(ℝ,HopfAffine 1)
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "I𝔸" => 𝓘(ℝ,HirzAmbient)

section Families

variable {H E M : Type*} [TopologicalSpace H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual class of a smooth family in the exact level is a
smooth family in the installed manifold. No lift is chosen. -/
theorem hirzClass_contMDiff_of_ambient (n : ℕ) (q : M → HirzLevel n)
    (hq : ContMDiff I I𝔸 ∞ (fun u ↦ (q u).val)) :
    ContMDiff I Iₚ ∞ (hirzClass n ∘ q) := by
  let f : M → HirzQuotient n := hirzClass n ∘ q
  have hf : Continuous f := (continuous_quot_mk : Continuous (hirzClass n)).comp
    (hq.continuous.subtype_mk _)
  intro p
  obtain ⟨⟨i,j⟩,hp⟩ := hirzPivotCharts_cover n (f p)
  let e := hirzPivotChart n i j
  let U : Opens M := ⟨f ⁻¹' e.source,e.open_source.preimage hf⟩
  have hU : p ∈ U := hp
  let r : U → hirzRawOpen n i :=
    fun u ↦ ⟨q u.val,hirzPivotChart_source_base n i j _ u.property⟩
  let B : U → CP₁ × CP₁ := hirzBundleAbsoluteRead n i ∘ r
  have hB : ContMDiff I ((Iₕ).prod Iₕ) ∞ B :=
    hirzBundleAbsoluteRead_contMDiff n i r (hq.comp contMDiff_subtype_val)
  have hExact (u : U) :
      let z : hirzBundleOpen n i := ⟨f u.val,hirzPivotChart_source_base n i j _ u.property⟩
      B u = ((hirzBundleTrivialization n i z).1.val,(hirzBundleTrivialization n i z).2) := by
    change ((hirzBundleForwardRaw n i (r u)).1.val,(hirzBundleForwardRaw n i (r u)).2) =
      ((hirzBundleForward n i (hirzOpenClass n i (r u))).1.val,
        (hirzBundleForward n i (hirzOpenClass n i (r u))).2)
    rw [hirzBundleForward_class]
  have h₁ (u : U) : (B u).1 ∈ hopfAffineDomain 1 i := by
    rw [hExact u]
    exact (hirzBundleTrivialization n i ⟨f u.val,hirzPivotChart_source_base n i j _ u.property⟩).1.property
  have h₂ (u : U) : (B u).2 ∈ hopfAffineDomain 1 j := by
    rw [hExact u]
    exact hirzPivotChart_source_fiber n i j _ u.property
  have he : (fun u : U ↦ e (f u.val)) = fun u : U ↦
      (hopfAffineCoordinates 1 i (B u).1,hopfAffineCoordinates 1 j (B u).2) := by
    funext u
    rw [hExact u]
    exact hirzPivotChart_read n i j _ u.property
  have hread : ContMDiff I Iₚ ∞ (fun u : U ↦ e (f u.val)) := by
    rw [he]
    intro u
    have hC₁ := (hirzHopfAffineCoords_contMDiffOn i _ (h₁ u)).contMDiffAt
      ((hopfAffineDomain_open 1 i).mem_nhds (h₁ u))
    have hC₂ := (hirzHopfAffineCoords_contMDiffOn j _ (h₂ u)).contMDiffAt
      ((hopfAffineDomain_open 1 j).mem_nhds (h₂ u))
    exact (hC₁.comp u (contMDiff_fst.comp hB u)).prodMk_space
      (hC₂.comp u (contMDiff_snd.comp hB u))
  have hrf : ContMDiffAt I Iₚ ∞ (e ∘ f) p :=
    (contMDiffAt_subtype_iff (U := U) (f := e ∘ f) (x := ⟨p,hU⟩)).mp
      (hread ⟨p,hU⟩)
  have hG := ((hirzPivotClass_contMDiff n i j).contMDiffAt
    (x := (e ∘ f) p)).comp p hrf
  apply hG.congr_of_eventuallyEq
  filter_upwards [U.isOpen.mem_nhds hU] with u hu
  change f u = hirzPivotClass n i j (e (f u))
  have h := e.left_inv hu
  change (hirzPivotChart n i j).symm (e (f u)) = f u at h
  rw [hirzPivotChart_symm] at h
  exact h.symm

end Families

theorem hirzReductionDiskClass_contMDiff (n : ℕ) (c : HirzReducedChart n) :
    ContMDiff 𝓘(ℝ,c.modelSpace) Iₚ ∞ (hirzReductionDiskClass n c) :=
  hirzClass_contMDiff_of_ambient n (hirzReductionDiskLevel n c)
    (hirzReductionDiskParam_contMDiff n c)

end CannasHarness.Delzant.Ch29Hirzebruch
