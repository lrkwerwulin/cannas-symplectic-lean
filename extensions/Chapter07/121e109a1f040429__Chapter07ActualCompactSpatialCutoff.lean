import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.NhdsSet

/-! Actual compact support in the spatial variable of a relative-time
family, without disturbing a neighborhood of the original compact set.
This is the first analytic step towards the genuine all-time extension,
not an asserted extension in the time variable. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Chapter07ActualCompactSpatialCutoff
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In an actual open neighborhood of any compact set, choose one
globally smooth compactly supported cutoff with a genuine open
plateau containing the entire compact set. -/
theorem exists_actual_model_compact_cutoff [FiniteDimensional ℝ E]
    {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K⊆W) :
    ∃ (U : Set E) (χ : E→ℝ),IsOpen U ∧ K⊆U ∧ ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ tsupport χ⊆W ∧ ∀ x∈U,χ x=1 := by
  obtain ⟨V₀,hV₀,hKV₀,hV₀W⟩ := hK.exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hKW)
  obtain ⟨V₁,hV₁,hKV₁,hVc₁⟩ := exists_isOpen_superset_and_isCompact_closure hK
  let V := V₀∩V₁
  have hV : IsOpen V := hV₀.inter hV₁
  have hKV : K⊆V := subset_inter hKV₀ hKV₁
  have hVcW : closure V⊆W := (closure_mono inter_subset_left).trans hV₀W
  have hVc : IsCompact (closure V) := hVc₁.of_isClosed_subset isClosed_closure
    (closure_mono inter_subset_right)
  obtain ⟨U,hU,hKU,hUV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  obtain ⟨χ,hχ,_,hSup,hOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞)) (𝓘(ℝ,E)) hV isClosed_closure hUV
  have hts : tsupport χ=closure V := by rw [tsupport,hSup]
  have hTsW : tsupport χ⊆W := by rw [hts]; exact hVcW
  refine ⟨U,χ,hU,hKU,hχ.contDiff,?_,hTsW,?_⟩
  · change IsCompact (tsupport χ)
    rw [hts]
    exact hVc
  · intro x hx
    exact (hOne x).mp (subset_closure hx)

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Cut off any relative-time model family spatially. The original
values off W may be entirely arbitrary, but multiplication agrees
with the true zero family on an open spatial neighborhood of them. -/
theorem cutoff_smoothOn_all_space {s : Set ℝ} {W : Set E} (hW : IsOpen W)
    {B : ℝ×E→V} (hB : ContDiffOn ℝ ∞ B (s×ˢW)) {χ : E→ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hSup : tsupport χ⊆W) :
    ContDiffOn ℝ ∞ (fun z : ℝ×E=>χ z.2 • B z) (s×ˢuniv) := by
  let H : ℝ×E→V := fun z=>χ z.2 • B z
  have hOn : ContDiffOn ℝ ∞ H (s×ˢW) :=
    ((hχ.comp contDiff_snd).contDiffOn).smul hB
  intro z hz
  by_cases hw : z.2∈W
  · apply (hOn z ⟨hz.1,hw⟩).mono_of_mem_nhdsWithin
    have hN : ((univ : Set ℝ)×ˢW)∈𝓝[s×ˢuniv] z :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_univ.prod hW).mem_nhds ⟨mem_univ _,hw⟩)
    filter_upwards [self_mem_nhdsWithin,hN] with p hp hpW
    exact ⟨hp.1,hpW.2⟩
  · have hZ : z.2∈(tsupport χ)ᶜ := fun h=>hw (hSup h)
    have hzero (p : E) (hp : p∈(tsupport χ)ᶜ) : χ p=0 :=
      notMem_support.mp (fun hh=>hp (subset_tsupport χ hh))
    have hOp : IsOpen (tsupport χ)ᶜ := (show IsClosed (tsupport χ) from isClosed_closure).isOpen_compl
    have hN : ((univ : Set ℝ)×ˢ(tsupport χ)ᶜ)∈𝓝[s×ˢuniv] z :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_univ.prod hOp).mem_nhds
        ⟨mem_univ _,hZ⟩)
    have hEq : H =ᶠ[𝓝[s×ˢuniv] z] fun _=>0 := by
      filter_upwards [hN] with p hp
      simp [H,hzero p.2 hp.2]
    have hz0 : H z=0 := by simp [H,hzero z.2 hZ]
    exact contDiff_const.contDiffWithinAt.congr_of_eventuallyEq hEq hz0

/-- Construct global-in-space actual smooth coefficients with one
fixed compact spatial support and unchanged values near the original
compact set, from the given coefficients only on the original W. -/
theorem exists_actual_relative_family_compact_spatial_support [FiniteDimensional ℝ E]
    {s : Set ℝ} {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K⊆W)
    (B : ℝ×E→V) (hB : ContDiffOn ℝ ∞ B (s×ˢW)) :
    ∃ (U C : Set E) (L : ℝ×E→V),IsOpen U ∧ K⊆U ∧ IsCompact C ∧ C⊆W ∧
      ContDiffOn ℝ ∞ L (s×ˢuniv) ∧ EqOn L B (s×ˢU) ∧
      ∀ t x,x∉C→L (t,x)=0 := by
  obtain ⟨U,χ,hU,hKU,hχ,hKχ,hWχ,hPlateau⟩ := exists_actual_model_compact_cutoff hK hW hKW
  let L : ℝ×E→V := fun z=>χ z.2 • B z
  refine ⟨U,tsupport χ,L,hU,hKU,hKχ,hWχ,cutoff_smoothOn_all_space hW hB hχ hWχ,?_,?_⟩
  · intro z hz
    change χ z.2 • B z=B z
    rw [hPlateau z.2 hz.2,one_smul]
  · intro t x hx
    have h0 : χ x=0 := notMem_support.mp (fun h=>hx (subset_tsupport χ h))
    change χ x • B (t,x)=0
    rw [h0,zero_smul]

#print axioms exists_actual_model_compact_cutoff
#print axioms cutoff_smoothOn_all_space
#print axioms exists_actual_relative_family_compact_spatial_support
end CannasHarness.Chapter07ActualCompactSpatialCutoff
