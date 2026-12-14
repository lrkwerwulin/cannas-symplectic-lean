import CannasHarness.Chapter28ActualNativeFiniteProtectedComparison
import CannasHarness.Chapter28ActualOriginalProtectedSeamAdapter
import CannasHarness.Chapter28ActualNativeOverlappingSeamConstraints
import CannasHarness.Chapter28ActualNativeConnectedSeamObstruction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace RawActualNativeThreeProtectedWindows
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition
open CannasHarness.Chapter28ActualNativeProtectedSeams
open CannasHarness.Chapter28ActualNativeFiniteProtectedComparison
open CannasHarness.Chapter28ActualOriginalProtectedSeamAdapter
open CannasHarness.Chapter28ActualNativeConnectedSeamObstruction

local notation "N" => Fin 3
local notation "D" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (D→L[ℝ]ℝ)
local instance actualStockAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance actualStockManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

variable {E F M P:Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞

/-- The third original chart attaches to TWO different earlier
protected arrows. Both seams and both strict domain enlargements
have actual source witnesses. The inputs are prior genuine physical
bump gauges, not just abstract identifications of charts. -/
theorem raw_actualThreeWindows_protected_extension
    (φ:SmoothAction D G F P) (ζ:SymplecticForm F P) (ν:P→V)
    (a:G→M→M) (μ:M→V) (Ω:Form E M 2) (A:ActualNativeComparisonAtlas ℕ a φ.action μ ν Ω ζ.form)
    (Q W:Fin 3→Set V) (f:Fin 3→V→ℝ) (C:Fin 3→G) (q:Fin 3→V)
    (H:∀r:Fin 3,ActualNativeSupportedPhysicalGauge φ ζ ν (range ν) (Q r) (W r) (f r) (C r) (q r) univ)
    (h01:EqOn (H 0).gauge (A.transition 0 1) (ν ⁻¹' (H 0).plateau))
    (h02:EqOn (H 1).gauge (A.transition 0 2) (ν ⁻¹' (H 1).plateau))
    (h12:EqOn (H 2).gauge (A.transition 1 2) (ν ⁻¹' (H 2).plateau))
    (hD:Disjoint (tsupport (H 1).cutoff) (tsupport (H 2).cutoff))
    (hFirst:∀v∈range μ∩(A.windows 0∩A.windows 1),v∈(H 0).plateau)
    (hSecond:∀v∈range μ∩((A.windows 0∪A.windows 1)∩A.windows 2),
      (v∈A.windows 0∧v∈(H 1).plateau)∨
        (v∈A.windows 1\tsupport (H 0).cutoff ∧ v∈(H 2).plateau))
    (x₁ x₂ y₀ y₁:M) (hx₁:μ x₁∈A.windows 1\A.windows 0)
    (hx₂:μ x₂∈A.windows 2\(A.windows 0∪A.windows 1))
    (hy₀:μ y₀∈A.windows 0∩A.windows 2 ∧ μ y₀∈(H 1).plateau)
    (hy₁:μ y₁∈A.windows 1\tsupport (H 0).cutoff ∧ μ y₁∈A.windows 2 ∧ μ y₁∈(H 2).plateau) :
    ∃e₀ e₁ e₂:T,
      ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (A.windows 0) e₀ ∧
      ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (A.windows 0∪A.windows 1) e₁ ∧
      ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form ((A.windows 0∪A.windows 1)∪A.windows 2) e₂ ∧
      EqOn e₂ e₀ e₀.source ∧ EqOn e₂ e₁ e₁.source ∧
      EqOn e₂ (A.arrows 0) (A.arrows 0).source ∧
      EqOn e₂ (A.arrows 1) (μ ⁻¹' (A.windows 1\tsupport (H 0).cutoff)) ∧
      EqOn e₂ (A.arrows 2) (μ ⁻¹' (A.windows 2\(tsupport (H 1).cutoff∪tsupport (H 2).cutoff))) ∧
      (x₁∈e₁.source ∧ x₁∉e₀.source ∧ A.arrows 1 x₁∈e₁.target ∧ A.arrows 1 x₁∉e₀.target) ∧
      (x₂∈e₂.source ∧ x₂∉e₁.source ∧ A.arrows 2 x₂∈e₂.target ∧ A.arrows 2 x₂∉e₁.target) ∧
      ((H 1).gauge (e₂ y₀)=A.arrows 2 y₀ ∧ (H 2).gauge (e₂ y₁)=A.arrows 2 y₁) ∧
      ¬IsConnected (range μ∩((A.windows 0∪A.windows 1)∩A.windows 2)) := by
  let B₀₁ := actualNativeMarkedSeamOfPhysicalGauge φ ζ ν A 0 1 (by omega) (H 0) h01
  let B₀₂ := actualNativeMarkedSeamOfPhysicalGauge φ ζ ν A 0 2 (by omega) (H 1) h02
  let B₁₂ := actualNativeMarkedSeamOfPhysicalGauge φ ζ ν A 1 2 (by omega) (H 2) h12
  let L (j:ℕ) : List (ActualNativeMarkedSeam A j) :=
    if h:j=1 then h.symm ▸ [B₀₁] else if h':j=2 then h'.symm ▸ [B₀₂,B₁₂] else []
  have hL₀ : L 0=[] := by simp [L]
  have hL₁ : L 1=[B₀₁] := by simp [L]
  have hL₂ : L 2=[B₀₂,B₁₂] := by simp [L]
  have hs₀ : (actualNativeAttachmentGauge A L 0).physicalSupport=∅ := by
    simp [actualNativeAttachmentGauge,hL₀,actualTargetGaugeProduct,actualTargetGaugeIdentity]
  have hs₁ : (actualNativeAttachmentGauge A L 1).physicalSupport=tsupport (H 0).cutoff := by
    rw [actualNativeAttachmentGauge,hL₁]
    exact union_empty _
  have hs₂ : (actualNativeAttachmentGauge A L 2).physicalSupport=
      tsupport (H 1).cutoff∪tsupport (H 2).cutoff := by
    rw [actualNativeAttachmentGauge,hL₂]
    change tsupport (H 1).cutoff∪(tsupport (H 2).cutoff∪∅)=_
    rw [union_empty]
  have hp₀ : actualNativeProtectedWindow A L 0=A.windows 0 := by
    rw [actualNativeProtectedWindow,hs₀,sdiff_empty]
  have hp₁ : actualNativeProtectedWindow A L 1=A.windows 1\tsupport (H 0).cutoff := by
    rw [actualNativeProtectedWindow,hs₁]
  have hp₂ : actualNativeProtectedWindow A L 2=A.windows 2\(tsupport (H 1).cutoff∪tsupport (H 2).cutoff) := by
    rw [actualNativeProtectedWindow,hs₂]
  have hIso : ∀k<2,ActualNativeSeamDisjoint A L (k+1) := by
    intro k hk
    have hh : k=0∨k=1 := by omega
    rcases hh with rfl|rfl
    · simp [ActualNativeSeamDisjoint,hL₁]
    · simpa [ActualNativeSeamDisjoint,hL₂,B₀₂,B₁₂,actualNativeMarkedSeamOfPhysicalGauge,
        actualNativeTargetSupportOfPhysicalGauge] using hD
  have hCover : ∀k<2,ActualNativeSeamCovers A L k := by
    intro k hk v hv
    have hh : k=0∨k=1 := by omega
    rcases hh with rfl|rfl
    · refine ⟨B₀₁,by simp [hL₁],hFirst v hv,?_⟩
      change v∈actualNativeProtectedWindow A L 0
      exact hp₀.symm ▸ hv.2.1
    · rcases hSecond v hv with ⟨hl,hp⟩|⟨hr,hp⟩
      · refine ⟨B₀₂,by simp [hL₂],hp,?_⟩
        change v∈actualNativeProtectedWindow A L 0
        exact hp₀.symm ▸ hl
      · refine ⟨B₁₂,by simp [hL₂],hp,?_⟩
        change v∈actualNativeProtectedWindow A L 1
        exact hp₁.symm ▸ hr
  obtain ⟨K⟩ := exists_actualNativeFiniteComparisonChain A L 2 hIso hCover
  have h₀ : EqOn (K.arrow 2) (A.arrows 0) (A.arrows 0).source := by
    have hp := K.protected_matches 2 le_rfl 0 (by omega)
    rw [hp₀,←(A.checked 0).source_eq] at hp
    exact hp
  have h₁ : EqOn (K.arrow 2) (A.arrows 1) (μ ⁻¹' (A.windows 1\tsupport (H 0).cutoff)) := by
    have hp := K.protected_matches 2 le_rfl 1 (by omega)
    rwa [hp₁] at hp
  have h₂ : EqOn (K.arrow 2) (A.arrows 2)
      (μ ⁻¹' (A.windows 2\(tsupport (H 1).cutoff∪tsupport (H 2).cutoff))) := by
    have hp := K.protected_matches 2 le_rfl 2 le_rfl
    rwa [hp₂] at hp
  have hy₀' := ((A.checked 0).source_iff y₀).mpr hy₀.1.1
  have hy₁' := ((A.checked 1).source_iff y₁).mpr hy₁.1.1
  have hv₀ : ν (A.arrows 0 y₀)∈(H 1).plateau :=
    ((A.checked 0).physical_moment y₀ hy₀').symm ▸ hy₀.2
  have hv₁ : ν (A.arrows 1 y₁)∈(H 2).plateau :=
    ((A.checked 1).physical_moment y₁ hy₁').symm ▸ hy₁.2.2
  have hR₀ : (H 1).gauge (K.arrow 2 y₀)=A.arrows 2 y₀ :=
    (congrArg ((H 1).gauge:P→P) (h₀ hy₀')).trans
      ((h02 hv₀).trans
        (A.transition_at_shared_source 0 2 y₀ hy₀' (((A.checked 2).source_iff y₀).mpr hy₀.1.2)).2)
  have hR₁ : (H 2).gauge (K.arrow 2 y₁)=A.arrows 2 y₁ :=
    (congrArg ((H 2).gauge:P→P) (h₁ hy₁.1)).trans
      ((h12 hv₁).trans
        (A.transition_at_shared_source 1 2 y₁ hy₁' (((A.checked 2).source_iff y₁).mpr hy₁.2.1)).2)
  let Z := range μ∩((A.windows 0∪A.windows 1)∩A.windows 2)
  have hZ : Z⊆B₀₂.patch.physicalSupport∪B₁₂.patch.physicalSupport := by
    intro v hv
    rcases hSecond v hv with h|h
    · exact Or.inl (B₀₂.plateau_in_support h.2)
    · exact Or.inr (B₁₂.plateau_in_support h.2)
  have hZ₀ : (Z∩B₀₂.patch.physicalSupport).Nonempty :=
    ⟨μ y₀,⟨mem_range_self y₀,Or.inl hy₀.1.1,hy₀.1.2⟩,B₀₂.plateau_in_support hy₀.2⟩
  have hZ₁ : (Z∩B₁₂.patch.physicalSupport).Nonempty :=
    ⟨μ y₁,⟨mem_range_self y₁,Or.inr hy₁.1.1,hy₁.2.1⟩,B₁₂.plateau_in_support hy₁.2.2⟩
  have hNot : ¬IsConnected Z :=
    actualNativeTwoDistinctSupports_seam_not_connected B₀₂.patch B₁₂.patch hD Z hZ hZ₀ hZ₁
  exact ⟨K.arrow 0,K.arrow 1,K.arrow 2,K.checked 0 (by omega),K.checked 1 (by omega),K.checked 2 le_rfl,
    K.agrees_with_earlier (by omega) le_rfl,K.agrees_with_earlier (by omega) le_rfl,h₀,h₁,h₂,
    K.gains_actual_point (k:=0) (by omega) x₁ hx₁.1 hx₁.2,
    K.gains_actual_point (k:=1) (by omega) x₂ hx₂.1 hx₂.2,⟨hR₀,hR₁⟩,hNot⟩

#print axioms raw_actualThreeWindows_protected_extension
end RawActualNativeThreeProtectedWindows
