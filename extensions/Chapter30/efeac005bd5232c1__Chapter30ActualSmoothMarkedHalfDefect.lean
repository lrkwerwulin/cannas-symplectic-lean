import CannasHarness.Chapter30ActualMarkedIntrinsicHalfDefect

/-! Smoothness of the actual intrinsic nilpotent half-defect in
the real marked tangent pullback; each local representative is
proved to be the same original map. This is not an ambient
neighborhood construction. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
noncomputable section
open Set Function Bundle Topology Filter
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {W Z E M F N : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- Actual total-space coordinates of the same intrinsic operator:
no compatibility of independent local choices is an assumption. -/
theorem actual_markedHalfDefect_total_chart
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L)
    (p₀ : M) (p₁ : N) (t : ActualMarkedTangentBundle i₀)
    (ht₀ : t.proj ∈ (actualMarkedAmbientFrame i₀ p₀).baseSet)
    (ht₁ : t.proj ∈ (actualMarkedAmbientFrame i₁ p₁).baseSet) :
    ((actualMarkedAmbientFrame i₀ p₀)
      (actualMarkedLinearTotalMap i₀ i₀ (actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross) t)).2 =
      actualMarkedChartHalfDefect ω₀.form ω₁.form i₀ i₁ L p₀ p₁ t.proj
        ((actualMarkedAmbientFrame i₀ p₀) t).2 := by
  rcases t with ⟨z,v⟩
  let e := actualMarkedAmbientFrame i₀ p₀
  let H := actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross z
  let u : E := e.continuousLinearMapAt ℝ z v
  have huv : e.symmL ℝ z u = v := e.symmL_continuousLinearMapAt ht₀ v
  have hv : u = (e ⟨z,v⟩).2 := e.continuousLinearMapAt_apply_of_mem (R:=ℝ) ht₀ _
  calc
    _ = (show E→L[ℝ]E from e.continuousLinearMapAt ℝ z) (H v) :=
      (e.continuousLinearMapAt_apply_of_mem (R:=ℝ) ht₀ _).symm
    _ = actualMarkedChartHalfDefect ω₀.form ω₁.form i₀ i₁ L p₀ p₁ z u := by
      symm
      rw [actual_markedChartHalfDefect_eq_intrinsic i₀ i₁ ω₀ ω₁ L hCross p₀ p₁ z ht₀ ht₁ u]
      rw [huv]
      rfl
    _ = _ := by rw [hv]

variable [IsManifold 𝓘(ℝ,W) ∞ Z]

/-- The intrinsic half-defect is genuinely jointly smooth on
the whole true marked source tangent total space. At every base
point both original ambient charts are chosen and the proven
identification is used on their full common open window. -/
theorem actual_markedHalfDefect_total_contMDiff
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L)
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L)) :
    ContMDiff ((IZ).prod IM) ((IZ).prod IM) ∞
      (actualMarkedLinearTotalMap i₀ i₀ (actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross)) := by
  intro t
  let z := t.proj
  let p₀ := i₀ z
  let p₁ := i₁ z
  let e₀ := actualMarkedAmbientFrame i₀ p₀
  let e₁ := actualMarkedAmbientFrame i₁ p₁
  letI : MemTrivializationAtlas e₀ := actual_markedAmbientFrame_memAtlas i₀ p₀
  let H := actualMarkedLinearTotalMap i₀ i₀ (actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross)
  let Pr : ActualMarkedTangentBundle i₀ → Z := Bundle.TotalSpace.proj
  let V : Set Z := e₀.baseSet ∩ e₁.baseSet
  let U : Set (ActualMarkedTangentBundle i₀) := e₀.source ∩ Pr ⁻¹' e₁.baseSet
  have hPr : ContMDiff ((IZ).prod IM) IZ ∞ Pr :=
    Bundle.contMDiff_proj ((i₀ : Z→M) *ᵖ (TangentSpace IM))
  have hU : IsOpen U := e₀.open_source.inter (e₁.open_baseSet.preimage hPr.continuous)
  have hz₀ : z ∈ e₀.baseSet := (actual_markedAmbientFrame_mem_iff i₀ p₀ z).2 (mem_chart_source E p₀)
  have hz₁ : z ∈ e₁.baseSet := (actual_markedAmbientFrame_mem_iff i₁ p₁ z).2 (mem_chart_source F p₁)
  have ht : t ∈ U := ⟨e₀.mem_source.mpr hz₀,hz₁⟩
  have hout : H t ∈ e₀.source := e₀.mem_source.mpr hz₀
  have hvec : ContMDiffOn ((IZ).prod IM) IM ∞ (fun x ↦ (e₀ x).2) U :=
    (contMDiff_snd : ContMDiff ((IZ).prod IM) IM ∞ (Prod.snd : Z×E→E)).comp_contMDiffOn
      (e₀.contMDiffOn.mono inter_subset_left)
  have hbase : MapsTo Pr U V := fun _ hx ↦ ⟨e₀.mem_source.mp hx.1,hx.2⟩
  have hOp : ContMDiffOn ((IZ).prod IM) 𝓘(ℝ,E→L[ℝ]E) ∞
      (fun x ↦ actualMarkedChartHalfDefect ω₀.form ω₁.form i₀ i₁ L p₀ p₁ (Pr x)) U :=
    (actual_markedChartHalfDefect_contMDiffOn ω₀.form ω₁.form ω₀.isSymplectic.1 ω₁.isSymplectic.1
      ω₀.isSymplectic.2.2 i₀ i₁ L p₀ p₁ hL).comp hPr.contMDiffOn hbase
  have hCoord : ContMDiffOn ((IZ).prod IM) IM ∞ (fun x ↦ (e₀ (H x)).2) U :=
    (hOp.clm_apply hvec).congr (fun x hx ↦ actual_markedHalfDefect_total_chart i₀ i₁ ω₀ ω₁ L hCross
      p₀ p₁ x (e₀.mem_source.mp hx.1) hx.2)
  exact (e₀.contMDiffAt_iff hout).2 ⟨hPr.contMDiffAt,(hCoord t ht).contMDiffAt (hU.mem_nhds ht)⟩

section Addition
variable {W' Z' E' M' : Type*}
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [TopologicalSpace Z'] [ChartedSpace W' Z']
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M'] [ChartedSpace E' M']
  [IsManifold 𝓘(ℝ,E') ∞ M']
local notation "IZ'" => 𝓘(ℝ,W')
local notation "IM'" => 𝓘(ℝ,E')

/-- Addition of true bundle endomorphisms, read in one common
linear target trivialization and not a coordinate-only sum. -/
theorem actual_markedLinearTotalMap_add_contMDiff
    (i : C^∞⟮IZ',Z';IM',M'⟯) (A B : Z'→E'→L[ℝ]E')
    (hA : ContMDiff ((IZ').prod IM') ((IZ').prod IM') ∞ (actualMarkedLinearTotalMap i i A))
    (hB : ContMDiff ((IZ').prod IM') ((IZ').prod IM') ∞ (actualMarkedLinearTotalMap i i B)) :
    ContMDiff ((IZ').prod IM') ((IZ').prod IM') ∞ (actualMarkedLinearTotalMap i i (fun z ↦ A z + B z)) := by
  intro t
  let z := t.proj
  let e := actualMarkedAmbientFrame i (i z)
  letI : MemTrivializationAtlas e := actual_markedAmbientFrame_memAtlas i (i z)
  let F₁ := actualMarkedLinearTotalMap i i A
  let F₂ := actualMarkedLinearTotalMap i i B
  let F₃ := actualMarkedLinearTotalMap i i (fun z ↦ A z + B z)
  have hz : z ∈ e.baseSet := (actual_markedAmbientFrame_mem_iff i (i z) z).2 (mem_chart_source E' (i z))
  have h₁ : F₁ t ∈ e.source := e.mem_source.mpr hz
  have h₂ : F₂ t ∈ e.source := e.mem_source.mpr hz
  have h₃ : F₃ t ∈ e.source := e.mem_source.mpr hz
  have hproj : ContMDiff ((IZ').prod IM') IZ' ∞ (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i→Z') :=
    Bundle.contMDiff_proj ((i : Z'→M') *ᵖ (TangentSpace IM'))
  have hSum := ((e.contMDiffAt_iff h₁).1 (hA t)).2.add ((e.contMDiffAt_iff h₂).1 (hB t)).2
  refine (e.contMDiffAt_iff h₃).2 ⟨hproj.contMDiffAt,hSum.congr_of_eventuallyEq ?_⟩
  have hN : (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i→Z') ⁻¹' e.baseSet ∈ 𝓝 t :=
    (e.open_baseSet.preimage hproj.continuous).mem_nhds hz
  filter_upwards [hN] with x hx
  rcases x with ⟨y,v⟩
  have hy : y ∈ e.baseSet := hx
  have hEval (w : E') : (e ⟨y,w⟩).2 = e.continuousLinearMapAt ℝ y w :=
    (e.continuousLinearMapAt_apply_of_mem (R:=ℝ) hy w).symm
  change (e ⟨y,A y v + B y v⟩).2 = (e ⟨y,A y v⟩).2 + (e ⟨y,B y v⟩).2
  simp only [hEval,map_add]

end Addition

/-- The genuine corrected first-jet family (L(1+S)). -/
def actualMarkedCorrectedLinear
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L) (z : Z) : E→L[ℝ]F :=
  (L z).comp (ContinuousLinearMap.id ℝ E + actualMarkedHalfDefect i₀ i₁ ω₀ ω₁ L hCross z)

theorem actual_markedCorrectedLinear_total_contMDiff
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (L : Z→E→L[ℝ]F) (hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L)
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L)) :
    ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞
      (actualMarkedLinearTotalMap i₀ i₁ (actualMarkedCorrectedLinear i₀ i₁ ω₀ ω₁ L hCross)) := by
  have hI : ContMDiff ((IZ).prod IM) ((IZ).prod IM) ∞
      (actualMarkedLinearTotalMap i₀ i₀ (fun _ ↦ ContinuousLinearMap.id ℝ E)) := contMDiff_id
  exact hL.comp (actual_markedLinearTotalMap_add_contMDiff i₀ _ _ hI
      (actual_markedHalfDefect_total_contMDiff i₀ i₁ ω₀ ω₁ L hCross hL))

#print axioms actual_markedHalfDefect_total_chart
#print axioms actual_markedHalfDefect_total_contMDiff
#print axioms actual_markedLinearTotalMap_add_contMDiff
#print axioms actual_markedCorrectedLinear_total_contMDiff
end CannasHarness.Smooth.Ch30ActualMarkedBundles
