import CannasHarness.HeightBoxGluing
import CannasHarness.CodexAIGCChapter27QuotientCenteredHeightChart
import CannasHarness.CodexAIGCChapter27HeightChartInjectivity

set_option autoImplicit false
noncomputable section
open Set
open scoped Topology
namespace CannasHarness.Topology.Ch27BoxGlobalConnectivity
open Ch27HeightBoxGluing
open CannasHarness.Chapter27LocalHeightSigns CannasHarness.Chapter27SignedHeightInterval
open CannasHarness.Chapter27PersistentLevelOverlaps CannasHarness.Chapter27CompactLevelBand
open CannasHarness.Chapter27LevelComponentQuotient CannasHarness.Chapter27QuotientCenteredHeightChart

variable {Y : Type*} [TopologicalSpace Y]

/-- Compactness and preconnected local slices suffice for a finite set of
component representatives, without assuming the compact set is preconnected. -/
private theorem compact_finite_component_representatives {C : Set Y} (hc : IsCompact C)
    (hlocal : ∀ x ∈ C, ∃ U, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ C)) :
    ∃ s : Finset C, ∀ x ∈ C,
      ∃ p ∈ s, connectedComponentIn C x = connectedComponentIn C p.val := by
  classical
  have hlocal' (x : C) : ∃ U, IsOpen U ∧ x.val ∈ U ∧ IsPreconnected (U ∩ C) :=
    hlocal x.val x.property
  choose U ho hmem hpre using hlocal'
  have hcover : C ⊆ ⋃ p : C, U p := fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho hcover
  refine ⟨s,fun x hx ↦ ?_⟩
  obtain ⟨p,hps,hxp⟩ := mem_iUnion₂.mp (hs hx)
  have hin : x ∈ connectedComponentIn C p.val :=
    (hpre p).subset_connectedComponentIn ⟨hmem p,p.property⟩ inter_subset_right ⟨hxp,hx⟩
  exact ⟨p,hps,(connectedComponentIn_eq hin).symm⟩

private theorem compact_finite_component_sets {C : Set Y} (hc : IsCompact C)
    (hlocal : ∀ x ∈ C, ∃ U, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ C)) :
    (Set.range (fun p : C ↦ connectedComponentIn C p.val)).Finite := by
  obtain ⟨s,hs⟩ := compact_finite_component_representatives hc hlocal
  refine ((s.finite_toSet).image (fun p : C ↦ connectedComponentIn C p.val)).subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨p,hps,he⟩ := hs x.val x.property
  exact ⟨p,hps,he.symm⟩

private theorem compact_componentIn {C : Set Y} (hc : IsCompact C) {p : Y} (hp : p ∈ C) :
    IsCompact (connectedComponentIn C p) := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  rw [connectedComponentIn_eq_image hp]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

variable {M : Type*} [TopologicalSpace M]

theorem finiteLevelComponents (H : M → ℝ) (hbox : HeightBoxProvider H)
    (c : ℝ) (hc : IsCompact (H ⁻¹' {c})) :
    (Set.range (fun p : H ⁻¹' {c} ↦ connectedComponentIn (H ⁻¹' {c}) p.val)).Finite ∧
      ∀ p ∈ H ⁻¹' {c}, IsCompact (connectedComponentIn (H ⁻¹' {c}) p) := by
  refine ⟨compact_finite_component_sets hc ?_,fun q hq ↦ compact_componentIn hc hq⟩
  intro p hp
  obtain ⟨_,_,hh⟩ := hbox p
  obtain ⟨U,_r,_hr,hU,hpU,_,_,_,_,hslice,_⟩ := hh univ isOpen_univ (mem_univ _)
  exact ⟨U,hU,hpU,IsPathConnected.isConnected (hslice c ⟨p,hpU,hp⟩) |>.isPreconnected⟩

theorem singleComponentSlices [T2Space M] (H : M → ℝ) (hbox : HeightBoxProvider H) (hH : Continuous H)
    (p : M) (r : ℝ) (hr : 0 < r) (hS : IsCompact (H ⁻¹' Icc (H p-r) (H p+r))) :
    ∃ (W : Set M) (d : ℝ), IsOpen W ∧ 0 < d ∧ d ≤ r ∧
      W ⊆ H ⁻¹' Ioo (H p-d) (H p+d) ∧
      levelCut H W (H p) = connectedComponentIn (H ⁻¹' {H p}) p ∧
      ∀ t : ℝ, ∀ q ∈ levelCut H W t,
        levelCut H W t = connectedComponentIn (H ⁻¹' {t}) q := by
  let c := H p
  let F := H ⁻¹' {c}
  let C := connectedComponentIn F p
  have hF : IsCompact F := hS.of_isClosed_subset (isClosed_singleton.preimage hH) (by
    intro z hz
    have hh : H z = c := hz
    change H p-r ≤ H z ∧ H z ≤ H p+r
    rw [hh]
    exact ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩)
  have hpF : p ∈ F := rfl
  obtain ⟨hFin,hEach⟩ := finiteLevelComponents H hbox c hF
  have hFr : IsCompact (F \ C) := compact_diff_component_of_finite hpF hFin hEach
  have hCd : Disjoint C (F \ C) := Set.disjoint_left.mpr (fun _ hx hy ↦ hy.2 hx)
  obtain ⟨U,V,hoU,hoV,hCU,hFV,hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hEach p hpF) hFr hCd
  obtain ⟨O,d₁,hoO,hCO,hOU,hd₁,hOpre⟩ :=
    HeightBoxProvider.glueCompactLevel H hbox c C U p
      (mem_connectedComponentIn hpF) (connectedComponentIn_subset _ _)
      (hEach p hpF) isPreconnected_connectedComponentIn hoU hCU
  have hFcover : F ⊆ O ∪ V := by
    intro z hz
    by_cases h : z ∈ C
    · exact Or.inl (hCO h)
    · exact Or.inr (hFV ⟨hz,h⟩)
  obtain ⟨e,he,her,heCover⟩ := compactSlab_shrink_into_open H hH c r hr hS
    (O ∪ V) (hoO.union hoV) hFcover
  let d := min d₁ e
  have hd : 0 < d := lt_min hd₁ he
  let J := H ⁻¹' Ioo (c-d) (c+d)
  let W := O ∩ J
  have hJ_e : J ⊆ H ⁻¹' Ioo (c-e) (c+e) := by
    rintro z ⟨hz₁,hz₂⟩
    exact ⟨by linarith [min_le_right d₁ e],by linarith [min_le_right d₁ e]⟩
  have hW_U : W ⊆ U := inter_subset_left.trans hOU
  have hWC : levelCut H W c = C := by
    apply subset_antisymm
    · rintro z ⟨hz,hzF⟩
      by_contra hzC
      exact Set.disjoint_left.mp hUV (hW_U hz) (hFV ⟨hzF,hzC⟩)
    · intro z hz
      have hzF : z ∈ F := connectedComponentIn_subset _ _ hz
      have hzc : H z = c := hzF
      have hzJ : z ∈ J := by
        change c-d < H z ∧ H z < c+d
        rw [hzc]
        exact ⟨by linarith,by linarith⟩
      exact ⟨⟨hCO hz,hzJ⟩,hzF⟩
  refine ⟨W,d,hoO.inter (isOpen_Ioo.preimage hH),hd,
    (min_le_right d₁ e).trans her,inter_subset_right,hWC,?_⟩
  intro t q hq
  have hqt : H q = t := hq.2
  have htJ : t ∈ Ioo (c-d) (c+d) := hqt ▸ hq.1.2
  have hAbs : |t-c| < d₁ := by
    rw [abs_lt]
    exact ⟨by linarith [min_le_left d₁ e,htJ.1],by linarith [min_le_left d₁ e,htJ.2]⟩
  let Cq := connectedComponentIn (H ⁻¹' {t}) q
  have hCqJ : Cq ⊆ J := by
    intro z hz
    have hzF : z ∈ H ⁻¹' {t} := connectedComponentIn_subset (H ⁻¹' {t}) q hz
    have hzt : H z = t := hzF
    change H z ∈ Ioo (c-d) (c+d)
    rwa [hzt]
  have hCqO : Cq ⊆ O :=
    IsPreconnected.subset_left_of_subset_union hoO hoV
      (hUV.mono_left hOU) ((hCqJ.trans hJ_e).trans heCover)
      ⟨q,mem_connectedComponentIn hq.2,hq.1.1⟩ isPreconnected_connectedComponentIn
  have hCqW : Cq ⊆ W := fun z hz ↦ ⟨hCqO hz,hCqJ hz⟩
  have hEq : levelCut H W t = levelCut H O t := by
    apply subset_antisymm
    · rintro z ⟨hz,hzt⟩
      exact ⟨hz.1,hzt⟩
    · rintro z hz
      have hzt : H z = t := hz.2
      refine ⟨⟨hz.1,?_⟩,hz.2⟩
      change H z ∈ Ioo (c-d) (c+d)
      rwa [hzt]
  apply subset_antisymm
  · exact ((hEq.symm ▸ hOpre t hAbs) : IsPreconnected (levelCut H W t)).subset_connectedComponentIn hq inter_subset_right
  · exact fun z hz ↦ ⟨hCqW hz,connectedComponentIn_subset _ _ hz⟩

/-- On a compact preconnected Hausdorff space, the signed height boxes
with intrinsic side consistency imply connected nonempty fibers. -/
theorem connected_nonempty_fiber [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (H : M → ℝ) (hH : Continuous H) (hbox : HeightBoxProvider H) :
    ∀ c ∈ Set.range H, IsConnected (H ⁻¹' {c}) := by
  classical
  have hSlab (c : ℝ) : IsCompact (H ⁻¹' Icc (c-1) (c+1)) :=
    (isClosed_Icc.preimage hH).isCompact
  have hF (c : ℝ) : IsCompact (H ⁻¹' {c}) :=
    (isClosed_singleton.preimage hH).isCompact
  have hFin (c : ℝ) := finiteLevelComponents H hbox c (hF c)
  letI : T2Space (ComponentQuotient H) :=
    t2_componentQuotient_of_compact_slabs H hH hSlab (fun c ↦ (hFin c).1) (fun c ↦ (hFin c).2)
  letI : PreconnectedSpace (ComponentQuotient H) := preconnectedSpace_iff_univ.mpr (by
    rw [← Set.image_univ_of_surjective (project_surjective H)]
    exact isPreconnected_univ.image (project H) (continuous_project H).continuousOn)
  have hChart (p : M) :
      ∃ (A : Set (ComponentQuotient H)) (J : Set ℝ),
        IsOpen A ∧ project H p ∈ A ∧ J.OrdConnected ∧
          ∃ e : A ≃ₜ J, ∀ q : A, (e q : ℝ) = descendedHeight H q.val := by
    let c := H p
    let F := H ⁻¹' {c}
    let C := connectedComponentIn F p
    have hpC : p ∈ C := componentRel_refl H p
    have hCsub : C ⊆ F := connectedComponentIn_subset _ _
    obtain ⟨W,d,hoW,_,_,_,hWC,hSingle⟩ :=
      singleComponentSlices H hbox hH p
        1 (by norm_num) (hSlab c)
    have hpW : p ∈ W := by
      have h := hpC
      change p ∈ connectedComponentIn (H ⁻¹' {H p}) p at h
      rw [← hWC] at h
      exact h.1
    have hSat : ∀ q ∈ W, ∀ z, componentRel H q z → z ∈ W := by
      intro q hq z hz
      have hq' : q ∈ W ∩ H ⁻¹' {H q} := ⟨hq,rfl⟩
      have hz' := hz
      change z ∈ connectedComponentIn (H ⁻¹' {H q}) q at hz'
      rw [← hSingle (H q) q hq'] at hz'
      exact hz'.1
    have hWq : IsOpen (project H '' W) := isOpen_project_image hoW hSat
    have hInj : Set.InjOn (descendedHeight H) (project H '' W) := by
      rintro _ ⟨q,hq,rfl⟩ _ ⟨z,hz,rfl⟩ he
      have hv : H q = H z := he
      apply project_eq_iff.mpr
      change z ∈ connectedComponentIn (H ⁻¹' {H q}) q
      rw [← hSingle (H q) q ⟨hq,rfl⟩]
      exact ⟨hz,hv.symm⟩
    obtain ⟨pos,neg,hpbox⟩ := hbox p
    obtain ⟨U,r,hr,hoU,hpU,hUW,_,hImg,hsec,_,hFlag⟩ := hpbox W hoW hpW
    obtain ⟨σ,hσ,hσ0,hval⟩ := hsec
    have hFlags := hFlag p hpU rfl
    have hGood (q : C) :
        ∃ B : Set M, IsOpen B ∧ q.val ∈ B ∧
          ∀ z ∈ B, (c < H z → pos) ∧ (H z < c → neg) := by
      have hqc : H q.val = c := hCsub q.property
      have hh := HeightBoxProvider.constantOnLevel H hbox c C hCsub isPreconnected_connectedComponentIn p hpC q.val q.property
      obtain ⟨pos',neg', hqbox⟩ := hbox q.val
      obtain ⟨B,s,_hs,hoB,hqB,_,_,hIB,_,_,hqFlag⟩ :=
        hqbox univ isOpen_univ (mem_univ _)
      have hF' := hqFlag q.val hqB rfl
      refine ⟨B,hoB,hqB,?_⟩
      intro z hz
      have ht : H z ∈ H '' B := ⟨z,hz,rfl⟩
      rw [hIB] at ht
      obtain ⟨a,ha,he⟩ := ht
      have ha' : (if neg' then -(s^2) < a else 0 ≤ a) ∧
          (if pos' then a < s^2 else a ≤ 0) := ha
      have he' : c+a = H z := (congrArg (fun t : ℝ ↦ t+a) hqc).symm.trans he
      constructor
      · intro h
        have hk : pos' := by
          by_contra hnot
          have hle : a ≤ 0 := by simpa only [if_neg hnot] using ha'.2
          linarith
        exact hFlags.1.mp (hh.1.mp (hF'.1.mpr hk))
      · intro h
        have hk : neg' := by
          by_contra hnot
          have hle : 0 ≤ a := by simpa only [if_neg hnot] using ha'.1
          linarith
        exact hFlags.2.mp (hh.2.mp (hF'.2.mpr hk))
    choose B hoB hxB hB using hGood
    let O := ⋃ q : C, B q
    have hO : IsOpen O := isOpen_iUnion hoB
    have hCO : C ⊆ O := fun q hq ↦ mem_iUnion.mpr ⟨⟨q,hq⟩,hxB ⟨q,hq⟩⟩
    have hSide (z : M) (hz : z ∈ O) : (c < H z → pos) ∧ (H z < c → neg) := by
      obtain ⟨q,hq⟩ := mem_iUnion.mp hz
      exact hB q z hq
    exact open_heightChart_of_centered_box H hH p W U O r pos neg hr hWq hUW hpU hInj
      hO hCO hSide hImg σ hσ hσ0 hval
  have hInject : Function.Injective (descendedHeight H) := by
    apply CannasHarness.Chapter27.injective_of_open_heightCharts
    intro a
    obtain ⟨p,rfl⟩ := project_surjective H a
    exact hChart p
  rintro c ⟨p,hp⟩
  change H p = c at hp
  have hpF : p ∈ H ⁻¹' {c} := hp
  have hEq : connectedComponentIn (H ⁻¹' {c}) p = H ⁻¹' {c} := by
    apply subset_antisymm (connectedComponentIn_subset _ _)
    intro q hq
    have hqc : H q = c := hq
    have eq : project H p = project H q := hInject (hp.trans hqc.symm)
    have hh := project_eq_iff.mp eq
    change q ∈ connectedComponentIn (H ⁻¹' {H p}) p at hh
    rwa [hp] at hh
  rw [← hEq]
  exact isConnected_connectedComponentIn_iff.mpr hpF

end CannasHarness.Topology.Ch27BoxGlobalConnectivity
