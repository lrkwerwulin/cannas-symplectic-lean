import CannasHarness.CodexAIGCChapter27LevelComponentQuotient
import CannasHarness.CodexAIGCChapter27SignedHeightInterval

open Set Filter
open scoped Topology

namespace CannasHarness.Chapter27QuotientCenteredHeightChart

open Chapter27LevelComponentQuotient Chapter27SignedHeightInterval
variable {M : Type*} [TopologicalSpace M]

private theorem translated_signed_OrdConnected (c r : ℝ) (pos neg : Prop) :
    ((fun t : ℝ ↦ c+t) '' signedHeightInterval pos neg r).OrdConnected := by
  classical
  have heq : (fun t : ℝ ↦ c+t) '' signedHeightInterval pos neg r =
      (fun t : ℝ ↦ t-c) ⁻¹' signedHeightInterval pos neg r := by
    ext t
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa only [mem_preimage,add_sub_cancel_left] using ha
    · intro ht
      exact ⟨t-c,ht,by ring⟩
  rw [heq]
  apply OrdConnected.preimage_mono _ (fun _ _ h ↦ sub_le_sub_right h _)
  by_cases hp : pos <;> by_cases hn : neg
  · simpa only [signedHeightInterval,hp,hn,if_true,Set.Ioo] using
      (inferInstance : (Ioo (-(r^2)) (r^2)).OrdConnected)
  · simpa only [signedHeightInterval,hp,hn,if_true,if_false,Set.Ico] using
      (inferInstance : (Ico 0 (r^2)).OrdConnected)
  · simpa only [signedHeightInterval,hp,hn,if_true,if_false,Set.Ioc] using
      (inferInstance : (Ioc (-(r^2)) 0).OrdConnected)
  · simpa only [signedHeightInterval,hp,hn,if_false,Set.Icc] using
      (inferInstance : (Icc (0:ℝ) 0).OrdConnected)

/-- A centered section in one genuine box gives the inverse height chart
on the quotient. The compactness argument rules out extra heights from
other representatives of the central component. -/
theorem open_heightChart_of_centered_box [CompactSpace M]
    (H : M → ℝ) [T2Space (ComponentQuotient H)] (hH : Continuous H)
    (p : M) (W U O : Set M) (r : ℝ) (pos neg : Prop) (hr : 0 < r)
    (hW : IsOpen (project H '' W)) (hUW : U ⊆ W) (hp : p ∈ U)
    (hinj : Set.InjOn (descendedHeight H) (project H '' W))
    (hO : IsOpen O) (hCO : connectedComponentIn (H ⁻¹' {H p}) p ⊆ O)
    (hSide : ∀ q ∈ O, (H p < H q → pos) ∧ (H q < H p → neg))
    (hImage : H '' U = (fun t : ℝ ↦ H p+t) '' signedHeightInterval pos neg r)
    (σ : ℝ → M) (hc : ContinuousOn σ (H '' U)) (hσp : σ (H p) = p)
    (hval : ∀ t ∈ H '' U, σ t ∈ U ∧ H (σ t) = t) :
    ∃ (A : Set (ComponentQuotient H)) (J : Set ℝ), IsOpen A ∧ project H p ∈ A ∧
      J.OrdConnected ∧ ∃ e : A ≃ₜ J, ∀ q : A, (e q : ℝ) = descendedHeight H q.val := by
  classical
  let c := H p
  let Q := ComponentQuotient H
  let π := project H
  let h := descendedHeight H
  let J₀ := H '' U
  let Safe : Set Q := (π '' Oᶜ)ᶜ
  have hSafe : IsOpen Safe := ((hO.isClosed_compl.isCompact.image (continuous_project H)).isClosed).isOpen_compl
  have hpSafe : π p ∈ Safe := by
    rintro ⟨q,hq,hqp⟩
    exact hq (hCO (project_eq_iff.mp hqp.symm))
  let s := fun t ↦ π (σ t)
  have hs : ContinuousOn s J₀ := (continuous_project H).comp_continuousOn hc
  have hcp : c ∈ J₀ := ⟨p,hp,rfl⟩
  have hsc : s c = π p := congrArg π hσp
  have hNear : s ⁻¹' Safe ∈ 𝓝[J₀] c :=
    hs c hcp (hSafe.mem_nhds (hsc.symm ▸ hpSafe))
  obtain ⟨B,hB,hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hNear
  obtain ⟨d₀,hd₀,hdSafe⟩ := Metric.mem_nhds_iff.mp hB
  let d := min d₀ (r^2)
  have hd : 0 < d := lt_min hd₀ (pow_pos hr 2)
  let L := Ioo (c-d) (c+d)
  let J := J₀ ∩ L
  let A := (π '' W) ∩ Safe ∩ h ⁻¹' L
  have hcL : c ∈ L := ⟨by linarith,by linarith⟩
  have hA : IsOpen A :=
    (hW.inter hSafe).inter (isOpen_Ioo.preimage (continuous_descendedHeight hH))
  have hpA : π p ∈ A := ⟨⟨⟨p,hUW hp,rfl⟩,hpSafe⟩,hcL⟩
  have hJ : J.OrdConnected := by
    have H₀ : J₀.OrdConnected := by
      change (H '' U).OrdConnected
      rw [hImage]
      exact translated_signed_OrdConnected c r pos neg
    exact H₀.inter (inferInstance : L.OrdConnected)
  have hForw (q : A) : h q.val ∈ J := by
    have htL : h q.val ∈ L := q.property.2
    obtain ⟨z,hez⟩ := project_surjective H q.val
    have hzO : z ∈ O := by
      by_contra hz'
      exact q.property.1.2 ⟨z,hz',hez⟩
    have hzt : H z = h q.val := congrArg h hez
    have hL' : c-d < H z ∧ H z < c+d := by rw [hzt]; exact htL
    refine ⟨?_,htL⟩
    change h q.val ∈ H '' U
    rw [← hzt,hImage]
    refine ⟨H z-c,?_ ,by ring⟩
    change (if neg then -(r^2) < H z-c else 0 ≤ H z-c) ∧
      (if pos then H z-c < r^2 else H z-c ≤ 0)
    have hr' : d ≤ r^2 := min_le_right _ _
    constructor
    · by_cases hn : neg
      · simp only [hn,if_true]; linarith [hL'.1]
      · simp only [hn,if_false]
        exact sub_nonneg.mpr (le_of_not_gt (fun h ↦ hn ((hSide z hzO).2 h)))
    · by_cases hpos : pos
      · simp only [hpos,if_true]; linarith [hL'.2]
      · simp only [hpos,if_false]
        exact sub_nonpos.mpr (le_of_not_gt (fun h ↦ hpos ((hSide z hzO).1 h)))
  have hBack (t : J) : s t.val ∈ A := by
    have ht : t.val ∈ J₀ := t.property.1
    have htL : c-d < t.val ∧ t.val < c+d := t.property.2
    have hball : t.val ∈ Metric.ball c d₀ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [min_le_left d₀ (r^2),htL.1],
        by linarith [min_le_left d₀ (r^2),htL.2]⟩
    have hheight : h (s t.val) = t.val := (hval t.val ht).2
    exact ⟨⟨⟨σ t.val,hUW (hval t.val ht).1,rfl⟩,hSub ⟨hdSafe hball,ht⟩⟩,
      by change h (s t.val) ∈ L; rwa [hheight]⟩
  let e : A ≃ₜ J := {
    toFun := fun q ↦ ⟨h q.val,hForw q⟩
    invFun := fun t ↦ ⟨s t.val,hBack t⟩
    left_inv := by
      intro q
      apply Subtype.ext
      have ht := hForw q
      exact hinj (hBack ⟨h q.val,ht⟩).1.1 q.property.1.1 ((hval _ ht.1).2)
    right_inv := by
      intro t
      exact Subtype.ext ((hval _ t.property.1).2)
    continuous_toFun := ((continuous_descendedHeight hH).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      have hc' := (continuousOn_iff_continuous_restrict.mp (hs.mono (inter_subset_left : J ⊆ J₀)))
      exact hc'.subtype_mk _ }
  exact ⟨A,J,hA,hpA,hJ,e,fun _ ↦ rfl⟩

end CannasHarness.Chapter27QuotientCenteredHeightChart
