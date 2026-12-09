import CannasHarness.NativeFixedPointConvexHull

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27NativeFixedPointLowerBound

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup Ch27MomentComponentCriticalLocus
open Ch27NativeRegularPointDensity Ch27MomentDirectionCoordinates Ch27JointRegularLocalOpen
open Ch27MomentDualCoordinate Ch27NativeFixedPointConvexHull

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- Ordinary effectivity implies absence of a global infinitesimal kernel. -/
theorem infinitesimally_effective_of_effective (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M),
      (∀ g : PeriodOneGroup n, g ≠ 1 → ∃ p : M, ψ.action g p ≠ p) →
      ∀ X : TorusVector n, X ≠ 0 → ∃ p : M, ψ.fundamental X p ≠ 0 := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ heff X hX
  by_contra! h
  let γ := periodOneTorusOneParameter X
  have hγ (t : ℝ) : γ t = 1 := by
    by_contra he
    obtain ⟨p,hp⟩ := heff _ he
    exact hp ((torus_fundamental_zero_iff_fixed_oneParameter_closure n ψ X p).1
      (h p) _ (subset_closure (mem_range_self t)))
  have hf : γ = fun _ : ℝ ↦ (1 : PeriodOneGroup n) := funext hγ
  let L : ℝ →L[ℝ] TorusVector n := (ContinuousLinearMap.id ℝ ℝ).smulRight X
  have hd : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,TorusVector n) γ 0 L :=
    torusOneParameter_hasMFDerivAt X 0
  rw [hf] at hd
  have hz : L = 0 := hd.mfderiv.symm.trans (hasMFDerivAt_const (1 : PeriodOneGroup n) (0 : ℝ)).mfderiv
  have he := congrArg (fun F : ℝ →L[ℝ] TorusVector n ↦ F 1) hz
  apply hX
  simpa [L] using he

private theorem finrank_add_one_le_ncard_of_interior_hull
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (S : Set W) (hs : S.Finite) (h : (interior (convexHull ℝ S)).Nonempty) :
    Module.finrank ℝ W + 1 ≤ S.ncard := by
  obtain ⟨b,hb⟩ : S.Nonempty := by
    by_contra h0
    have he := Set.not_nonempty_iff_eq_empty.mp h0
    rw [he, convexHull_empty, interior_empty] at h
    exact Set.not_nonempty_empty h
  let T := (fun y : W ↦ y - b) '' (S \ {b})
  have hT : Submodule.span ℝ T = ⊤ := by
    by_contra hn
    obtain ⟨l,hl,hl₀⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr hn) inferInstance
    let L : W →L[ℝ] ℝ := l.toContinuousLinearMap
    have hL : L ≠ 0 := by
      intro he
      apply hl
      exact congrArg ContinuousLinearMap.toLinearMap he
    let H : Set W := L ⁻¹' {L b}
    have hSub : S ⊆ H := by
      intro y hy
      change L y = L b
      by_cases he : y = b
      · rw [he]
      · have hm : y - b ∈ Submodule.span ℝ T :=
          Submodule.subset_span ⟨y,⟨hy,he⟩,rfl⟩
        have hh : l (y-b) ∈ (Submodule.span ℝ T).map l :=
          Submodule.mem_map_of_mem (f := l) hm
        rw [hl₀, Submodule.mem_bot, map_sub, sub_eq_zero] at hh
        exact hh
    have hHull : convexHull ℝ S ⊆ H :=
      convexHull_min hSub ((convex_singleton (L b)).linear_preimage L.toLinearMap)
    obtain ⟨z,hz⟩ := h
    have he := interior_mono hHull hz
    rw [BaireHyperplanes.hyperplane_interior_empty L hL] at he
    exact he
  have hf : T.Finite := (hs.sdiff (t := ({b} : Set W))).image _
  letI : Fintype T := hf.fintype
  have hdim : Module.finrank ℝ W ≤ T.ncard := by
    rw [← Set.fintypeCard_eq_ncard]
    apply finrank_le_of_span_eq_top (v := (Subtype.val : T → W))
    rw [Subtype.range_coe, hT]
  have hc : T.ncard ≤ (S \ {b}).ncard := Set.ncard_image_le (hs.sdiff (t := ({b} : Set W)))
  have hcard : (S \ {b}).ncard + 1 = S.ncard := Set.ncard_sdiff_singleton_add_one hb hs
  omega

variable [CompactSpace M] [ConnectedSpace M] [BaireSpace M]

/-- Corollary 27.2 in the native model. In fact at least n+1 distinct
moment values occur on the common fixed locus. -/
theorem actualMomentMap_effective_fixed_lower_bound (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M) (w : SymplecticForm E M)
      (μ : M → TorusVector n →L[ℝ] ℝ), IsMomentMap ψ w μ → ψ.IsSymplectic w →
      (∀ g : PeriodOneGroup n, g ≠ 1 → ∃ p : M, ψ.action g p ≠ p) →
      (n+1 ≤ (μ '' {p : M | ∀ g : PeriodOneGroup n, ψ.action g p = p}).ncard) ∧
      ((n+1 : ℕ) : ℕ∞) ≤ {p : M | ∀ g : PeriodOneGroup n, ψ.action g p = p}.encard := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ heff
  let W := TorusVector n →L[ℝ] ℝ
  let S : Set W := μ '' {p : M | ∀ g : PeriodOneGroup n, ψ.action g p = p}
  have hf : S.Finite := fixedMomentImage_finite n ψ w μ hm hψ
  have hd := actualMomentMap_dense_regularPoints n ψ w μ hm
    (infinitesimally_effective_of_effective n ψ heff)
  obtain ⟨p,hp,_⟩ := hd.exists_mem_open isOpen_univ univ_nonempty
  let D : E →L[ℝ] W := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) μ p
  have hD : Surjective D := hp
  have hder : HasFDerivAt (μ ∘ (chartAt E p).symm) D (chartAt E p p) :=
    hasFDerivAt_in_chart_of_mdifferentiable (hm.smooth.mdifferentiableAt (by simp))
  have hR := manifold_joint_locally_open μ hm.smooth p D hD hder univ isOpen_univ (mem_univ _)
  rw [image_univ] at hR
  have hI : (interior (convexHull ℝ S)).Nonempty := by
    rw [← actualMomentMap_fixed_convexHull n ψ w μ hm hψ]
    exact ⟨μ p,mem_interior_iff_mem_nhds.mpr hR⟩
  have hB := finrank_add_one_le_ncard_of_interior_hull S hf hI
  have hdim : Module.finrank ℝ W = n :=
    (dualCoordinateEquiv n).toLinearEquiv.finrank_eq.trans (by simp [TorusVector])
  rw [hdim] at hB
  refine ⟨hB, ?_⟩
  exact ((Nat.cast_le (α := ℕ∞)).2 hB).trans
    (hf.cast_ncard_eq.symm ▸ Set.encard_image_le μ {p : M | ∀ g : PeriodOneGroup n, ψ.action g p = p})

end CannasHarness.Smooth.Ch27NativeFixedPointLowerBound
